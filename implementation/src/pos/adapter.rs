//! Chain adapters: what Core needs from any proof-of-stake chain (plan §7).
//!
//! Core needs a vote set `V_h` that the chain's own consensus fixes, so that every
//! committee member derives the same certificate message from its own node (C3, H-agree).
//! Chains differ only in what evidence they record:
//!
//! * [`VoteMode::Recorded`]: the chain records per-validator signatures on the finalized
//!   block (CometBFT commits, GRANDPA justifications). `V_h` is that record.
//! * [`VoteMode::Carried`]: the chain records no per-validator votes, or only aggregates
//!   (BLS quorum certificates, longest-chain PoS, subsampled voting). Validators post
//!   dedicated checkpoint votes as ordinary data transactions, and `V_h` is the set
//!   included in blocks `h+1 ..= h+D` (paper Rule 1).

use std::collections::BTreeMap;

/// How a chain supplies the vote set for checkpoint `h`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VoteMode {
    /// Per-validator votes are already recorded on chain for the finalized block.
    Recorded,
    /// Dedicated checkpoint votes carried in transactions within a fixed window.
    Carried {
        /// Inclusion window `D`, in blocks, after the checkpoint height.
        window: u64,
    },
}

/// What "finalized" means on this chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Finality {
    /// Deterministic BFT finality.
    Instant,
    /// Probabilistic finality: a block counts once it is this many blocks deep.
    /// A certificate then attests that more than 2W/3 saw the block at that depth,
    /// no more than the chain's own reorg probability allows.
    Depth(u64),
}

/// One validator of the set at a checkpoint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorEntry {
    /// Stake weight.
    pub weight: u64,
    /// Public key bytes, in the scheme named by `scheme`.
    pub public_key: Vec<u8>,
    /// Signature scheme of the key, e.g. `"ml-dsa-65"`, `"ed25519"`.
    pub scheme: String,
}

/// One validator's vote as read from the chain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vote {
    /// Position of the validator in the canonical validator order.
    pub index: usize,
    /// The exact bytes the validator signed.
    pub sign_bytes: Vec<u8>,
    /// The signature over `sign_bytes`.
    pub signature: Vec<u8>,
    /// Block hash this vote approves, as the adapter decodes it from `sign_bytes`.
    pub block_hash: Vec<u8>,
    /// Height at which a carried vote was included (unused for recorded votes).
    pub included_at: Option<u64>,
}

/// Verifies one vote under one validator key. Implemented per scheme.
pub trait VoteVerifier {
    /// Whether `vote.signature` verifies over `vote.sign_bytes` under `validator`'s key.
    fn verify(&self, validator: &ValidatorEntry, vote: &Vote) -> bool;
}

/// What a member reads from its own node for one checkpoint.
pub trait ChainAdapter {
    /// Chain identifier bound into every certificate message.
    fn chain_id(&self) -> &str;
    /// How votes are supplied.
    fn vote_mode(&self) -> VoteMode;
    /// What finality means on this chain.
    fn finality(&self) -> Finality;
    /// Highest height this node treats as final under [`ChainAdapter::finality`].
    fn finalized_height(&self) -> Result<u64, AdapterError>;
    /// The validator set that votes on checkpoint `h`, in canonical order.
    fn validator_set(&self, h: u64) -> Result<Vec<ValidatorEntry>, AdapterError>;
    /// Hash of the finalized block at `h`.
    fn block_hash(&self, h: u64) -> Result<Vec<u8>, AdapterError>;
    /// Raw votes for checkpoint `h`: the recorded commit, or every carried vote for `h`
    /// included in `h+1 ..= h+D`. Only callable once the last block it reads is final.
    fn raw_votes(&self, h: u64) -> Result<Vec<Vote>, AdapterError>;
    /// The transaction (or memo) payloads of the finalized block at `h`, as this node serves
    /// them for the block whose hash is [`ChainAdapter::block_hash`]. Used to find a re-anchor
    /// (Rule 4); an adapter that cannot serve them returns an error (fail closed).
    fn block_payloads(&self, h: u64) -> Result<Vec<Vec<u8>>, AdapterError>;
}

/// Adapter failures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdapterError {
    /// The data needed is not final yet on this node.
    NotFinal {
        /// Height needed.
        need: u64,
        /// Height final now.
        have: u64,
    },
    /// The node returned something malformed or failed.
    Node(String),
}

impl core::fmt::Display for AdapterError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            AdapterError::NotFinal { need, have } => write!(f, "height {need} not final (final: {have})"),
            AdapterError::Node(e) => write!(f, "node: {e}"),
        }
    }
}

impl std::error::Error for AdapterError {}

/// Why a member refuses a vote set (the honest-member check of paper §4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckError {
    /// A vote names a position outside the validator set.
    UnknownValidator(usize),
    /// A vote does not verify.
    BadSignature(usize),
    /// A vote approves a different block. Two such votes from one validator are evidence.
    WrongBlock(usize),
    /// A carried vote was included outside `h+1 ..= h+D`.
    OutsideWindow(usize),
    /// Voters hold `weight`, not more than `2W/3`.
    NoQuorum {
        /// Weight of valid votes.
        weight: u128,
        /// Total weight.
        total: u128,
    },
    /// Adapter failure.
    Adapter(AdapterError),
}

impl From<AdapterError> for CheckError {
    fn from(e: AdapterError) -> Self {
        CheckError::Adapter(e)
    }
}

/// The vote set a member enters, one slot per validator position (`None` = absent).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedVoteSet {
    /// Checkpoint height.
    pub height: u64,
    /// Block hash all votes approve.
    pub block_hash: Vec<u8>,
    /// Validator set, canonical order.
    pub validators: Vec<ValidatorEntry>,
    /// The signed vote bytes per position: `sign_bytes || signature`, or absent.
    pub slots: Vec<Option<Vote>>,
    /// Weight of the votes present.
    pub weight: u128,
}

/// Read and check the vote set for checkpoint `h` from the member's own node.
///
/// Refuses unless every vote is valid and approves the finalized block, carried votes lie in
/// the window, and voters hold more than `2W/3`. A validator's first vote in canonical order
/// is kept; duplicates of the same vote are ignored. Conflicting votes from one validator make
/// the set refused (`WrongBlock`), since they are evidence for C4, not a quorum.
pub fn read_vote_set<A: ChainAdapter, V: VoteVerifier>(
    adapter: &A,
    verifier: &V,
    h: u64,
) -> Result<CheckedVoteSet, CheckError> {
    let last_needed = match adapter.vote_mode() {
        VoteMode::Recorded => h + 1,
        VoteMode::Carried { window } => h + window,
    };
    let final_now = adapter.finalized_height()?;
    if final_now < last_needed {
        return Err(AdapterError::NotFinal { need: last_needed, have: final_now }.into());
    }
    let validators = adapter.validator_set(h)?;
    let block_hash = adapter.block_hash(h)?;
    let total: u128 = validators.iter().map(|v| v.weight as u128).sum();
    let mut slots: BTreeMap<usize, Vote> = BTreeMap::new();
    for vote in adapter.raw_votes(h)? {
        let validator = validators.get(vote.index).ok_or(CheckError::UnknownValidator(vote.index))?;
        if let VoteMode::Carried { window } = adapter.vote_mode() {
            match vote.included_at {
                Some(at) if at > h && at <= h + window => {}
                _ => return Err(CheckError::OutsideWindow(vote.index)),
            }
        }
        if vote.block_hash != block_hash {
            return Err(CheckError::WrongBlock(vote.index));
        }
        if !verifier.verify(validator, &vote) {
            return Err(CheckError::BadSignature(vote.index));
        }
        slots.entry(vote.index).or_insert(vote);
    }
    let weight: u128 = slots.keys().map(|&i| validators[i].weight as u128).sum();
    if 3 * weight <= 2 * total {
        return Err(CheckError::NoQuorum { weight, total });
    }
    let slots = (0..validators.len()).map(|i| slots.remove(&i)).collect();
    Ok(CheckedVoteSet { height: h, block_hash, validators, slots, weight })
}
