//! Openings of the tower vote root `R` and accountability over Dytallix commits.
//!
//! An [`Opening`] is one position of `R` (see [`super::vote_root`]) with its
//! authentication path. A present opening carries the fields of the commit
//! entry — flag, address, timestamp, signature — plus the commit round and,
//! for a commit vote, the block's part-set header: the two things a 3,422-byte
//! certificate does not hold. [`Opening::verify`] never takes sign bytes from
//! the opening. It rebuilds them as CometBFT's `CanonicalVote` from the chain
//! id, the certificate's height and block hash and those fields, rebuilds the
//! v1 leaf, walks the path to the certificate's digest, and verifies the
//! ML-DSA-65 signature under the validator's key.
//!
//! The validator set is authenticated, not trusted: header `h` must hash to the
//! certificate's `block_hash` and the served set to header `h`'s
//! `ValidatorsHash`, and each address must be its key's.
//!
//! Accountability:
//! - [`double_signers`]: a certified commit plus votes from elsewhere names
//!   every validator whose certified precommit and another precommit at the
//!   same height and round carry different block IDs (CometBFT's duplicate
//!   vote rule; nil against a block counts).
//! - [`conflict_signers`]: two certificates for one epoch under one key with
//!   different blocks (the public `certificate_conflict` payload), with both
//!   commits, lists the validators whose commit votes are in both, and names
//!   them only when heights and rounds are equal; across heights no validator
//!   did anything wrong, and across rounds signing both can be honest.

use serde_json::{json, Value};
use sha2::Sha256;
use sha3::{Digest, Sha3_256};

use super::vote_root::{
    base64, block_id, canonical_vote_sign_bytes, certificate_for, dec_string, field, hex,
    leaf_bytes, parse_timestamp, string, BlockId, BlockIdFlag, Commit, CommitSig, Header,
    PartSetHeader, Timestamp, ValidatorSet, VoteRootError, ADDRESS_BYTES, PRECOMMIT,
};
use super::wire::{key_id, CheckpointCertificate, WireError, PUBLIC_KEY_BYTES};
use crate::checkpoint::{vote_leaf, vote_tree_depth, VoteSet, VOTE_NODE_DOMAIN};

/// Why an opening, a vote or a conflict was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpeningError {
    /// The chain data does not certify (see [`certificate_for`]).
    VoteRoot(VoteRootError),
    /// A certificate encoding or message error.
    Wire(WireError),
    /// The committee key is not the certificate's `key_id`, or not a key.
    CommitteeKey,
    /// The certificate signature does not verify.
    CertificateSignature,
    /// The certificate's epoch, height, block or digest is not the chain's.
    CertificateMismatch,
    /// Header `h` is not the certificate's block (chain id, height or hash).
    Header,
    /// The validator set is not header `h`'s, or an address is not its key's.
    Validators,
    /// The index is outside the validator set.
    Index,
    /// The path length does not fit the set size.
    PathLength,
    /// The path does not lead to the certificate's digest.
    Path,
    /// The opened vote is malformed (flag, round or part-set header).
    Vote(&'static str),
    /// The opened vote's address is not the validator's.
    Address,
    /// The opened vote's signature does not verify.
    Signature,
    /// The two certificates are not a conflict.
    NotAConflict(&'static str),
    /// Malformed JSON.
    Json(String),
}

impl std::fmt::Display for OpeningError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::VoteRoot(e) => write!(f, "{e}"),
            Self::Wire(e) => write!(f, "{e}"),
            Self::CommitteeKey => {
                f.write_str("dytallix opening: committee key is not the certificate's")
            }
            Self::CertificateSignature => {
                f.write_str("dytallix opening: certificate signature does not verify")
            }
            Self::CertificateMismatch => {
                f.write_str("dytallix opening: certificate does not match the chain data")
            }
            Self::Header => f.write_str("dytallix opening: header is not the certificate's block"),
            Self::Validators => {
                f.write_str("dytallix opening: validator set does not match the header")
            }
            Self::Index => f.write_str("dytallix opening: index outside the validator set"),
            Self::PathLength => f.write_str("dytallix opening: path length does not fit the set"),
            Self::Path => f.write_str("dytallix opening: path does not lead to the vote root"),
            Self::Vote(m) => write!(f, "dytallix opening: malformed vote: {m}"),
            Self::Address => f.write_str("dytallix opening: vote address is not the validator's"),
            Self::Signature => f.write_str("dytallix opening: vote signature does not verify"),
            Self::NotAConflict(m) => write!(f, "dytallix opening: not a conflict: {m}"),
            Self::Json(m) => write!(f, "dytallix opening: malformed JSON: {m}"),
        }
    }
}

impl std::error::Error for OpeningError {}

impl From<VoteRootError> for OpeningError {
    fn from(e: VoteRootError) -> Self {
        match e {
            VoteRootError::Json(m) => Self::Json(m),
            e => Self::VoteRoot(e),
        }
    }
}

impl From<WireError> for OpeningError {
    fn from(e: WireError) -> Self {
        Self::Wire(e)
    }
}

/// A signed vote in CometBFT's `Vote` shape (no extensions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedVote {
    /// `SignedMsgType` (2 = precommit).
    pub msg_type: u8,
    /// Height.
    pub height: u64,
    /// Round.
    pub round: i32,
    /// Block voted for; `None` for nil.
    pub block_id: Option<BlockId>,
    /// Vote time.
    pub timestamp: Timestamp,
    /// Validator address.
    pub validator_address: Vec<u8>,
    /// Validator index in the set at `height`.
    pub validator_index: u32,
    /// ML-DSA-65 signature over [`SignedVote::sign_bytes`].
    pub signature: Vec<u8>,
}

/// The fields of a present entry an opening carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedVote {
    /// [`BlockIdFlag::Commit`] or [`BlockIdFlag::Nil`].
    pub flag: BlockIdFlag,
    /// Validator address.
    pub validator_address: Vec<u8>,
    /// Vote time.
    pub timestamp: Timestamp,
    /// ML-DSA-65 signature.
    pub signature: Vec<u8>,
    /// Commit round.
    pub round: i32,
    /// Part-set header of the certified block: `Some` for a commit vote,
    /// `None` for a nil vote.
    pub parts: Option<PartSetHeader>,
}

/// One position of `R` with its authentication path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// Validator index.
    pub index: u32,
    /// The vote, or `None` for an absent entry.
    pub vote: Option<OpenedVote>,
    /// Sibling digests, from the leaf's sibling up to the root's children.
    pub path: Vec<[u8; 32]>,
}

/// A double-sign: validator `index`'s certified precommit (opened under `R`)
/// and another precommit at the same height and round for another block ID.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DoubleSign {
    /// Validator index.
    pub index: u32,
    /// Validator address.
    pub validator_address: Vec<u8>,
    /// Voting power.
    pub voting_power: i64,
    /// Opening of the certified vote.
    pub certified: Opening,
    /// The conflicting vote.
    pub conflicting: SignedVote,
}

/// A validator whose commit votes are under both certificates of a conflict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConflictSigner {
    /// Validator address.
    pub validator_address: Vec<u8>,
    /// Voting power in the first certificate's set.
    pub voting_power: i64,
    /// Opening under the first certificate.
    pub first: Opening,
    /// Opening under the second certificate.
    pub second: Opening,
}

/// Accountability over a conflict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConflictReport {
    /// Heights of the two certificates.
    pub heights: (u64, u64),
    /// Rounds of the two commits.
    pub rounds: (i32, i32),
    /// Double-signers: validators that signed both blocks at the same height
    /// and round (CometBFT duplicate-vote evidence). Empty unless both
    /// heights and both rounds are equal.
    pub signers: Vec<ConflictSigner>,
    /// Every validator that signed both blocks at the same height, in any
    /// round. Accuses no one: across rounds an honest validator can precommit
    /// one block, then another after a lock change.
    pub signed_both: Vec<ConflictSigner>,
    /// Total voting power of the first certificate's set.
    pub total_power: u128,
}

/// The chain data a certificate is checked against.
#[derive(Clone, Copy, Debug)]
pub struct ChainData<'a> {
    /// Header `h` (`block?height=h`).
    pub header: &'a Header,
    /// `LastCommit(h+1)` with header `h+1` (`block?height=h+1`).
    pub commit: &'a Commit,
    /// Validators at `h`.
    pub validators: &'a ValidatorSet,
}

// ------------------------------------------------------------- certificates

/// Check `cert` under `committee_key`: the key's id is the certificate's
/// `key_id`, and the signature verifies over the certificate message for
/// `chain_id` (pure ML-DSA-65, empty context).
pub fn verify_certificate(
    chain_id: &str,
    cert: &CheckpointCertificate,
    committee_key: &[u8],
) -> Result<(), OpeningError> {
    if committee_key.len() != PUBLIC_KEY_BYTES || key_id(committee_key) != cert.key_id {
        return Err(OpeningError::CommitteeKey);
    }
    if !super::verify(committee_key, &cert.message(chain_id)?, &cert.signature) {
        return Err(OpeningError::CertificateSignature);
    }
    Ok(())
}

/// Recompute `R` from the chain data (all of [`certificate_for`]'s checks) and
/// require it, the height and the block hash to be the certificate's.
fn certified_set(
    chain_id: &str,
    cert: &CheckpointCertificate,
    chain: ChainData<'_>,
) -> Result<VoteSet, OpeningError> {
    let (_, r, set) = certificate_for(
        chain_id,
        cert.epoch,
        cert.height,
        &cert.block_hash,
        chain.header,
        chain.commit,
        chain.validators,
        None,
    )?;
    if r != cert.digest {
        return Err(OpeningError::CertificateMismatch);
    }
    Ok(set)
}

fn address_of(public_key: &[u8]) -> Vec<u8> {
    Sha256::digest(public_key)[..ADDRESS_BYTES].to_vec()
}

/// Header `h` is the certificate's block and `validators` is its set, with
/// every address its key's.
fn check_set(
    chain_id: &str,
    cert: &CheckpointCertificate,
    header: &Header,
    validators: &ValidatorSet,
) -> Result<(), OpeningError> {
    if header.chain_id != chain_id
        || header.height != cert.height
        || header.hash() != cert.block_hash
    {
        return Err(OpeningError::Header);
    }
    if validators.height != cert.height
        || validators.hash().as_slice() != header.validators_hash
        || validators
            .validators
            .iter()
            .any(|v| v.address != address_of(&v.public_key))
    {
        return Err(OpeningError::Validators);
    }
    Ok(())
}

/// CometBFT `BlockID.IsComplete`: a 32-byte hash and a non-empty part-set
/// header with a 32-byte hash. `Vote.ValidateBasic` rejects any BlockID that
/// is neither zero (nil, carried here as `None`) nor complete.
fn is_complete(id: &BlockId) -> bool {
    id.hash.len() == 32 && id.parts.total > 0 && id.parts.hash.len() == 32
}

fn vote_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    // The LACC vote-tree node (`checkpoint::vote_node`, private there).
    let mut h = Sha3_256::new();
    h.update([VOTE_NODE_DOMAIN]);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

// ------------------------------------------------------------- votes

impl SignedVote {
    /// CometBFT `VoteSignBytes` of this vote under `chain_id`.
    pub fn sign_bytes(&self, chain_id: &str) -> Vec<u8> {
        canonical_vote_sign_bytes(
            self.msg_type,
            chain_id,
            self.height as i64,
            self.round as i64,
            self.block_id.as_ref(),
            self.timestamp,
        )
    }

    /// Parse a CometBFT `Vote` JSON object (as in `DuplicateVoteEvidence`):
    /// `type`, `height` (decimal string), `round`, `block_id` (zero for nil),
    /// `timestamp` (RFC 3339, UTC), `validator_address` (hex),
    /// `validator_index`, `signature` (base64).
    pub fn from_json(v: &Value) -> Result<Self, OpeningError> {
        let int = |key: &str| {
            field(v, key)?
                .as_i64()
                .ok_or_else(|| OpeningError::Json(format!("{key} is not an integer")))
        };
        let msg_type = u8::try_from(int("type")?)
            .map_err(|_| OpeningError::Json("type out of range".into()))?;
        let round = i32::try_from(int("round")?)
            .ok()
            .filter(|r| *r >= 0)
            .ok_or_else(|| OpeningError::Json("round out of range".into()))?;
        let validator_index = u32::try_from(int("validator_index")?)
            .map_err(|_| OpeningError::Json("validator_index out of range".into()))?;
        let id = block_id(field(v, "block_id")?)?;
        let zero = id.hash.is_empty() && id.parts.total == 0 && id.parts.hash.is_empty();
        if !zero && !is_complete(&id) {
            return Err(OpeningError::Json(
                "block_id is neither zero nor complete".into(),
            ));
        }
        let height: u64 = dec_string(v, "height")?;
        Ok(Self {
            msg_type,
            height,
            round,
            block_id: (!zero).then_some(id),
            timestamp: parse_timestamp(string(v, "timestamp")?)?,
            validator_address: hex(string(v, "validator_address")?)?,
            validator_index,
            signature: base64(string(v, "signature")?)?,
        })
    }

    /// This vote as CometBFT `Vote` JSON.
    pub fn to_json(&self) -> Value {
        let id = self.block_id.clone().unwrap_or(BlockId {
            hash: Vec::new(),
            parts: PartSetHeader {
                total: 0,
                hash: Vec::new(),
            },
        });
        json!({
            "type": self.msg_type,
            "height": self.height.to_string(),
            "round": self.round,
            "block_id": block_id_json(&id),
            "timestamp": format_timestamp(self.timestamp),
            "validator_address": to_hex_upper(&self.validator_address),
            "validator_index": self.validator_index,
            "signature": to_base64(&self.signature),
        })
    }
}

// ------------------------------------------------------------- openings

impl Opening {
    /// The opening of position `index` of `cert`'s `R`, after recomputing `R`
    /// from the chain data with every check of [`certificate_for`].
    pub fn open(
        chain_id: &str,
        cert: &CheckpointCertificate,
        chain: ChainData<'_>,
        index: u32,
    ) -> Result<Self, OpeningError> {
        Self::from_set(&certified_set(chain_id, cert, chain)?, chain.commit, index)
    }

    /// The opening of `index` in an already certified vote set of `commit`.
    fn from_set(set: &VoteSet, commit: &Commit, index: u32) -> Result<Self, OpeningError> {
        let path = set.open(index).map_err(|_| OpeningError::Index)?.path;
        let sig = commit
            .signatures
            .get(index as usize)
            .ok_or(OpeningError::Index)?;
        let vote = (sig.flag != BlockIdFlag::Absent).then(|| OpenedVote {
            flag: sig.flag,
            validator_address: sig.validator_address.clone(),
            timestamp: sig.timestamp,
            signature: sig.signature.clone(),
            round: commit.round,
            parts: (sig.flag == BlockIdFlag::Commit).then(|| commit.block_id.parts.clone()),
        });
        Ok(Self { index, vote, path })
    }

    /// Check this opening against `cert` (its height, block hash and digest
    /// `R`), header `h` and the validators at `h`. Returns the opened
    /// precommit, or `None` when the opening proves the validator absent.
    ///
    /// The certificate's own signature is not checked here; use
    /// [`verify_certificate`] first.
    pub fn verify(
        &self,
        chain_id: &str,
        cert: &CheckpointCertificate,
        header: &Header,
        validators: &ValidatorSet,
    ) -> Result<Option<SignedVote>, OpeningError> {
        check_set(chain_id, cert, header, validators)?;
        let n = u32::try_from(validators.validators.len()).map_err(|_| OpeningError::Index)?;
        if self.index >= n {
            return Err(OpeningError::Index);
        }
        if self.path.len() != vote_tree_depth(n) as usize {
            return Err(OpeningError::PathLength);
        }
        let vote = self
            .vote
            .as_ref()
            .map(|v| self.signed_vote(v, cert))
            .transpose()?;
        let leaf = match (&self.vote, &vote) {
            (Some(o), Some(v)) => {
                let sig = CommitSig {
                    flag: o.flag,
                    validator_address: o.validator_address.clone(),
                    timestamp: o.timestamp,
                    signature: o.signature.clone(),
                };
                let bytes = leaf_bytes(&sig, &v.sign_bytes(chain_id))
                    .ok_or(OpeningError::Vote("absent flag"))?;
                vote_leaf(self.index, Some(&bytes))
            }
            _ => vote_leaf(self.index, None),
        };
        let mut digest = leaf;
        let mut position = self.index;
        for sibling in &self.path {
            digest = if position & 1 == 0 {
                vote_node(&digest, sibling)
            } else {
                vote_node(sibling, &digest)
            };
            position >>= 1;
        }
        if digest != cert.digest {
            return Err(OpeningError::Path);
        }
        if let Some(v) = &vote {
            let validator = &validators.validators[self.index as usize];
            if v.validator_address != validator.address {
                return Err(OpeningError::Address);
            }
            if !super::verify(&validator.public_key, &v.sign_bytes(chain_id), &v.signature) {
                return Err(OpeningError::Signature);
            }
        }
        Ok(vote)
    }

    /// The precommit an opened vote stands for under `cert`.
    fn signed_vote(
        &self,
        v: &OpenedVote,
        cert: &CheckpointCertificate,
    ) -> Result<SignedVote, OpeningError> {
        if v.round < 0 {
            return Err(OpeningError::Vote("negative round"));
        }
        if v.validator_address.len() != ADDRESS_BYTES {
            return Err(OpeningError::Address);
        }
        let block_id = match (v.flag, &v.parts) {
            (BlockIdFlag::Commit, Some(parts)) => Some(BlockId {
                hash: cert.block_hash.to_vec(),
                parts: parts.clone(),
            }),
            (BlockIdFlag::Nil, None) => None,
            (BlockIdFlag::Commit, None) => {
                return Err(OpeningError::Vote("commit vote without parts"))
            }
            (BlockIdFlag::Nil, Some(_)) => return Err(OpeningError::Vote("nil vote with parts")),
            (BlockIdFlag::Absent, _) => return Err(OpeningError::Vote("absent flag")),
        };
        Ok(SignedVote {
            msg_type: PRECOMMIT,
            height: cert.height,
            round: v.round,
            block_id,
            timestamp: v.timestamp,
            validator_address: v.validator_address.clone(),
            validator_index: self.index,
            signature: v.signature.clone(),
        })
    }

    /// This opening as JSON: `{"index", "vote": null | {"flag", "validator_address",
    /// "timestamp": {"seconds", "nanos"}, "signature", "round", "parts": null |
    /// {"total", "hash"}}, "path": [hex…]}`, byte strings in lowercase hex.
    pub fn to_json(&self) -> Value {
        let vote = self.vote.as_ref().map(|v| {
            json!({
                "flag": v.flag as u8,
                "validator_address": to_hex(&v.validator_address),
                "timestamp": {"seconds": v.timestamp.seconds, "nanos": v.timestamp.nanos},
                "signature": to_hex(&v.signature),
                "round": v.round,
                "parts": v.parts.as_ref().map(|p| json!({"total": p.total, "hash": to_hex(&p.hash)})),
            })
        });
        json!({
            "index": self.index,
            "vote": vote,
            "path": self.path.iter().map(|d| to_hex(d)).collect::<Vec<_>>(),
        })
    }

    /// Parse [`Opening::to_json`] output.
    pub fn from_json(v: &Value) -> Result<Self, OpeningError> {
        let bad = |m: &str| OpeningError::Json(m.to_string());
        let uint = |v: &Value, key: &str| -> Result<u64, OpeningError> {
            field(v, key)?
                .as_u64()
                .ok_or_else(|| bad(&format!("{key} is not an unsigned integer")))
        };
        let index = u32::try_from(uint(v, "index")?).map_err(|_| bad("index out of range"))?;
        let vote = match field(v, "vote")? {
            Value::Null => None,
            o => {
                let flag = match uint(o, "flag")? {
                    2 => BlockIdFlag::Commit,
                    3 => BlockIdFlag::Nil,
                    _ => return Err(bad("flag must be 2 or 3")),
                };
                let ts = field(o, "timestamp")?;
                let timestamp = Timestamp {
                    seconds: field(ts, "seconds")?
                        .as_i64()
                        .ok_or_else(|| bad("timestamp.seconds"))?,
                    nanos: field(ts, "nanos")?
                        .as_i64()
                        .and_then(|n| i32::try_from(n).ok())
                        .filter(|n| (0..1_000_000_000).contains(n))
                        .ok_or_else(|| bad("timestamp.nanos"))?,
                };
                let parts = match field(o, "parts")? {
                    Value::Null => None,
                    p => Some(PartSetHeader {
                        total: u32::try_from(uint(p, "total")?).map_err(|_| bad("parts.total"))?,
                        hash: hex(string(p, "hash")?)?,
                    }),
                };
                Some(OpenedVote {
                    flag,
                    validator_address: hex(string(o, "validator_address")?)?,
                    timestamp,
                    signature: hex(string(o, "signature")?)?,
                    round: field(o, "round")?
                        .as_i64()
                        .and_then(|r| i32::try_from(r).ok())
                        .ok_or_else(|| bad("round"))?,
                    parts,
                })
            }
        };
        let path = field(v, "path")?
            .as_array()
            .ok_or_else(|| bad("path is not an array"))?
            .iter()
            .map(|d| {
                d.as_str()
                    .ok_or_else(|| bad("path entry"))
                    .and_then(|s| Ok(hex(s)?))
                    .and_then(|b| <[u8; 32]>::try_from(b).map_err(|_| bad("path entry length")))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self { index, vote, path })
    }
}

// ------------------------------------------------------------- accountability

/// Accountability for one certified commit: every validator whose certified
/// precommit (present under `cert`'s `R`) conflicts with a vote in `evidence`.
///
/// `cert` must verify under `committee_key`, and the chain data must reproduce
/// its `R` ([`certificate_for`]). A vote names validator `i` only if it is a
/// precommit for the certificate's height and the commit's round, carries
/// `i`'s address, has a block ID other than `i`'s certified vote (nil against
/// a block counts) and verifies under `i`'s key; anything else is ignored as
/// framing. Each validator is named once, in index order.
pub fn double_signers(
    chain_id: &str,
    cert: &CheckpointCertificate,
    committee_key: &[u8],
    chain: ChainData<'_>,
    evidence: &[SignedVote],
) -> Result<Vec<DoubleSign>, OpeningError> {
    verify_certificate(chain_id, cert, committee_key)?;
    let set = certified_set(chain_id, cert, chain)?;
    let validators = &chain.validators.validators;
    let mut found: std::collections::BTreeMap<u32, DoubleSign> = Default::default();
    for v in evidence {
        let i = v.validator_index;
        if found.contains_key(&i) || !set.votes.contains_key(&i) {
            continue;
        }
        let Some(validator) = validators.get(i as usize) else {
            continue;
        };
        let opening = Opening::from_set(&set, chain.commit, i)?;
        let Some(certified) = opening.verify(chain_id, cert, chain.header, chain.validators)?
        else {
            continue;
        };
        let conflicts = v.msg_type == PRECOMMIT
            && v.height == certified.height
            && v.round == certified.round
            && v.validator_address == validator.address
            && v.block_id.as_ref().is_none_or(is_complete)
            && v.block_id != certified.block_id
            && super::verify(&validator.public_key, &v.sign_bytes(chain_id), &v.signature);
        if conflicts {
            found.insert(
                i,
                DoubleSign {
                    index: i,
                    validator_address: validator.address.clone(),
                    voting_power: validator.voting_power,
                    certified: opening,
                    conflicting: v.clone(),
                },
            );
        }
    }
    Ok(found.into_values().collect())
}

/// Accountability for a conflict: two certificates for one epoch under one
/// committee key with different blocks, each with its chain data. Both must
/// verify under `committee_key` and both chains must reproduce their `R`.
///
/// When the heights are equal, `signed_both` lists (in the first set's order)
/// every validator, matched by address and key, whose commit vote is in both
/// certified commits. Only when the rounds are equal too are they named as
/// `signers`: two precommits for different blocks at one height and round.
/// When the heights differ, signing both blocks is honest behaviour and no
/// validator is listed: the committee alone signed two certificates.
pub fn conflict_signers(
    chain_id: &str,
    first: &CheckpointCertificate,
    second: &CheckpointCertificate,
    committee_key: &[u8],
    chain_first: ChainData<'_>,
    chain_second: ChainData<'_>,
) -> Result<ConflictReport, OpeningError> {
    if first.epoch != second.epoch {
        return Err(OpeningError::NotAConflict("different epochs"));
    }
    if first.key_id != second.key_id {
        return Err(OpeningError::NotAConflict("different committee keys"));
    }
    if first.block_hash == second.block_hash {
        return Err(OpeningError::NotAConflict("same block"));
    }
    verify_certificate(chain_id, first, committee_key)?;
    verify_certificate(chain_id, second, committee_key)?;
    let set_first = certified_set(chain_id, first, chain_first)?;
    let set_second = certified_set(chain_id, second, chain_second)?;
    let total_power = chain_first
        .validators
        .validators
        .iter()
        .map(|v| v.voting_power as u128)
        .sum();
    let mut signed_both = Vec::new();
    if first.height == second.height {
        let (sa, sb) = (
            &chain_first.commit.signatures,
            &chain_second.commit.signatures,
        );
        let (va, vb) = (
            &chain_first.validators.validators,
            &chain_second.validators.validators,
        );
        for (i, v) in va.iter().enumerate() {
            if sa[i].flag != BlockIdFlag::Commit {
                continue;
            }
            let Some(j) = vb
                .iter()
                .position(|w| w.address == v.address && w.public_key == v.public_key)
            else {
                continue;
            };
            if sb[j].flag != BlockIdFlag::Commit {
                continue;
            }
            signed_both.push(ConflictSigner {
                validator_address: v.address.clone(),
                voting_power: v.voting_power,
                first: Opening::from_set(&set_first, chain_first.commit, i as u32)?,
                second: Opening::from_set(&set_second, chain_second.commit, j as u32)?,
            });
        }
    }
    let rounds = (chain_first.commit.round, chain_second.commit.round);
    let signers = if rounds.0 == rounds.1 {
        signed_both.clone()
    } else {
        Vec::new()
    };
    Ok(ConflictReport {
        heights: (first.height, second.height),
        rounds,
        signers,
        signed_both,
        total_power,
    })
}

// ------------------------------------------------------------- encodings

fn to_hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn to_hex_upper(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02X}")).collect()
}

fn block_id_json(id: &BlockId) -> Value {
    json!({"hash": to_hex_upper(&id.hash),
           "parts": {"total": id.parts.total, "hash": to_hex_upper(&id.parts.hash)}})
}

fn to_base64(data: &[u8]) -> String {
    const A: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(data.len().div_ceil(3) * 4);
    for c in data.chunks(3) {
        let n = (c[0] as u32) << 16
            | (*c.get(1).unwrap_or(&0) as u32) << 8
            | *c.get(2).unwrap_or(&0) as u32;
        for k in 0..4 {
            out.push(if k <= c.len() {
                A[(n >> (18 - 6 * k) & 63) as usize] as char
            } else {
                '='
            });
        }
    }
    out
}

/// Go's `RFC3339Nano` in UTC (trailing zeros of the fraction dropped), the
/// inverse of [`vote_root::parse_timestamp`].
pub fn format_timestamp(t: Timestamp) -> String {
    let days = t.seconds.div_euclid(86_400);
    let secs = t.seconds.rem_euclid(86_400);
    // civil_from_days (Howard Hinnant)
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    let mut out = format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}",
        secs / 3_600,
        secs / 60 % 60,
        secs % 60
    );
    if t.nanos != 0 {
        let frac = format!("{:09}", t.nanos);
        out.push('.');
        out.push_str(frac.trim_end_matches('0'));
    }
    out.push('Z');
    out
}
