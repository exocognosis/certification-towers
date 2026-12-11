//! The tower vote root `R` over a Dytallix `LastCommit(h+1)`.
//!
//! `R` is the root of the existing [`VoteSet`] tree over the commit's
//! signatures, by position in `LastCommit.Signatures` (validator-set order at
//! `h`). An absent signature (`BlockIDFlagAbsent`) is the absent leaf; commit
//! and nil votes are present, and the `vote` byte string of a present leaf is
//!
//! ```text
//! "dytallix/tower-vote-leaf/v1" ‖ u8 flag ‖ address[20]
//!   ‖ u64 BE seconds ‖ u32 BE nanos ‖ u32 BE |sign_bytes| ‖ sign_bytes
//!   ‖ u32 BE |signature| ‖ signature
//! ```
//!
//! `sign_bytes` are recomputed from the commit and the chain id, never taken
//! from a node: the varint-length-delimited protobuf `CanonicalVote`
//! (precommit, height and round as sfixed64, block ID only for commit votes,
//! timestamp, chain id), as CometBFT's `VoteSignBytes` encodes it. The fork's
//! ML-DSA-65 validators sign those bytes in pure FIPS 204 with an empty context.
//!
//! The certificate digest is `R`; no validator-set hash is added, since
//! `block_hash` binds header `h` and through it `ValidatorsHash`.
//! [`certificate_for`] makes that true in code (P2-R14): it recomputes header
//! `h`'s hash, the served set's `ValidatorsHash` and the commit's
//! `LastCommitHash` with CometBFT's encodings and simple Merkle tree, and
//! requires them to match `block_hash`, header `h` and header `h+1`.

use serde_json::Value;
use sha2::Sha256;
use sha3::Digest;

use super::wire::{CheckpointCertificate, PUBLIC_KEY_BYTES, VERSION};
use crate::checkpoint::VoteSet;

/// Versioned tag at the head of every present leaf.
pub const LEAF_TAG: &[u8] = b"dytallix/tower-vote-leaf/v1";
/// `SignedMsgType` of a precommit.
pub const PRECOMMIT: u8 = 2;
/// The JSON `pub_key.type` of a Dytallix ML-DSA-65 validator key.
pub const PUB_KEY_TYPE: &str = "cometbft/PubKeyMlDsa65";
/// Validator address length (SHA-256 of the key, truncated).
pub const ADDRESS_BYTES: usize = 20;
/// Go's zero `time.Time` (0001-01-01T00:00:00Z), the timestamp of an absent entry.
pub const ZERO_TIME: Timestamp = Timestamp {
    seconds: -62_135_596_800,
    nanos: 0,
};

/// Why a commit could not be parsed or certified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VoteRootError {
    /// The JSON is not the expected RPC shape.
    Json(String),
    /// The commit height differs from the requested height.
    Height,
    /// The commit's block ID hash differs from the requested block hash.
    BlockHash,
    /// The block header's chain id differs from the requested chain id.
    ChainId,
    /// The validator set is for a different height.
    ValidatorHeight,
    /// The validator set and the commit have different sizes.
    ValidatorCount,
    /// Entry `i`: address does not match the validator (or its key).
    Address(u32),
    /// Entry `i`: the signature does not verify over the recomputed sign bytes.
    Signature(u32),
    /// Commit votes for the block carry no more than 2/3 of the voting power.
    Power,
    /// Header `h` does not hash to the block hash.
    HeaderHash,
    /// The served validator set does not hash to header `h`'s `validators_hash`.
    ValidatorsHash,
    /// The commit does not hash to header `h+1`'s `last_commit_hash`.
    LastCommitHash,
    /// Entry `i` is absent but carries an address, a signature or a non-zero time.
    AbsentEntry(u32),
    /// Validator `i` has no positive voting power.
    VotingPower(u32),
    /// Block `h+2` does not authenticate header `h+1`: its `LastCommit`, or
    /// the validator set at `h+1`, fails the inner check.
    NextCommit(Box<VoteRootError>),
}

impl std::fmt::Display for VoteRootError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Json(m) => write!(f, "dytallix vote root: malformed JSON: {m}"),
            Self::Height => f.write_str("dytallix vote root: commit height differs"),
            Self::BlockHash => {
                f.write_str("dytallix vote root: commit block ID (hash or part-set header) differs")
            }
            Self::ChainId => f.write_str("dytallix vote root: chain id differs"),
            Self::ValidatorHeight => {
                f.write_str("dytallix vote root: validator set height differs")
            }
            Self::ValidatorCount => f.write_str("dytallix vote root: validator count differs"),
            Self::Address(i) => write!(f, "dytallix vote root: entry {i}: address mismatch"),
            Self::Signature(i) => write!(f, "dytallix vote root: entry {i}: bad signature"),
            Self::Power => f.write_str("dytallix vote root: no more than 2/3 power for the block"),
            Self::HeaderHash => {
                f.write_str("dytallix vote root: header hash differs from block hash")
            }
            Self::ValidatorsHash => {
                f.write_str("dytallix vote root: validator set does not match the header")
            }
            Self::LastCommitHash => {
                f.write_str("dytallix vote root: commit does not match last_commit_hash")
            }
            Self::AbsentEntry(i) => {
                write!(f, "dytallix vote root: entry {i}: malformed absent entry")
            }
            Self::VotingPower(i) => write!(f, "dytallix vote root: validator {i}: no voting power"),
            Self::NextCommit(e) => write!(f, "{e} (block h+2, authenticating header h+1)"),
        }
    }
}

impl std::error::Error for VoteRootError {}

fn bad(m: impl Into<String>) -> VoteRootError {
    VoteRootError::Json(m.into())
}

/// `BlockIDFlag` of a commit signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum BlockIdFlag {
    /// No vote received.
    Absent = 1,
    /// Voted for the commit's block.
    Commit = 2,
    /// Voted nil.
    Nil = 3,
}

/// A part-set header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartSetHeader {
    /// Number of parts.
    pub total: u32,
    /// Merkle root of the parts.
    pub hash: Vec<u8>,
}

/// A block ID.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockId {
    /// Header hash.
    pub hash: Vec<u8>,
    /// Part-set header.
    pub parts: PartSetHeader,
}

/// A protobuf `Timestamp` (UTC).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timestamp {
    /// Seconds since the Unix epoch.
    pub seconds: i64,
    /// Nanoseconds, `0 ..= 999_999_999`.
    pub nanos: i32,
}

/// One entry of `LastCommit.Signatures`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitSig {
    /// Block ID flag.
    pub flag: BlockIdFlag,
    /// Validator address (empty when absent).
    pub validator_address: Vec<u8>,
    /// Vote timestamp.
    pub timestamp: Timestamp,
    /// ML-DSA-65 signature (empty when absent).
    pub signature: Vec<u8>,
}

/// `LastCommit` of block `h+1`: the commit for height `h`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Commit {
    /// Chain id from the header of block `h+1`.
    pub chain_id: String,
    /// Committed height `h`.
    pub height: u64,
    /// Commit round.
    pub round: i32,
    /// The committed block's ID.
    pub block_id: BlockId,
    /// Signatures in validator-set order at `h`.
    pub signatures: Vec<CommitSig>,
    /// Header of block `h+1`, which carries this commit's hash.
    pub next_header: Header,
}

/// A block header, with every field `Header.Hash` covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    /// `version.block`.
    pub version_block: u64,
    /// `version.app`.
    pub version_app: u64,
    /// Chain id.
    pub chain_id: String,
    /// Height.
    pub height: u64,
    /// Block time.
    pub time: Timestamp,
    /// Previous block's ID.
    pub last_block_id: BlockId,
    /// Hash of the previous block's commit.
    pub last_commit_hash: Vec<u8>,
    /// Transactions hash.
    pub data_hash: Vec<u8>,
    /// Hash of the validator set at this height.
    pub validators_hash: Vec<u8>,
    /// Hash of the next validator set.
    pub next_validators_hash: Vec<u8>,
    /// Consensus params hash.
    pub consensus_hash: Vec<u8>,
    /// Application state hash.
    pub app_hash: Vec<u8>,
    /// Hash of the previous block's results.
    pub last_results_hash: Vec<u8>,
    /// Evidence hash.
    pub evidence_hash: Vec<u8>,
    /// Proposer address.
    pub proposer_address: Vec<u8>,
}

/// One validator from `/validators`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Validator {
    /// Address (SHA-256 of the key, first 20 bytes).
    pub address: Vec<u8>,
    /// ML-DSA-65 public key (1,952 bytes).
    pub public_key: Vec<u8>,
    /// Voting power.
    pub voting_power: i64,
}

/// The validator set at a height, in set order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatorSet {
    /// Height the set is for.
    pub height: u64,
    /// The validators.
    pub validators: Vec<Validator>,
}

// ------------------------------------------------------------- JSON parsing

/// Accept a JSON-RPC body (`{"result": ...}`) or the bare result.
pub(crate) fn result(json: &str) -> Result<Value, VoteRootError> {
    let mut v: Value = serde_json::from_str(json).map_err(|e| bad(e.to_string()))?;
    if v.get("error").is_some_and(|e| !e.is_null()) {
        return Err(bad("RPC error response"));
    }
    Ok(match v.get_mut("result") {
        Some(r) => r.take(),
        None => v,
    })
}

pub(crate) fn field<'a>(v: &'a Value, key: &str) -> Result<&'a Value, VoteRootError> {
    v.get(key).ok_or_else(|| bad(format!("missing {key}")))
}

pub(crate) fn string<'a>(v: &'a Value, key: &str) -> Result<&'a str, VoteRootError> {
    field(v, key)?
        .as_str()
        .ok_or_else(|| bad(format!("{key} is not a string")))
}

/// A decimal integer served as a JSON string.
pub(crate) fn dec_string<T: std::str::FromStr>(v: &Value, key: &str) -> Result<T, VoteRootError> {
    let s = string(v, key)?;
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit() || b == b'-') {
        return Err(bad(format!("{key} is not a decimal")));
    }
    s.parse().map_err(|_| bad(format!("{key} out of range")))
}

pub(crate) fn hex(s: &str) -> Result<Vec<u8>, VoteRootError> {
    if !s.len().is_multiple_of(2) {
        return Err(bad("odd hex length"));
    }
    (0..s.len())
        .step_by(2)
        .map(|i| {
            s.get(i..i + 2)
                .and_then(|p| u8::from_str_radix(p, 16).ok())
                .ok_or_else(|| bad("bad hex"))
        })
        .collect()
}

/// Standard base64 with padding.
pub(crate) fn base64(s: &str) -> Result<Vec<u8>, VoteRootError> {
    fn val(c: u8) -> Option<u32> {
        Some(match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return None,
        } as u32)
    }
    let b = s.as_bytes();
    if !b.len().is_multiple_of(4) {
        return Err(bad("base64 length"));
    }
    let mut out = Vec::with_capacity(b.len() / 4 * 3);
    for (n, chunk) in b.chunks(4).enumerate() {
        let last = n + 1 == b.len() / 4;
        let pad = chunk.iter().rev().take_while(|&&c| c == b'=').count();
        if pad > 2 || (pad > 0 && !last) {
            return Err(bad("base64 padding"));
        }
        let mut acc = 0u32;
        for &c in &chunk[..4 - pad] {
            acc = (acc << 6) | val(c).ok_or_else(|| bad("base64 character"))?;
        }
        acc <<= 6 * pad as u32;
        let bytes = acc.to_be_bytes();
        // Non-canonical trailing bits are refused.
        if (pad == 1 && bytes[3] != 0) || (pad == 2 && (bytes[2] | bytes[3]) != 0) {
            return Err(bad("base64 trailing bits"));
        }
        out.extend_from_slice(&bytes[1..4 - pad]);
    }
    Ok(out)
}

/// Days from 1970-01-01 to a proleptic Gregorian date.
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * ((m + 9) % 12) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// Parse a UTC RFC 3339 timestamp as Go's `RFC3339Nano` writes it:
/// `YYYY-MM-DDTHH:MM:SS[.f{1,9}]Z`.
pub fn parse_timestamp(s: &str) -> Result<Timestamp, VoteRootError> {
    let err = || bad(format!("timestamp {s:?}"));
    let b = s.as_bytes();
    if b.len() < 20
        || b[4] != b'-'
        || b[7] != b'-'
        || b[10] != b'T'
        || b[13] != b':'
        || b[16] != b':'
    {
        return Err(err());
    }
    let num = |r: std::ops::Range<usize>| -> Result<i64, VoteRootError> {
        let p = &b[r];
        if !p.iter().all(u8::is_ascii_digit) {
            return Err(err());
        }
        Ok(p.iter().fold(0, |a, &c| a * 10 + (c - b'0') as i64))
    };
    let (y, mo, d) = (num(0..4)?, num(5..7)?, num(8..10)?);
    let (h, mi, sec) = (num(11..13)?, num(14..16)?, num(17..19)?);
    let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let month_days = [
        31,
        if leap { 29 } else { 28 },
        31,
        30,
        31,
        30,
        31,
        31,
        30,
        31,
        30,
        31,
    ];
    if !(1..=12).contains(&mo)
        || d < 1
        || d > month_days[mo as usize - 1]
        || h > 23
        || mi > 59
        || sec > 59
    {
        return Err(err());
    }
    let rest = &b[19..];
    let nanos = match rest {
        [b'Z'] => 0,
        [b'.', frac @ .., b'Z']
            if (1..=9).contains(&frac.len()) && frac.iter().all(u8::is_ascii_digit) =>
        {
            frac.iter().fold(0i64, |a, &c| a * 10 + (c - b'0') as i64)
                * 10i64.pow(9 - frac.len() as u32)
        }
        _ => return Err(err()),
    };
    Ok(Timestamp {
        seconds: days_from_civil(y, mo, d) * 86_400 + h * 3_600 + mi * 60 + sec,
        nanos: nanos as i32,
    })
}

pub(crate) fn block_id(v: &Value) -> Result<BlockId, VoteRootError> {
    let parts = field(v, "parts")?;
    let total = field(parts, "total")?
        .as_u64()
        .and_then(|t| u32::try_from(t).ok())
        .ok_or_else(|| bad("parts.total"))?;
    Ok(BlockId {
        hash: hex(string(v, "hash")?)?,
        parts: PartSetHeader {
            total,
            hash: hex(string(parts, "hash")?)?,
        },
    })
}

/// Parse `block?height=h+1` and return its `LastCommit` (the commit for `h`),
/// with the chain id from the header. Refuses a header whose `last_block_id`
/// differs from the commit's block ID or whose height is not `h+1`.
pub fn parse_block(json: &str) -> Result<Commit, VoteRootError> {
    let r = result(json)?;
    let block = field(&r, "block")?;
    let next_header = header_from(field(block, "header")?)?;
    let last = field(block, "last_commit")?;
    let height: u64 = dec_string(last, "height")?;
    if next_header.height != height.wrapping_add(1) {
        return Err(bad("header height is not commit height + 1"));
    }
    let round = field(last, "round")?
        .as_i64()
        .and_then(|r| i32::try_from(r).ok())
        .filter(|r| *r >= 0)
        .ok_or_else(|| bad("round"))?;
    let id = block_id(field(last, "block_id")?)?;
    if next_header.last_block_id != id {
        return Err(bad(
            "header last_block_id differs from last_commit.block_id",
        ));
    }
    let signatures = field(last, "signatures")?
        .as_array()
        .ok_or_else(|| bad("signatures"))?
        .iter()
        .map(commit_sig)
        .collect::<Result<_, _>>()?;
    Ok(Commit {
        chain_id: next_header.chain_id.clone(),
        height,
        round,
        block_id: id,
        signatures,
        next_header,
    })
}

/// Parse `block?height=h` and return header `h`.
pub fn parse_header(json: &str) -> Result<Header, VoteRootError> {
    let r = result(json)?;
    header_from(field(field(&r, "block")?, "header")?)
}

fn header_from(h: &Value) -> Result<Header, VoteRootError> {
    let version = field(h, "version")?;
    let hx = |key: &str| hex(string(h, key)?);
    Ok(Header {
        version_block: dec_string(version, "block")?,
        version_app: dec_string(version, "app")?,
        chain_id: string(h, "chain_id")?.to_owned(),
        height: dec_string(h, "height")?,
        time: parse_timestamp(string(h, "time")?)?,
        last_block_id: block_id(field(h, "last_block_id")?)?,
        last_commit_hash: hx("last_commit_hash")?,
        data_hash: hx("data_hash")?,
        validators_hash: hx("validators_hash")?,
        next_validators_hash: hx("next_validators_hash")?,
        consensus_hash: hx("consensus_hash")?,
        app_hash: hx("app_hash")?,
        last_results_hash: hx("last_results_hash")?,
        evidence_hash: hx("evidence_hash")?,
        proposer_address: hx("proposer_address")?,
    })
}

fn commit_sig(v: &Value) -> Result<CommitSig, VoteRootError> {
    let flag = match field(v, "block_id_flag")?.as_u64() {
        Some(1) => BlockIdFlag::Absent,
        Some(2) => BlockIdFlag::Commit,
        Some(3) => BlockIdFlag::Nil,
        _ => return Err(bad("block_id_flag")),
    };
    let signature = match field(v, "signature")? {
        Value::Null => Vec::new(),
        Value::String(s) => base64(s)?,
        _ => return Err(bad("signature")),
    };
    let sig = CommitSig {
        flag,
        validator_address: hex(string(v, "validator_address")?)?,
        timestamp: parse_timestamp(string(v, "timestamp")?)?,
        signature,
    };
    let present = flag != BlockIdFlag::Absent;
    if present != (sig.validator_address.len() == ADDRESS_BYTES)
        || present == sig.signature.is_empty()
        || (!present && sig.timestamp != ZERO_TIME)
    {
        return Err(bad(
            "absent entries carry no address, signature or time; others carry both",
        ));
    }
    Ok(sig)
}

/// Parse `validators?height=h` (one page holding the whole set).
pub fn parse_validators(json: &str) -> Result<ValidatorSet, VoteRootError> {
    let r = result(json)?;
    let list = field(&r, "validators")?
        .as_array()
        .ok_or_else(|| bad("validators"))?;
    let total: usize = dec_string(&r, "total")?;
    let count: usize = dec_string(&r, "count")?;
    if total != list.len() || count != list.len() {
        return Err(bad("validator page is not the whole set"));
    }
    let validators = list
        .iter()
        .map(|v| {
            let key = field(v, "pub_key")?;
            if string(key, "type")? != PUB_KEY_TYPE {
                return Err(bad("validator key is not ML-DSA-65"));
            }
            let public_key = base64(string(key, "value")?)?;
            if public_key.len() != PUBLIC_KEY_BYTES {
                return Err(bad("validator key length"));
            }
            let voting_power: i64 = dec_string(v, "voting_power")?;
            if voting_power <= 0 {
                return Err(bad("voting power"));
            }
            Ok(Validator {
                address: hex(string(v, "address")?)?,
                public_key,
                voting_power,
            })
        })
        .collect::<Result<_, _>>()?;
    Ok(ValidatorSet {
        height: dec_string(&r, "block_height")?,
        validators,
    })
}

// ------------------------------------------------------------- sign bytes

fn varint(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

fn bytes_field(out: &mut Vec<u8>, tag: u8, data: &[u8]) {
    out.push(tag);
    varint(out, data.len() as u64);
    out.extend_from_slice(data);
}

/// CometBFT `VoteSignBytes`: the uvarint-length-delimited protobuf
/// `CanonicalVote`. Zero scalars and empty bytes are omitted; the timestamp is
/// always written; `block_id = None` (nil and absent votes) omits field 4.
pub fn canonical_vote_sign_bytes(
    msg_type: u8,
    chain_id: &str,
    height: i64,
    round: i64,
    block_id: Option<&BlockId>,
    timestamp: Timestamp,
) -> Vec<u8> {
    let mut m = Vec::with_capacity(160);
    if msg_type != 0 {
        m.push(0x08);
        varint(&mut m, msg_type as u64);
    }
    if height != 0 {
        m.push(0x11);
        m.extend_from_slice(&height.to_le_bytes());
    }
    if round != 0 {
        m.push(0x19);
        m.extend_from_slice(&round.to_le_bytes());
    }
    // CanonicalizeBlockID returns nil for a zero block ID.
    if let Some(id) = block_id
        .filter(|id| !(id.hash.is_empty() && id.parts.total == 0 && id.parts.hash.is_empty()))
    {
        let mut psh = Vec::new();
        if id.parts.total != 0 {
            psh.push(0x08);
            varint(&mut psh, id.parts.total as u64);
        }
        if !id.parts.hash.is_empty() {
            bytes_field(&mut psh, 0x12, &id.parts.hash);
        }
        let mut bid = Vec::new();
        if !id.hash.is_empty() {
            bytes_field(&mut bid, 0x0a, &id.hash);
        }
        bytes_field(&mut bid, 0x12, &psh);
        bytes_field(&mut m, 0x22, &bid);
    }
    let mut ts = Vec::new();
    if timestamp.seconds != 0 {
        ts.push(0x08);
        varint(&mut ts, timestamp.seconds as u64);
    }
    if timestamp.nanos != 0 {
        ts.push(0x10);
        varint(&mut ts, timestamp.nanos as i64 as u64);
    }
    bytes_field(&mut m, 0x2a, &ts);
    if !chain_id.is_empty() {
        bytes_field(&mut m, 0x32, chain_id.as_bytes());
    }
    let mut out = Vec::with_capacity(m.len() + 2);
    varint(&mut out, m.len() as u64);
    out.extend(m);
    out
}

impl Commit {
    /// The precommit sign bytes of entry `index` under `chain_id`, or `None`
    /// for an absent entry (or an index out of range).
    pub fn sign_bytes(&self, chain_id: &str, index: usize) -> Option<Vec<u8>> {
        let sig = self.signatures.get(index)?;
        let id = match sig.flag {
            BlockIdFlag::Absent => return None,
            BlockIdFlag::Commit => Some(&self.block_id),
            BlockIdFlag::Nil => None,
        };
        Some(canonical_vote_sign_bytes(
            PRECOMMIT,
            chain_id,
            self.height as i64,
            self.round as i64,
            id,
            sig.timestamp,
        ))
    }
}

// ------------------------------------------------------------- chain hashes

/// CometBFT's simple Merkle root (`merkle.HashFromByteSlices`): SHA-256,
/// leaf `0x00 ‖ item`, inner `0x01 ‖ l ‖ r`, split at the largest power of two
/// below the length; the empty tree is SHA-256 of nothing.
pub fn merkle_root(items: &[Vec<u8>]) -> [u8; 32] {
    match items.len() {
        0 => Sha256::digest([]).into(),
        1 => {
            let mut h = Sha256::new();
            h.update([0u8]);
            h.update(&items[0]);
            h.finalize().into()
        }
        n => {
            let k = 1usize << (usize::BITS - 1 - (n - 1).leading_zeros());
            let mut h = Sha256::new();
            h.update([1u8]);
            h.update(merkle_root(&items[..k]));
            h.update(merkle_root(&items[k..]));
            h.finalize().into()
        }
    }
}

/// `google.protobuf.Timestamp` message bytes (no outer tag).
fn timestamp_proto(t: Timestamp) -> Vec<u8> {
    let mut out = Vec::new();
    if t.seconds != 0 {
        out.push(0x08);
        varint(&mut out, t.seconds as u64);
    }
    if t.nanos != 0 {
        out.push(0x10);
        varint(&mut out, t.nanos as i64 as u64);
    }
    out
}

/// `tendermint.types.BlockID` message bytes; the part-set header is
/// non-nullable and always written.
fn block_id_proto(id: &BlockId) -> Vec<u8> {
    let mut psh = Vec::new();
    if id.parts.total != 0 {
        psh.push(0x08);
        varint(&mut psh, id.parts.total as u64);
    }
    if !id.parts.hash.is_empty() {
        bytes_field(&mut psh, 0x12, &id.parts.hash);
    }
    let mut out = Vec::new();
    if !id.hash.is_empty() {
        bytes_field(&mut out, 0x0a, &id.hash);
    }
    bytes_field(&mut out, 0x12, &psh);
    out
}

/// `cdcEncode` of bytes or a string: a `BytesValue`/`StringValue`, empty when
/// the value is empty.
fn wrapped_bytes(v: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    if !v.is_empty() {
        bytes_field(&mut out, 0x0a, v);
    }
    out
}

impl Header {
    /// CometBFT `Header.Hash`: the simple Merkle root over the 14 encoded
    /// fields.
    pub fn hash(&self) -> [u8; 32] {
        let mut version = Vec::new();
        if self.version_block != 0 {
            version.push(0x08);
            varint(&mut version, self.version_block);
        }
        if self.version_app != 0 {
            version.push(0x10);
            varint(&mut version, self.version_app);
        }
        let mut height = Vec::new();
        if self.height != 0 {
            height.push(0x08);
            varint(&mut height, self.height);
        }
        merkle_root(&[
            version,
            wrapped_bytes(self.chain_id.as_bytes()),
            height,
            timestamp_proto(self.time),
            block_id_proto(&self.last_block_id),
            wrapped_bytes(&self.last_commit_hash),
            wrapped_bytes(&self.data_hash),
            wrapped_bytes(&self.validators_hash),
            wrapped_bytes(&self.next_validators_hash),
            wrapped_bytes(&self.consensus_hash),
            wrapped_bytes(&self.app_hash),
            wrapped_bytes(&self.last_results_hash),
            wrapped_bytes(&self.evidence_hash),
            wrapped_bytes(&self.proposer_address),
        ])
    }
}

impl ValidatorSet {
    /// CometBFT `ValidatorSet.Hash`: the simple Merkle root over each
    /// `SimpleValidator{pub_key: PublicKey{mldsa65 (field 4)}, voting_power}`.
    pub fn hash(&self) -> [u8; 32] {
        let items: Vec<Vec<u8>> = self
            .validators
            .iter()
            .map(|v| {
                let mut key = Vec::new();
                bytes_field(&mut key, 0x22, &v.public_key);
                let mut out = Vec::new();
                bytes_field(&mut out, 0x0a, &key);
                if v.voting_power != 0 {
                    out.push(0x10);
                    varint(&mut out, v.voting_power as u64);
                }
                out
            })
            .collect();
        merkle_root(&items)
    }
}

impl CommitSig {
    /// The `tendermint.types.CommitSig` protobuf message bytes, the item
    /// `Commit.Hash` puts in its Merkle tree.
    pub fn proto_bytes(&self) -> Vec<u8> {
        let mut out = vec![0x08, self.flag as u8];
        if !self.validator_address.is_empty() {
            bytes_field(&mut out, 0x12, &self.validator_address);
        }
        bytes_field(&mut out, 0x1a, &timestamp_proto(self.timestamp));
        if !self.signature.is_empty() {
            bytes_field(&mut out, 0x22, &self.signature);
        }
        out
    }
}

impl Commit {
    /// CometBFT `Commit.Hash` (header `h+1`'s `last_commit_hash`): the simple
    /// Merkle root over each `CommitSig` message.
    pub fn hash(&self) -> [u8; 32] {
        let items: Vec<Vec<u8>> = self.signatures.iter().map(CommitSig::proto_bytes).collect();
        merkle_root(&items)
    }
}

// ------------------------------------------------------------- leaves and R

/// The `vote` bytes of a present entry (see the module docs), or `None` for an
/// absent one. Address, timestamp and signature are taken as given.
pub fn leaf_bytes(sig: &CommitSig, sign_bytes: &[u8]) -> Option<Vec<u8>> {
    if sig.flag == BlockIdFlag::Absent {
        return None;
    }
    let mut out = Vec::with_capacity(LEAF_TAG.len() + 41 + sign_bytes.len() + sig.signature.len());
    out.extend_from_slice(LEAF_TAG);
    out.push(sig.flag as u8);
    out.extend_from_slice(&sig.validator_address);
    out.extend_from_slice(&(sig.timestamp.seconds as u64).to_be_bytes());
    out.extend_from_slice(&(sig.timestamp.nanos as u32).to_be_bytes());
    out.extend_from_slice(&(sign_bytes.len() as u32).to_be_bytes());
    out.extend_from_slice(sign_bytes);
    out.extend_from_slice(&(sig.signature.len() as u32).to_be_bytes());
    out.extend_from_slice(&sig.signature);
    Some(out)
}

/// The vote set of a commit: one position per signature entry, present
/// entries as [`leaf_bytes`] over their recomputed sign bytes. No check of
/// addresses, signatures or power; [`certificate_for`] does those.
pub(crate) fn vote_set(chain_id: &str, commit: &Commit) -> Result<VoteSet, VoteRootError> {
    let size = u32::try_from(commit.signatures.len()).map_err(|_| VoteRootError::ValidatorCount)?;
    if size == 0 {
        return Err(VoteRootError::ValidatorCount);
    }
    let votes = (0..commit.signatures.len())
        .filter_map(|i| {
            let sb = commit.sign_bytes(chain_id, i)?;
            Some((i as u32, leaf_bytes(&commit.signatures[i], &sb)?))
        })
        .collect();
    Ok(VoteSet { size, votes })
}

/// The tower certificate for block `height` with hash `block_hash`, from
/// `header` (header `height`, from `block?height=h`), `commit` (`LastCommit`
/// of block `height + 1`, with its header) and the validator set at `height`:
/// the signed message (digest = `R`), `R`, and the vote set.
///
/// Refuses unless, under `chain_id` and for `height`:
/// - `header` hashes to `block_hash`, and the commit and header `h+1` name it;
/// - the served set hashes to header `h`'s `validators_hash` and has one
///   validator per entry, each with positive power and address = its key's;
/// - the commit hashes to header `h+1`'s `last_commit_hash`;
/// - absent entries are empty (no address, no signature, zero time), present
///   entries carry their validator's address;
/// - commit votes carry more than 2/3 of the power, and every present
///   signature verifies over the recomputed sign bytes;
/// - given `next` (`LastCommit` of block `h+2`, with its header, and the
///   validator set at `h+1`), header `h+1` is authenticated too (P2-R69): the
///   set hashes to header `h`'s `next_validators_hash` and header `h+1`'s
///   `validators_hash`, and the commit for `h+1` passes the same vote checks
///   for `hash(header h+1)` under it. `R` does not depend on `next`; openings
///   over kept `h`/`h+1` data pass `None`.
#[allow(clippy::too_many_arguments)]
pub fn certificate_for(
    chain_id: &str,
    epoch: u64,
    height: u64,
    block_hash: &[u8; 32],
    header: &Header,
    commit: &Commit,
    validators: &ValidatorSet,
    next: Option<(&Commit, &ValidatorSet)>,
) -> Result<(Vec<u8>, [u8; 32], VoteSet), VoteRootError> {
    if commit.chain_id != chain_id
        || commit.next_header.chain_id != chain_id
        || header.chain_id != chain_id
    {
        return Err(VoteRootError::ChainId);
    }
    if commit.height != height
        || header.height != height
        || commit.next_header.height != height.wrapping_add(1)
    {
        return Err(VoteRootError::Height);
    }
    if header.hash() != *block_hash {
        return Err(VoteRootError::HeaderHash);
    }
    // The full BlockID, part-set header included: block h+1 names exactly
    // the block the commit signed.
    if commit.block_id.hash.as_slice() != block_hash
        || commit.next_header.last_block_id != commit.block_id
    {
        return Err(VoteRootError::BlockHash);
    }
    if validators.height != height {
        return Err(VoteRootError::ValidatorHeight);
    }
    if validators.validators.len() != commit.signatures.len() {
        return Err(VoteRootError::ValidatorCount);
    }
    if validators.hash().as_slice() != header.validators_hash {
        return Err(VoteRootError::ValidatorsHash);
    }
    if commit.hash().as_slice() != commit.next_header.last_commit_hash {
        return Err(VoteRootError::LastCommitHash);
    }
    check_votes(chain_id, commit, validators)?;
    if let Some((next_commit, next_validators)) = next {
        check_next(
            chain_id,
            height,
            header,
            commit,
            next_commit,
            next_validators,
        )
        .map_err(|e| VoteRootError::NextCommit(Box::new(e)))?;
    }
    let set = vote_set(chain_id, commit)?;
    let r = set.root().map_err(|_| VoteRootError::ValidatorCount)?;
    let message = CheckpointCertificate {
        version: VERSION,
        epoch,
        height,
        block_hash: *block_hash,
        digest: r,
        key_id: [0; 32],
        signature: Vec::new(),
    }
    .message(chain_id)
    .map_err(|e| bad(e.to_string()))?;
    Ok((message, r, set))
}

/// Header `h+1` (`commit.next_header`) is authenticated by `next_commit`
/// (`LastCommit` of block `h+2`) under `next_validators`, the set at `h+1`
/// that the already authenticated header `h` names.
fn check_next(
    chain_id: &str,
    height: u64,
    header: &Header,
    commit: &Commit,
    next_commit: &Commit,
    next_validators: &ValidatorSet,
) -> Result<(), VoteRootError> {
    if next_commit.chain_id != chain_id || next_commit.next_header.chain_id != chain_id {
        return Err(VoteRootError::ChainId);
    }
    let next = height.wrapping_add(1);
    if next_commit.height != next || next_commit.next_header.height != next.wrapping_add(1) {
        return Err(VoteRootError::Height);
    }
    if next_validators.height != next {
        return Err(VoteRootError::ValidatorHeight);
    }
    if next_validators.validators.len() != next_commit.signatures.len() {
        return Err(VoteRootError::ValidatorCount);
    }
    let set = next_validators.hash();
    if set.as_slice() != header.next_validators_hash
        || set.as_slice() != commit.next_header.validators_hash
    {
        return Err(VoteRootError::ValidatorsHash);
    }
    if next_commit.block_id.hash.as_slice() != commit.next_header.hash() {
        return Err(VoteRootError::BlockHash);
    }
    check_votes(chain_id, next_commit, next_validators)
}

/// The vote checks of [`certificate_for`] on `commit` under `validators`
/// (one validator per entry, counts already equal): positive powers,
/// addresses, empty absent entries, commit votes over 2/3 of the power, and
/// every present signature.
fn check_votes(
    chain_id: &str,
    commit: &Commit,
    validators: &ValidatorSet,
) -> Result<(), VoteRootError> {
    let (mut total, mut for_block) = (0u128, 0u128);
    for (i, (sig, v)) in commit
        .signatures
        .iter()
        .zip(&validators.validators)
        .enumerate()
    {
        let i = i as u32;
        if v.voting_power <= 0 {
            return Err(VoteRootError::VotingPower(i));
        }
        total += v.voting_power as u128;
        if v.address[..] != Sha256::digest(&v.public_key)[..ADDRESS_BYTES] {
            return Err(VoteRootError::Address(i));
        }
        if sig.flag == BlockIdFlag::Absent {
            if !sig.validator_address.is_empty()
                || !sig.signature.is_empty()
                || sig.timestamp != ZERO_TIME
            {
                return Err(VoteRootError::AbsentEntry(i));
            }
            continue;
        }
        if sig.validator_address != v.address {
            return Err(VoteRootError::Address(i));
        }
        if sig.flag == BlockIdFlag::Commit {
            for_block += v.voting_power as u128;
        }
    }
    if 3 * for_block <= 2 * total {
        return Err(VoteRootError::Power);
    }
    for (i, v) in validators.validators.iter().enumerate() {
        if let Some(sb) = commit.sign_bytes(chain_id, i) {
            if !super::verify(&v.public_key, &sb, &commit.signatures[i].signature) {
                return Err(VoteRootError::Signature(i as u32));
            }
        }
    }
    Ok(())
}
