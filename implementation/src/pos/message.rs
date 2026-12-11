//! Chain-agnostic certificate v2 message and vote root (paper §4, C5).
//!
//! The committee signs, with one ML-DSA-65 key per epoch,
//! `DOMAIN || len16(chain) || chain || epoch_be64 || height_be64 || len16(block) || block
//!  || vset_hash || key_id || R`,
//! where `R` is the root of a fixed-shape binary Merkle tree over the epoch's `N` validator
//! positions, padded to a power of two with the absent marker. Leaves and nodes are
//! domain-separated so an internal digest cannot be presented as a leaf (Theorem `tower`).

use sha3::{Digest, Sha3_256};

use super::adapter::{CheckedVoteSet, ValidatorEntry, Vote};

/// Domain tag of the certificate message.
pub const CERTIFICATE_DOMAIN: &[u8] = b"core/checkpoint-certificate/v2";
/// Domain tag of the rotation message (Rule 3: names `e+1` and the key-setup run).
pub const ROTATION_DOMAIN: &[u8] = b"core/committee-rotation/v2";
/// Domain of the re-anchor message (Rule 4).
pub const REANCHOR_DOMAIN: &[u8] = b"core/re-anchor/v2";
/// Domain of a re-key authorisation (Rule rekey, provenance): a seat holder of index e′'s
/// committee names e′, the run that set up the key and the key itself.
pub const REKEY_AUTH_DOMAIN: &[u8] = b"core/re-key-authorisation/v1";
const LEAF: u8 = 0x00;
const NODE: u8 = 0x01;
const ABSENT: &[u8] = b"core/absent";

/// Message-encoding failures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MessageError {
    /// A variable-length field exceeds 65,535 bytes.
    FieldTooLong(&'static str),
}

fn put16(out: &mut Vec<u8>, name: &'static str, bytes: &[u8]) -> Result<(), MessageError> {
    let len = u16::try_from(bytes.len()).map_err(|_| MessageError::FieldTooLong(name))?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(bytes);
    Ok(())
}

/// `SHA3-256(public_key)`.
pub fn key_id(public_key: &[u8]) -> [u8; 32] {
    Sha3_256::digest(public_key).into()
}

/// Hash of a validator set in canonical order: weights, schemes and keys.
pub fn vset_hash(validators: &[ValidatorEntry]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"core/validator-set/v2");
    h.update((validators.len() as u64).to_be_bytes());
    for v in validators {
        h.update(v.weight.to_be_bytes());
        h.update((v.scheme.len() as u16).to_be_bytes());
        h.update(v.scheme.as_bytes());
        h.update((v.public_key.len() as u32).to_be_bytes());
        h.update(&v.public_key);
    }
    h.finalize().into()
}

/// Leaf digest of position `i`: `H(0x00 || i_be64 || content)`, content being
/// `len32(sign_bytes) || sign_bytes || signature` or the absent marker.
pub fn leaf(i: u64, vote: Option<&Vote>) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update([LEAF]);
    h.update(i.to_be_bytes());
    match vote {
        Some(v) => {
            h.update((v.sign_bytes.len() as u32).to_be_bytes());
            h.update(&v.sign_bytes);
            h.update(&v.signature);
        }
        None => h.update(ABSENT),
    }
    h.finalize().into()
}

fn node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update([NODE]);
    h.update(l);
    h.update(r);
    h.finalize().into()
}

/// Leaves of the canonical tree: one per position, padded with absent leaves to `2^depth`.
fn leaves(slots: &[Option<Vote>]) -> Vec<[u8; 32]> {
    let width = slots.len().max(1).next_power_of_two();
    (0..width).map(|i| leaf(i as u64, slots.get(i).and_then(|s| s.as_ref()))).collect()
}

/// Vote root `R` of a checked vote set.
pub fn vote_root(slots: &[Option<Vote>]) -> [u8; 32] {
    let mut level = leaves(slots);
    while level.len() > 1 {
        level = level.chunks(2).map(|p| node(&p[0], &p[1])).collect();
    }
    level[0]
}

/// Opening of position `i`: sibling digests bottom first (C5; `log2` of the padded width).
pub fn open(slots: &[Option<Vote>], i: usize) -> Vec<[u8; 32]> {
    let mut level = leaves(slots);
    let mut idx = i;
    let mut path = Vec::new();
    while level.len() > 1 {
        path.push(level[idx ^ 1]);
        level = level.chunks(2).map(|p| node(&p[0], &p[1])).collect();
        idx /= 2;
    }
    path
}

/// Check an opening of position `i` among `n` positions against `root`. The shape is fixed
/// by `n`, so a path of the wrong length is refused.
pub fn verify_opening(root: &[u8; 32], n: usize, i: usize, vote: Option<&Vote>, path: &[[u8; 32]]) -> bool {
    let width = n.max(1).next_power_of_two();
    if i >= width || path.len() != width.trailing_zeros() as usize {
        return false;
    }
    let mut acc = leaf(i as u64, vote);
    let mut idx = i;
    for sib in path {
        acc = if idx.is_multiple_of(2) { node(&acc, sib) } else { node(sib, &acc) };
        idx /= 2;
    }
    &acc == root
}

/// The bytes the committee signs for a checked vote set.
pub fn certificate_message(
    chain_id: &str,
    epoch: u64,
    set: &CheckedVoteSet,
    epoch_public_key: &[u8],
) -> Result<Vec<u8>, MessageError> {
    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(CERTIFICATE_DOMAIN);
    put16(&mut out, "chain_id", chain_id.as_bytes())?;
    out.extend_from_slice(&epoch.to_be_bytes());
    out.extend_from_slice(&set.height.to_be_bytes());
    put16(&mut out, "block_hash", &set.block_hash)?;
    out.extend_from_slice(&vset_hash(&set.validators));
    out.extend_from_slice(&key_id(epoch_public_key));
    out.extend_from_slice(&vote_root(&set.slots));
    Ok(out)
}

/// The bytes epoch `e`'s committee signs to hand over to `e+1`'s key (Rule 3): the message
/// names the next epoch index and the key-setup run that produced the key.
pub fn rotation_message(
    chain_id: &str,
    next_epoch: u64,
    run_id: &[u8; 32],
    next_public_key: &[u8],
) -> Result<Vec<u8>, MessageError> {
    let mut out = Vec::with_capacity(64 + next_public_key.len());
    out.extend_from_slice(ROTATION_DOMAIN);
    put16(&mut out, "chain_id", chain_id.as_bytes())?;
    out.extend_from_slice(&next_epoch.to_be_bytes());
    out.extend_from_slice(run_id);
    put16(&mut out, "next_public_key", next_public_key)?;
    Ok(out)
}

/// The bytes a re-anchor block carries (Rule 4): epoch `epoch`'s key is lost before its
/// rotation, so a recovery committee's new key replaces the key `previous_key_id` from
/// `epoch` on. Validators anchor it with their own recorded commit, not a committee signature.
pub fn reanchor_message(
    chain_id: &str,
    epoch: u64,
    previous_key_id: &[u8; 32],
    new_public_key: &[u8],
) -> Result<Vec<u8>, MessageError> {
    let mut out = Vec::with_capacity(64 + new_public_key.len());
    out.extend_from_slice(REANCHOR_DOMAIN);
    put16(&mut out, "chain_id", chain_id.as_bytes())?;
    out.extend_from_slice(&epoch.to_be_bytes());
    out.extend_from_slice(previous_key_id);
    put16(&mut out, "new_public_key", new_public_key)?;
    Ok(out)
}

/// What a seat holder of index `epoch`'s committee signs to authorise `new_public_key`, set up
/// in run `run_id`, as the re-key block's new key (Rule rekey). A re-key block carries one
/// payload per authorisation: these bytes, then the holder's position (u32, big-endian) and
/// its signature (u16 length prefix).
pub fn rekey_authorisation_message(
    chain_id: &str,
    epoch: u64,
    run_id: &[u8; 32],
    new_public_key: &[u8],
) -> Result<Vec<u8>, MessageError> {
    let mut out = Vec::with_capacity(80 + new_public_key.len());
    out.extend_from_slice(REKEY_AUTH_DOMAIN);
    put16(&mut out, "chain_id", chain_id.as_bytes())?;
    out.extend_from_slice(&epoch.to_be_bytes());
    out.extend_from_slice(run_id);
    put16(&mut out, "new_public_key", new_public_key)?;
    Ok(out)
}
