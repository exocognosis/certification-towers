//! Dytallix tower wire formats and signed-message builders.
//!
//! Re-implemented from the public Dytallix `protocol-types` tower module and
//! pinned by its vectors (`tests/dytallix_wire.rs`). Fixed-width encodings,
//! fields in declared order, integers u64 big-endian:
//! - certificate (3,422 B): version u8, epoch, height, block_hash[32], digest[32],
//!   key_id[32], signature[3,309].
//! - rotation (5,302 B): version u8, effective_epoch, new_key[1,952],
//!   signer_key_id[32], signature[3,309].
//!
//! A `chain_id` is signed as a u16 big-endian length then its UTF-8 bytes.
//! `decode` fixes key and signature lengths by total length; `encode` writes the
//! fields as given.

use sha3::{Digest, Sha3_256};

/// Domain prefix of the checkpoint-certificate signed message.
pub const CERTIFICATE_DOMAIN: &[u8] = b"dytallix/checkpoint-certificate/v1";
/// Domain prefix of the committee-rotation signed message.
pub const ROTATION_DOMAIN: &[u8] = b"dytallix/committee-rotation/v1";

/// ML-DSA-65 public key size.
pub const PUBLIC_KEY_BYTES: usize = 1952;
/// ML-DSA-65 signature size.
pub const SIGNATURE_BYTES: usize = 3309;
/// Encoded certificate size: 1 + 8 + 8 + 32 + 32 + 32 + 3,309.
pub const CERTIFICATE_BYTES: usize = 3422;
/// Encoded rotation size: 1 + 8 + 1,952 + 32 + 3,309.
pub const ROTATION_BYTES: usize = 5302;
/// Encoded `certificate_conflict` transaction payload: two certificates.
pub const CONFLICT_BYTES: usize = 2 * CERTIFICATE_BYTES;

/// The only wire version.
pub const VERSION: u8 = 1;

/// Wire decoding and message-building errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireError {
    /// Input is not the exact fixed length.
    Length,
    /// Unknown wire version.
    Version,
    /// The chain id is longer than a u16 length prefix can carry.
    ChainId,
}

impl std::fmt::Display for WireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Length => "dytallix wire: wrong length",
            Self::Version => "dytallix wire: unknown version",
            Self::ChainId => "dytallix wire: chain id longer than 65535 bytes",
        })
    }
}

impl std::error::Error for WireError {}

/// `key_id = SHA3-256(public_key)` (no domain prefix).
pub fn key_id(public_key: &[u8]) -> [u8; 32] {
    Sha3_256::digest(public_key).into()
}

/// A checkpoint certificate as carried on the Dytallix wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointCertificate {
    /// Wire version (1).
    pub version: u8,
    /// Committee epoch.
    pub epoch: u64,
    /// Certified block height.
    pub height: u64,
    /// Certified block hash.
    pub block_hash: [u8; 32],
    /// 32 opaque bytes bound by the signature.
    pub digest: [u8; 32],
    /// `key_id` of the signing committee key.
    pub key_id: [u8; 32],
    /// ML-DSA-65 signature (3,309 bytes).
    pub signature: Vec<u8>,
}

/// A committee-key rotation, signed by the outgoing key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitteeRotation {
    /// Wire version (1).
    pub version: u8,
    /// First epoch under the new key.
    pub effective_epoch: u64,
    /// New ML-DSA-65 committee public key (1,952 bytes).
    pub new_key: Vec<u8>,
    /// `key_id` of the outgoing (signing) key.
    pub signer_key_id: [u8; 32],
    /// ML-DSA-65 signature (3,309 bytes).
    pub signature: Vec<u8>,
}

/// Domain, u16be chain id length, chain id bytes.
fn message_prefix(domain: &[u8], chain_id: &str) -> Result<Vec<u8>, WireError> {
    let len = u16::try_from(chain_id.len()).map_err(|_| WireError::ChainId)?;
    let mut out = Vec::with_capacity(domain.len() + 2 + chain_id.len() + 8);
    out.extend_from_slice(domain);
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(chain_id.as_bytes());
    Ok(out)
}

fn array32(bytes: &[u8]) -> [u8; 32] {
    let mut a = [0u8; 32];
    a.copy_from_slice(bytes);
    a
}

fn be_u64(bytes: &[u8]) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(bytes);
    u64::from_be_bytes(a)
}

fn check(bytes: &[u8], len: usize) -> Result<(), WireError> {
    if bytes.len() != len {
        return Err(WireError::Length);
    }
    if bytes[0] != VERSION {
        return Err(WireError::Version);
    }
    Ok(())
}

impl CheckpointCertificate {
    /// The fixed-width encoding.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(CERTIFICATE_BYTES);
        out.push(self.version);
        out.extend_from_slice(&self.epoch.to_be_bytes());
        out.extend_from_slice(&self.height.to_be_bytes());
        out.extend_from_slice(&self.block_hash);
        out.extend_from_slice(&self.digest);
        out.extend_from_slice(&self.key_id);
        out.extend_from_slice(&self.signature);
        out
    }

    /// Decode exactly `CERTIFICATE_BYTES` of version 1.
    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        check(bytes, CERTIFICATE_BYTES)?;
        Ok(Self {
            version: bytes[0],
            epoch: be_u64(&bytes[1..9]),
            height: be_u64(&bytes[9..17]),
            block_hash: array32(&bytes[17..49]),
            digest: array32(&bytes[49..81]),
            key_id: array32(&bytes[81..113]),
            signature: bytes[113..].to_vec(),
        })
    }

    /// The signed message: `CERTIFICATE_DOMAIN || len16(chain_id) || chain_id ||
    /// epoch || height || block_hash || digest`.
    pub fn message(&self, chain_id: &str) -> Result<Vec<u8>, WireError> {
        let mut out = message_prefix(CERTIFICATE_DOMAIN, chain_id)?;
        out.extend_from_slice(&self.epoch.to_be_bytes());
        out.extend_from_slice(&self.height.to_be_bytes());
        out.extend_from_slice(&self.block_hash);
        out.extend_from_slice(&self.digest);
        Ok(out)
    }
}

impl CommitteeRotation {
    /// The fixed-width encoding.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ROTATION_BYTES);
        out.push(self.version);
        out.extend_from_slice(&self.effective_epoch.to_be_bytes());
        out.extend_from_slice(&self.new_key);
        out.extend_from_slice(&self.signer_key_id);
        out.extend_from_slice(&self.signature);
        out
    }

    /// Decode exactly `ROTATION_BYTES` of version 1.
    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        check(bytes, ROTATION_BYTES)?;
        let key_end = 9 + PUBLIC_KEY_BYTES;
        Ok(Self {
            version: bytes[0],
            effective_epoch: be_u64(&bytes[1..9]),
            new_key: bytes[9..key_end].to_vec(),
            signer_key_id: array32(&bytes[key_end..key_end + 32]),
            signature: bytes[key_end + 32..].to_vec(),
        })
    }

    /// The signed message: `ROTATION_DOMAIN || len16(chain_id) || chain_id ||
    /// effective_epoch || new_key`.
    pub fn message(&self, chain_id: &str) -> Result<Vec<u8>, WireError> {
        let mut out = message_prefix(ROTATION_DOMAIN, chain_id)?;
        out.extend_from_slice(&self.effective_epoch.to_be_bytes());
        out.extend_from_slice(&self.new_key);
        Ok(out)
    }
}

/// The public `certificate_conflict` payload: two certificates for one epoch
/// under one key with different blocks, `first.encode() || second.encode()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertificateConflict {
    /// The first certificate.
    pub first: CheckpointCertificate,
    /// The second certificate.
    pub second: CheckpointCertificate,
}

impl CertificateConflict {
    /// The fixed-width encoding (6,844 B).
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(CONFLICT_BYTES);
        out.extend_from_slice(&self.first.encode());
        out.extend_from_slice(&self.second.encode());
        out
    }

    /// Decode exactly `CONFLICT_BYTES`: two version-1 certificates.
    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        if bytes.len() != CONFLICT_BYTES {
            return Err(WireError::Length);
        }
        let (first, second) = bytes.split_at(CERTIFICATE_BYTES);
        Ok(Self {
            first: CheckpointCertificate::decode(first)?,
            second: CheckpointCertificate::decode(second)?,
        })
    }
}
