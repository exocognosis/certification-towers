//! Post-quantum checkpoint certificates.
//!
//! A checkpoint certificate is **one standard ML-DSA-65 (FIPS 204) signature**, under the
//! current epoch public key, over a canonical encoding of a finalized checkpoint. A light
//! client, bridge or wallet that trusts one genesis epoch key can follow the chain's epoch
//! key rotations and check any checkpoint with an unmodified FIPS 204 verifier.
//!
//! Design rules:
//!
//! - **Domain separation lives in the message bytes.** The FIPS 204 context string is empty,
//!   so any ML-DSA-65 implementation checks a certificate as `Verify(pk, message, sig)`, and a
//!   threshold committee signs exactly what a single FIPS 204 signer would sign.
//! - **Canonical encodings.** Every field is fixed-width or length-prefixed (big-endian), and
//!   the decoders reject trailing bytes, so each certificate has exactly one byte encoding.
//! - **Key binding.** Every checkpoint message names the signing key by its key id
//!   `SHA3-256(KEY_ID_DOMAIN ‖ pk)`; every rotation message names the old and the new key.
//! - **Rotation needs no key handover.** Epoch `e`'s key signs epoch `e + 1`'s key and
//!   validator-set hash. Each committee only ever signs messages, so a dealerless committee key
//!   never has to move between committees.
//!
//! What this module does not do: it does not produce signatures. Signatures come from a
//! signing committee (see `scripts/committee_signing/`), or, for tests and development only,
//! from the centralized [`dev`] signer. The security of a certificate is the security of
//! ML-DSA-65 plus the honesty assumption of whoever holds the epoch key.

use ml_dsa::{EncodedVerifyingKey, KeyInit, MlDsa65, Signature, VerifyingKey};
use sha3::{Digest, Sha3_256};
use thiserror::Error;

/// ML-DSA-65 public key size in bytes.
pub const PUBLIC_KEY_BYTES: usize = 1952;
/// ML-DSA-65 signature size in bytes.
pub const SIGNATURE_BYTES: usize = 3309;
/// Maximum chain identifier length in bytes (it is encoded with a one-byte length prefix).
pub const MAX_CHAIN_ID_BYTES: usize = 255;

/// Domain of checkpoint signing messages.
pub const CHECKPOINT_DOMAIN: &[u8] = b"lattice-aggregation/checkpoint/v1";
/// Domain of epoch-rotation signing messages.
pub const ROTATION_DOMAIN: &[u8] = b"lattice-aggregation/epoch-rotation/v1";
/// Domain of epoch key identifiers.
pub const KEY_ID_DOMAIN: &[u8] = b"lattice-aggregation/epoch-key-id/v1";

/// Domain of version-2 checkpoint signing messages (with a vote root).
pub const CHECKPOINT_DOMAIN_V2: &[u8] = b"lattice-aggregation/checkpoint/v2";
/// Domain of the checkpoint votes that validators sign (version-2 certificates).
pub const VOTE_DOMAIN: &[u8] = b"lattice-aggregation/checkpoint-vote/v1";
/// Domain of vote-tree leaves.
pub const VOTE_LEAF_DOMAIN: u8 = 0x00;
/// Domain of vote-tree nodes.
pub const VOTE_NODE_DOMAIN: u8 = 0x01;

/// Magic prefix of an encoded [`CheckpointCertificate`].
pub const CERTIFICATE_MAGIC: &[u8; 4] = b"LACC";
/// Magic prefix of an encoded [`EpochRotation`].
pub const ROTATION_MAGIC: &[u8; 4] = b"LAER";
/// Encoding version of rotations and of certificates without a vote root.
pub const FORMAT_VERSION: u8 = 1;
/// Encoding version of certificates with a vote root.
pub const FORMAT_VERSION_V2: u8 = 2;

/// Errors from building, decoding or verifying certificates.
#[derive(Clone, Debug, Error, Eq, PartialEq)]
pub enum CheckpointError {
    /// The chain identifier is empty or longer than [`MAX_CHAIN_ID_BYTES`].
    #[error("chain id must be 1..=255 bytes, got {0}")]
    BadChainId(usize),
    /// An encoding is truncated, has trailing bytes, or has the wrong magic or version.
    #[error("malformed encoding: {0}")]
    Malformed(&'static str),
    /// The certificate or rotation is for another chain.
    #[error("certificate is for another chain")]
    WrongChain,
    /// The certificate or rotation is for another epoch than the verifier's current one.
    #[error("expected epoch {expected}, got {got}")]
    WrongEpoch {
        /// The verifier's current epoch.
        expected: u64,
        /// The epoch named by the certificate or rotation.
        got: u64,
    },
    /// The certificate names a different signing key than the verifier's epoch key.
    #[error("certificate names a different epoch key")]
    KeyMismatch,
    /// The ML-DSA-65 signature does not verify.
    #[error("ML-DSA-65 signature does not verify")]
    BadSignature,
    /// The epoch counter would overflow.
    #[error("epoch counter overflow")]
    EpochOverflow,
    /// The validator set does not hash to the expected validator-set hash.
    #[error("validator set does not match the expected hash")]
    ValidatorSetMismatch,
    /// A vote names a validator index outside the set, or repeats one.
    #[error("finality proof has a bad or repeated validator index {0}")]
    BadVoteIndex(u32),
    /// A vote's signature does not verify under its validator's key.
    #[error("vote of validator {0} does not verify")]
    BadVote(u32),
    /// The verified votes do not carry more than 2/3 of the voting power.
    #[error("votes carry {signed} of {total} voting power; more than 2/3 is required")]
    InsufficientPower {
        /// Power of the validators whose votes verified.
        signed: u128,
        /// Total power of the validator set.
        total: u128,
    },
    /// The certificate's version is not the one the verifier requires.
    #[error("expected a version-{expected} certificate, got version {got}")]
    WrongCertificateVersion {
        /// The version the verifier requires.
        expected: u8,
        /// The certificate's version.
        got: u8,
    },
    /// The operation needs a version-2 certificate (one with a vote root).
    #[error("certificate has no vote root")]
    NoVoteRoot,
    /// A vote opening does not match the certificate's vote root or the validator set.
    #[error("bad vote opening: {0}")]
    BadOpening(&'static str),
    /// A vote set does not hash to the certificate's vote root.
    #[error("vote set does not match the certificate's vote root")]
    VoteRootMismatch,
    /// Two certificates are not a conflicting pair.
    #[error("certificates do not conflict: {0}")]
    NotConflicting(&'static str),
}

/// An ML-DSA-65 epoch public key (standard 1,952-byte FIPS 204 encoding).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EpochPublicKey(pub [u8; PUBLIC_KEY_BYTES]);

impl EpochPublicKey {
    /// Parse a key from exactly [`PUBLIC_KEY_BYTES`] bytes.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, CheckpointError> {
        let arr: [u8; PUBLIC_KEY_BYTES] = bytes
            .try_into()
            .map_err(|_| CheckpointError::Malformed("public key must be 1952 bytes"))?;
        Ok(Self(arr))
    }

    /// Key identifier `SHA3-256(KEY_ID_DOMAIN ‖ pk)`.
    pub fn key_id(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(KEY_ID_DOMAIN);
        h.update(self.0);
        h.finalize().into()
    }

    /// Standard FIPS 204 ML-DSA-65 verification with an empty context string.
    pub fn verify(&self, message: &[u8], signature: &[u8; SIGNATURE_BYTES]) -> bool {
        let Ok(encoded) = EncodedVerifyingKey::<MlDsa65>::try_from(self.0.as_slice()) else {
            return false;
        };
        let Ok(sig) = Signature::<MlDsa65>::try_from(signature.as_slice()) else {
            return false;
        };
        VerifyingKey::<MlDsa65>::new(&encoded).verify_with_context(message, &[], &sig)
    }
}

fn check_chain_id(chain_id: &[u8]) -> Result<(), CheckpointError> {
    if chain_id.is_empty() || chain_id.len() > MAX_CHAIN_ID_BYTES {
        return Err(CheckpointError::BadChainId(chain_id.len()));
    }
    Ok(())
}

/// A finalized checkpoint, as the chain's consensus defines it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Checkpoint {
    /// Chain identifier, 1 to 255 bytes.
    pub chain_id: Vec<u8>,
    /// Epoch whose key certifies this checkpoint.
    pub epoch: u64,
    /// Block height of the checkpoint.
    pub height: u64,
    /// Hash of the finalized block (or state root) being certified.
    pub block_hash: [u8; 32],
    /// Hash of the validator set that finalized it.
    pub validator_set_hash: [u8; 32],
    /// Version 2: root of the vote tree over the validator set's positions (see
    /// [`VoteSet`]). `None` is a version-1 checkpoint.
    pub vote_root: Option<[u8; 32]>,
}

impl Checkpoint {
    /// The certificate format version: 2 with a vote root, 1 without.
    pub fn version(&self) -> u8 {
        if self.vote_root.is_some() {
            FORMAT_VERSION_V2
        } else {
            FORMAT_VERSION
        }
    }

    /// The exact bytes the epoch key signs:
    /// `CHECKPOINT_DOMAIN ‖ u8 |chain_id| ‖ chain_id ‖ u64 epoch ‖ u64 height ‖ block_hash ‖
    /// validator_set_hash ‖ key_id` (version 1), or the same under `CHECKPOINT_DOMAIN_V2`
    /// followed by `vote_root` (version 2).
    pub fn signing_message(&self, key_id: &[u8; 32]) -> Result<Vec<u8>, CheckpointError> {
        check_chain_id(&self.chain_id)?;
        let domain = match self.vote_root {
            Some(_) => CHECKPOINT_DOMAIN_V2,
            None => CHECKPOINT_DOMAIN,
        };
        let mut m = Vec::with_capacity(domain.len() + 1 + self.chain_id.len() + 144);
        m.extend_from_slice(domain);
        m.push(self.chain_id.len() as u8);
        m.extend_from_slice(&self.chain_id);
        m.extend_from_slice(&self.epoch.to_be_bytes());
        m.extend_from_slice(&self.height.to_be_bytes());
        m.extend_from_slice(&self.block_hash);
        m.extend_from_slice(&self.validator_set_hash);
        m.extend_from_slice(key_id);
        if let Some(root) = &self.vote_root {
            m.extend_from_slice(root);
        }
        Ok(m)
    }

    /// The vote each validator signs for this checkpoint (version 2):
    /// `VOTE_DOMAIN ‖ u8 |chain_id| ‖ chain_id ‖ u64 epoch ‖ u64 height ‖ block_hash ‖
    /// validator_set_hash`. It does not name the vote root or the epoch key, so votes exist
    /// before the committee signs.
    pub fn vote_message(&self) -> Result<Vec<u8>, CheckpointError> {
        check_chain_id(&self.chain_id)?;
        let mut m = Vec::with_capacity(VOTE_DOMAIN.len() + 1 + self.chain_id.len() + 80);
        m.extend_from_slice(VOTE_DOMAIN);
        m.push(self.chain_id.len() as u8);
        m.extend_from_slice(&self.chain_id);
        m.extend_from_slice(&self.epoch.to_be_bytes());
        m.extend_from_slice(&self.height.to_be_bytes());
        m.extend_from_slice(&self.block_hash);
        m.extend_from_slice(&self.validator_set_hash);
        Ok(m)
    }
}

/// A checkpoint plus one ML-DSA-65 signature by the epoch key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckpointCertificate {
    /// The certified checkpoint.
    pub checkpoint: Checkpoint,
    /// Key id of the signing epoch key.
    pub epoch_key_id: [u8; 32],
    /// Standard 3,309-byte ML-DSA-65 signature over [`Checkpoint::signing_message`].
    pub signature: [u8; SIGNATURE_BYTES],
}

impl CheckpointCertificate {
    /// Verify the signature under `key`. Checks only that `key` signed this checkpoint; use
    /// [`LightClient::verify_checkpoint`] to also check chain and epoch.
    pub fn verify(&self, key: &EpochPublicKey) -> Result<(), CheckpointError> {
        let key_id = key.key_id();
        if key_id != self.epoch_key_id {
            return Err(CheckpointError::KeyMismatch);
        }
        let message = self.checkpoint.signing_message(&key_id)?;
        if key.verify(&message, &self.signature) {
            Ok(())
        } else {
            Err(CheckpointError::BadSignature)
        }
    }

    /// Canonical encoding: `"LACC" ‖ version ‖ u8 |chain_id| ‖ chain_id ‖ u64 epoch ‖
    /// u64 height ‖ block_hash ‖ validator_set_hash ‖ key_id ‖ [vote_root, version 2] ‖
    /// signature`.
    pub fn to_bytes(&self) -> Result<Vec<u8>, CheckpointError> {
        check_chain_id(&self.checkpoint.chain_id)?;
        let c = &self.checkpoint;
        let mut out = Vec::with_capacity(6 + c.chain_id.len() + 144 + SIGNATURE_BYTES);
        out.extend_from_slice(CERTIFICATE_MAGIC);
        out.push(c.version());
        out.push(c.chain_id.len() as u8);
        out.extend_from_slice(&c.chain_id);
        out.extend_from_slice(&c.epoch.to_be_bytes());
        out.extend_from_slice(&c.height.to_be_bytes());
        out.extend_from_slice(&c.block_hash);
        out.extend_from_slice(&c.validator_set_hash);
        out.extend_from_slice(&self.epoch_key_id);
        if let Some(root) = &c.vote_root {
            out.extend_from_slice(root);
        }
        out.extend_from_slice(&self.signature);
        Ok(out)
    }

    /// Decode the canonical encoding of either version; rejects bad magic, unknown versions,
    /// truncation and trailing bytes. The version byte decides whether a vote root is read,
    /// so each version's bytes are rejected as the other's (their lengths differ by 32).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        let mut r = Reader::new(bytes);
        let version = r.magic_any(CERTIFICATE_MAGIC, &[FORMAT_VERSION, FORMAT_VERSION_V2])?;
        let chain_id = r.chain_id()?;
        let epoch = r.u64()?;
        let height = r.u64()?;
        let block_hash = r.array::<32>()?;
        let validator_set_hash = r.array::<32>()?;
        let epoch_key_id = r.array::<32>()?;
        let vote_root = if version == FORMAT_VERSION_V2 {
            Some(r.array::<32>()?)
        } else {
            None
        };
        let signature = r.array::<SIGNATURE_BYTES>()?;
        r.finish()?;
        Ok(Self {
            checkpoint: Checkpoint {
                chain_id,
                epoch,
                height,
                block_hash,
                validator_set_hash,
                vote_root,
            },
            epoch_key_id,
            signature,
        })
    }
}

/// Epoch `from_epoch`'s key certifies the key and validator set of epoch `from_epoch + 1`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EpochRotation {
    /// Chain identifier, 1 to 255 bytes.
    pub chain_id: Vec<u8>,
    /// The epoch whose key signs this rotation.
    pub from_epoch: u64,
    /// Hash of the next epoch's validator set.
    pub new_validator_set_hash: [u8; 32],
    /// The next epoch's public key.
    pub new_key: EpochPublicKey,
    /// Standard ML-DSA-65 signature by the `from_epoch` key over [`Self::signing_message`].
    pub signature: [u8; SIGNATURE_BYTES],
}

impl EpochRotation {
    /// The exact bytes the old epoch key signs:
    /// `ROTATION_DOMAIN ‖ u8 |chain_id| ‖ chain_id ‖ u64 from_epoch ‖ u64 to_epoch ‖
    /// old_key_id ‖ new_validator_set_hash ‖ new_key`.
    pub fn signing_message(
        chain_id: &[u8],
        from_epoch: u64,
        old_key_id: &[u8; 32],
        new_validator_set_hash: &[u8; 32],
        new_key: &EpochPublicKey,
    ) -> Result<Vec<u8>, CheckpointError> {
        check_chain_id(chain_id)?;
        let to_epoch = from_epoch
            .checked_add(1)
            .ok_or(CheckpointError::EpochOverflow)?;
        let mut m = Vec::with_capacity(ROTATION_DOMAIN.len() + 1 + chain_id.len() + 80 + 1952);
        m.extend_from_slice(ROTATION_DOMAIN);
        m.push(chain_id.len() as u8);
        m.extend_from_slice(chain_id);
        m.extend_from_slice(&from_epoch.to_be_bytes());
        m.extend_from_slice(&to_epoch.to_be_bytes());
        m.extend_from_slice(old_key_id);
        m.extend_from_slice(new_validator_set_hash);
        m.extend_from_slice(&new_key.0);
        Ok(m)
    }

    /// Verify that `old_key` signed this rotation.
    pub fn verify(&self, old_key: &EpochPublicKey) -> Result<(), CheckpointError> {
        let message = Self::signing_message(
            &self.chain_id,
            self.from_epoch,
            &old_key.key_id(),
            &self.new_validator_set_hash,
            &self.new_key,
        )?;
        if old_key.verify(&message, &self.signature) {
            Ok(())
        } else {
            Err(CheckpointError::BadSignature)
        }
    }

    /// Canonical encoding: `"LAER" ‖ version ‖ u8 |chain_id| ‖ chain_id ‖ u64 from_epoch ‖
    /// new_validator_set_hash ‖ new_key ‖ signature`.
    pub fn to_bytes(&self) -> Result<Vec<u8>, CheckpointError> {
        check_chain_id(&self.chain_id)?;
        let mut out =
            Vec::with_capacity(6 + self.chain_id.len() + 40 + PUBLIC_KEY_BYTES + SIGNATURE_BYTES);
        out.extend_from_slice(ROTATION_MAGIC);
        out.push(FORMAT_VERSION);
        out.push(self.chain_id.len() as u8);
        out.extend_from_slice(&self.chain_id);
        out.extend_from_slice(&self.from_epoch.to_be_bytes());
        out.extend_from_slice(&self.new_validator_set_hash);
        out.extend_from_slice(&self.new_key.0);
        out.extend_from_slice(&self.signature);
        Ok(out)
    }

    /// Decode the canonical encoding; rejects bad magic, unknown versions, truncation and
    /// trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        let mut r = Reader::new(bytes);
        r.magic(ROTATION_MAGIC)?;
        let chain_id = r.chain_id()?;
        let from_epoch = r.u64()?;
        let new_validator_set_hash = r.array::<32>()?;
        let new_key = EpochPublicKey(r.array::<PUBLIC_KEY_BYTES>()?);
        let signature = r.array::<SIGNATURE_BYTES>()?;
        r.finish()?;
        Ok(Self {
            chain_id,
            from_epoch,
            new_validator_set_hash,
            new_key,
            signature,
        })
    }
}

/// Verifier state of a light client, bridge or wallet: the chain, the current epoch and its
/// key. It starts from a trusted genesis key and advances only through verified rotations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LightClient {
    chain_id: Vec<u8>,
    epoch: u64,
    key: EpochPublicKey,
    certificate_version: u8,
}

impl LightClient {
    /// Trust `key` as the key of `epoch` on `chain_id`. The client accepts version-1
    /// certificates; see [`Self::with_certificate_version`].
    pub fn new(
        chain_id: Vec<u8>,
        epoch: u64,
        key: EpochPublicKey,
    ) -> Result<Self, CheckpointError> {
        check_chain_id(&chain_id)?;
        Ok(Self {
            chain_id,
            epoch,
            key,
            certificate_version: FORMAT_VERSION,
        })
    }

    /// Accept certificates of `version` only. The version is a chain parameter: one epoch key
    /// could sign both kinds of message, so a chain whose certificates carry vote roots must
    /// refuse version 1, or a certificate without a vote root would escape deaggregation and
    /// accountability.
    pub fn with_certificate_version(mut self, version: u8) -> Result<Self, CheckpointError> {
        if version != FORMAT_VERSION && version != FORMAT_VERSION_V2 {
            return Err(CheckpointError::Malformed("unknown certificate version"));
        }
        self.certificate_version = version;
        Ok(self)
    }

    /// The certificate version this client accepts.
    pub fn certificate_version(&self) -> u8 {
        self.certificate_version
    }

    /// The current epoch.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// The current epoch key.
    pub fn key(&self) -> &EpochPublicKey {
        &self.key
    }

    /// Advance one epoch if `rotation` is for this chain and epoch and the current key signed
    /// it. On error the state is unchanged.
    pub fn apply_rotation(&mut self, rotation: &EpochRotation) -> Result<(), CheckpointError> {
        if rotation.chain_id != self.chain_id {
            return Err(CheckpointError::WrongChain);
        }
        if rotation.from_epoch != self.epoch {
            return Err(CheckpointError::WrongEpoch {
                expected: self.epoch,
                got: rotation.from_epoch,
            });
        }
        rotation.verify(&self.key)?;
        self.epoch = self
            .epoch
            .checked_add(1)
            .ok_or(CheckpointError::EpochOverflow)?;
        self.key = rotation.new_key.clone();
        Ok(())
    }

    /// Accept `certificate` if it is for this chain and the current epoch and the current
    /// epoch key signed it.
    pub fn verify_checkpoint(
        &self,
        certificate: &CheckpointCertificate,
    ) -> Result<(), CheckpointError> {
        if certificate.checkpoint.chain_id != self.chain_id {
            return Err(CheckpointError::WrongChain);
        }
        if certificate.checkpoint.epoch != self.epoch {
            return Err(CheckpointError::WrongEpoch {
                expected: self.epoch,
                got: certificate.checkpoint.epoch,
            });
        }
        if certificate.checkpoint.version() != self.certificate_version {
            return Err(CheckpointError::WrongCertificateVersion {
                expected: self.certificate_version,
                got: certificate.checkpoint.version(),
            });
        }
        certificate.verify(&self.key)
    }
}

// ---------------------------------------------------------------- votes (version 2)

/// The votes of one checkpoint, by position in the epoch's validator set.
///
/// The vote root `R` is the root of a binary tree of fixed shape over the positions
/// `0 .. 2^depth`, where `depth = ⌈log2 N⌉` and `N` is the validator count, so the shape is
/// fixed by the validator set the certificate names. Leaves and nodes are domain-separated:
///
/// ```text
/// leaf(i, vote)   = SHA3-256(0x00 ‖ u32 i ‖ 0x01 ‖ u32 |vote| ‖ vote)
/// leaf(i, absent) = SHA3-256(0x00 ‖ u32 i ‖ 0x00)          (also every position ≥ N)
/// node(l, r)      = SHA3-256(0x01 ‖ l ‖ r)
/// ```
///
/// A vote is the validator's signature bytes on [`Checkpoint::vote_message`], length-prefixed
/// so that other vote encodings (a chain's own commit signatures) fit the same tree. This
/// module verifies ML-DSA-65 votes.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct VoteSet {
    /// The validator count `N`.
    pub size: u32,
    /// The present votes, by validator index (each index < `size`).
    pub votes: std::collections::BTreeMap<u32, Vec<u8>>,
}

/// One position of a vote tree with its authentication path, leaf to root.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VoteOpening {
    /// The validator index.
    pub index: u32,
    /// The validator's vote, or `None` for the absent marker.
    pub vote: Option<Vec<u8>>,
    /// Sibling digests, from the leaf's sibling up to the root's children.
    pub path: Vec<[u8; 32]>,
}

/// `⌈log2 n⌉` for `n ≥ 1`: the depth of a vote tree over `n` positions.
pub fn vote_tree_depth(n: u32) -> u32 {
    if n <= 1 {
        0
    } else {
        32 - (n - 1).leading_zeros()
    }
}

/// A vote-tree leaf (see [`VoteSet`]).
pub fn vote_leaf(index: u32, vote: Option<&[u8]>) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update([VOTE_LEAF_DOMAIN]);
    h.update(index.to_be_bytes());
    match vote {
        Some(v) => {
            h.update([1u8]);
            h.update((v.len() as u32).to_be_bytes());
            h.update(v);
        }
        None => h.update([0u8]),
    }
    h.finalize().into()
}

fn vote_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update([VOTE_NODE_DOMAIN]);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

impl VoteSet {
    /// The vote set of a finality proof over a validator set of `size` positions.
    pub fn from_proof(size: u32, proof: &FinalityProof) -> Result<Self, CheckpointError> {
        let mut votes = std::collections::BTreeMap::new();
        for (index, signature) in &proof.votes {
            if *index >= size || votes.insert(*index, signature.to_vec()).is_some() {
                return Err(CheckpointError::BadVoteIndex(*index));
            }
        }
        Ok(Self { size, votes })
    }

    /// All tree levels, leaves first.
    fn levels(&self) -> Result<Vec<Vec<[u8; 32]>>, CheckpointError> {
        if self.size == 0 {
            return Err(CheckpointError::Malformed("empty validator set"));
        }
        let width = 1usize << vote_tree_depth(self.size);
        let mut level: Vec<[u8; 32]> = (0..width as u32)
            .map(|i| vote_leaf(i, self.votes.get(&i).map(Vec::as_slice)))
            .collect();
        let mut levels = Vec::new();
        while level.len() > 1 {
            let next = level.chunks(2).map(|p| vote_node(&p[0], &p[1])).collect();
            levels.push(std::mem::replace(&mut level, next));
        }
        levels.push(level);
        Ok(levels)
    }

    /// The vote root `R`.
    pub fn root(&self) -> Result<[u8; 32], CheckpointError> {
        Ok(self.levels()?.last().expect("at least one level")[0])
    }

    /// The opening of position `index`.
    pub fn open(&self, index: u32) -> Result<VoteOpening, CheckpointError> {
        if index >= self.size {
            return Err(CheckpointError::BadVoteIndex(index));
        }
        let levels = self.levels()?;
        let mut position = index as usize;
        let path = levels[..levels.len() - 1]
            .iter()
            .map(|level| {
                let sibling = level[position ^ 1];
                position /= 2;
                sibling
            })
            .collect();
        Ok(VoteOpening {
            index,
            vote: self.votes.get(&index).cloned(),
            path,
        })
    }
}

/// An ML-DSA-65 vote: `vote` must be a 3,309-byte signature by `validator` on `message`.
fn verify_mldsa_vote(validator: &Validator, message: &[u8], vote: &[u8]) -> bool {
    <&[u8; SIGNATURE_BYTES]>::try_from(vote).is_ok_and(|sig| validator.key.verify(message, sig))
}

impl VoteOpening {
    /// Check this opening against a version-2 certificate and the validator set it names
    /// (deaggregation). A present vote must also verify under the validator's key on the
    /// certificate's vote message. Returns the vote, or `None` for an absent validator. The
    /// certificate's own signature is not checked here; verify it first.
    pub fn verify(
        &self,
        certificate: &CheckpointCertificate,
        set: &ValidatorSet,
    ) -> Result<Option<Vec<u8>>, CheckpointError> {
        let c = &certificate.checkpoint;
        let root = c.vote_root.ok_or(CheckpointError::NoVoteRoot)?;
        if set.hash() != c.validator_set_hash {
            return Err(CheckpointError::ValidatorSetMismatch);
        }
        let n = u32::try_from(set.validators.len())
            .map_err(|_| CheckpointError::Malformed("validator set too large"))?;
        if n == 0 {
            return Err(CheckpointError::BadOpening("empty validator set"));
        }
        if self.index >= n {
            return Err(CheckpointError::BadOpening(
                "index outside the validator set",
            ));
        }
        if self.path.len() != vote_tree_depth(n) as usize {
            return Err(CheckpointError::BadOpening(
                "path length does not fit the set size",
            ));
        }
        let mut digest = vote_leaf(self.index, self.vote.as_deref());
        let mut position = self.index;
        for sibling in &self.path {
            digest = if position & 1 == 0 {
                vote_node(&digest, sibling)
            } else {
                vote_node(sibling, &digest)
            };
            position >>= 1;
        }
        if digest != root {
            return Err(CheckpointError::BadOpening(
                "does not lead to the vote root",
            ));
        }
        if let Some(vote) = &self.vote {
            let validator = &set.validators[self.index as usize];
            if !verify_mldsa_vote(validator, &c.vote_message()?, vote) {
                return Err(CheckpointError::BadVote(self.index));
            }
        }
        Ok(self.vote.clone())
    }
}

/// A committee member's version-2 check: validators holding more than 2/3 of `set`'s power
/// signed `checkpoint`'s vote message, and `set` hashes to the checkpoint's validator-set
/// hash. Returns the vote root of exactly those votes and the verified power. The caller
/// puts the root into the checkpoint before building the signing message.
///
/// Which valid votes form the set is up to `proof`. With a chain's recorded commit, consensus
/// fixes it; with a proof assembled by an operator, the operator chooses among valid votes.
/// Safety holds either way (two sets above 2/3 intersect in more than 1/3), but an operator
/// can leave an honest voter out.
pub fn verify_finality_v2(
    checkpoint: &Checkpoint,
    set: &ValidatorSet,
    proof: &FinalityProof,
) -> Result<([u8; 32], u128), CheckpointError> {
    let message = checkpoint.vote_message()?;
    let power = verify_finality(&message, set, &checkpoint.validator_set_hash, proof)?;
    let size = u32::try_from(set.validators.len())
        .map_err(|_| CheckpointError::Malformed("validator set too large"))?;
    Ok((VoteSet::from_proof(size, proof)?.root()?, power))
}

/// Evidence that validator `index` signed votes for two different blocks at one height:
/// its openings under two conflicting certificates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Equivocation {
    /// The validator index.
    pub index: u32,
    /// Its opening under the first certificate (a present vote).
    pub first: VoteOpening,
    /// Its opening under the second certificate (a present vote).
    pub second: VoteOpening,
}

fn check_conflicting(
    a: &CheckpointCertificate,
    b: &CheckpointCertificate,
    key: &EpochPublicKey,
) -> Result<(), CheckpointError> {
    let (ca, cb) = (&a.checkpoint, &b.checkpoint);
    if ca.vote_root.is_none() || cb.vote_root.is_none() {
        return Err(CheckpointError::NoVoteRoot);
    }
    if ca.chain_id != cb.chain_id {
        return Err(CheckpointError::NotConflicting("different chains"));
    }
    if ca.epoch != cb.epoch || ca.validator_set_hash != cb.validator_set_hash {
        return Err(CheckpointError::NotConflicting(
            "different epochs or validator sets",
        ));
    }
    if ca.height != cb.height {
        return Err(CheckpointError::NotConflicting("different heights"));
    }
    if ca.block_hash == cb.block_hash {
        return Err(CheckpointError::NotConflicting("same block"));
    }
    a.verify(key)?;
    b.verify(key)
}

impl Equivocation {
    /// Check the evidence against the two certificates, their epoch key and the validator
    /// set: the certificates are validly signed and conflict (same chain, epoch, validator
    /// set and height, different blocks), and both openings are present, valid votes of the
    /// same validator.
    pub fn verify(
        &self,
        a: &CheckpointCertificate,
        b: &CheckpointCertificate,
        key: &EpochPublicKey,
        set: &ValidatorSet,
    ) -> Result<(), CheckpointError> {
        check_conflicting(a, b, key)?;
        self.verify_openings(a, b, set)
    }

    fn verify_openings(
        &self,
        a: &CheckpointCertificate,
        b: &CheckpointCertificate,
        set: &ValidatorSet,
    ) -> Result<(), CheckpointError> {
        if self.first.index != self.index || self.second.index != self.index {
            return Err(CheckpointError::BadOpening(
                "openings are for another validator",
            ));
        }
        if self.first.verify(a, set)?.is_none() || self.second.verify(b, set)?.is_none() {
            return Err(CheckpointError::BadOpening("an opening shows no vote"));
        }
        Ok(())
    }
}

/// Accountable safety: given two conflicting version-2 certificates under one epoch key and
/// the vote sets they commit to, name every validator in both vote sets, with evidence. Each
/// such validator signed votes for two blocks at one height. If both certificates passed an
/// honest member's check, these validators hold more than a third of the voting power.
pub fn find_equivocations(
    a: &CheckpointCertificate,
    votes_a: &VoteSet,
    b: &CheckpointCertificate,
    votes_b: &VoteSet,
    key: &EpochPublicKey,
    set: &ValidatorSet,
) -> Result<Vec<Equivocation>, CheckpointError> {
    check_conflicting(a, b, key)?;
    if set.hash() != a.checkpoint.validator_set_hash {
        return Err(CheckpointError::ValidatorSetMismatch);
    }
    for (cert, votes) in [(a, votes_a), (b, votes_b)] {
        if Some(votes.root()?) != cert.checkpoint.vote_root {
            return Err(CheckpointError::VoteRootMismatch);
        }
    }
    let mut out = Vec::new();
    for index in votes_a
        .votes
        .keys()
        .filter(|i| votes_b.votes.contains_key(i))
    {
        let evidence = Equivocation {
            index: *index,
            first: votes_a.open(*index)?,
            second: votes_b.open(*index)?,
        };
        // a vote that does not verify is no evidence against its validator
        if evidence.verify_openings(a, b, set).is_ok() {
            out.push(evidence);
        }
    }
    Ok(out)
}

/// Domain of validator-set hashes.
pub const VALIDATOR_SET_DOMAIN: &[u8] = b"lattice-aggregation/validator-set/v1";

/// One validator: its ML-DSA-65 public key and its voting power.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Validator {
    /// The validator's own ML-DSA-65 public key (it signs its votes with it).
    pub key: EpochPublicKey,
    /// Voting power.
    pub power: u64,
}

/// The validator set of one epoch, in canonical order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ValidatorSet {
    /// The validators, in the order the chain fixes.
    pub validators: Vec<Validator>,
}

impl ValidatorSet {
    /// `SHA3-256(VALIDATOR_SET_DOMAIN ‖ u32 n ‖ (pk ‖ u64 power)…)`, the hash certificates
    /// and rotations carry as `validator_set_hash`.
    pub fn hash(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(VALIDATOR_SET_DOMAIN);
        h.update((self.validators.len() as u32).to_be_bytes());
        for v in &self.validators {
            h.update(v.key.0);
            h.update(v.power.to_be_bytes());
        }
        h.finalize().into()
    }

    /// Total voting power.
    pub fn total_power(&self) -> u128 {
        self.validators.iter().map(|v| u128::from(v.power)).sum()
    }
}

/// Votes of validators on one message: `(validator index, ML-DSA-65 signature)`, with
/// strictly increasing indices.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FinalityProof {
    /// The votes.
    pub votes: Vec<(u32, [u8; SIGNATURE_BYTES])>,
}

/// Check that validators holding **more than 2/3** of `set`'s voting power signed exactly
/// `message` (standard ML-DSA-65, empty context), and that `set` hashes to
/// `expected_set_hash`. Returns the verified power.
///
/// This is the check a signing-committee member runs on its own before contributing to a
/// certificate: the votes must be on the very bytes the committee will sign (a checkpoint's
/// or a rotation's signing message), cast by the epoch's validator set.
pub fn verify_finality(
    message: &[u8],
    set: &ValidatorSet,
    expected_set_hash: &[u8; 32],
    proof: &FinalityProof,
) -> Result<u128, CheckpointError> {
    if &set.hash() != expected_set_hash {
        return Err(CheckpointError::ValidatorSetMismatch);
    }
    let mut signed: u128 = 0;
    let mut previous: Option<u32> = None;
    for (index, signature) in &proof.votes {
        if previous.is_some_and(|p| *index <= p) {
            return Err(CheckpointError::BadVoteIndex(*index));
        }
        previous = Some(*index);
        let validator = set
            .validators
            .get(*index as usize)
            .ok_or(CheckpointError::BadVoteIndex(*index))?;
        if !validator.key.verify(message, signature) {
            return Err(CheckpointError::BadVote(*index));
        }
        signed += u128::from(validator.power);
    }
    let total = set.total_power();
    if signed * 3 <= total * 2 {
        return Err(CheckpointError::InsufficientPower { signed, total });
    }
    Ok(signed)
}

/// Strict reader for the canonical encodings.
struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], CheckpointError> {
        let end = self
            .pos
            .checked_add(n)
            .filter(|&end| end <= self.bytes.len())
            .ok_or(CheckpointError::Malformed("truncated"))?;
        let out = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(out)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], CheckpointError> {
        Ok(self.take(N)?.try_into().expect("take returns N bytes"))
    }

    fn u64(&mut self) -> Result<u64, CheckpointError> {
        Ok(u64::from_be_bytes(self.array::<8>()?))
    }

    fn magic(&mut self, magic: &[u8; 4]) -> Result<(), CheckpointError> {
        self.magic_any(magic, &[FORMAT_VERSION]).map(|_| ())
    }

    fn magic_any(&mut self, magic: &[u8; 4], versions: &[u8]) -> Result<u8, CheckpointError> {
        if self.take(4)? != magic {
            return Err(CheckpointError::Malformed("bad magic"));
        }
        let version = self.array::<1>()?[0];
        if !versions.contains(&version) {
            return Err(CheckpointError::Malformed("unknown version"));
        }
        Ok(version)
    }

    fn chain_id(&mut self) -> Result<Vec<u8>, CheckpointError> {
        let len = self.array::<1>()?[0] as usize;
        let chain_id = self.take(len)?.to_vec();
        check_chain_id(&chain_id)?;
        Ok(chain_id)
    }

    fn finish(self) -> Result<(), CheckpointError> {
        if self.pos != self.bytes.len() {
            return Err(CheckpointError::Malformed("trailing bytes"));
        }
        Ok(())
    }
}

/// Centralized development signer. **Not threshold signing:** one process holds the whole
/// key. It exists to produce test vectors and to exercise integrations before a signing
/// committee is wired in.
pub mod dev {
    use ml_dsa::{ExpandedSigningKey, MlDsa65};

    use super::{EpochPublicKey, PUBLIC_KEY_BYTES, SIGNATURE_BYTES};

    /// Development signing key (the whole key, in one process).
    pub type DevSigningKey = ExpandedSigningKey<MlDsa65>;

    /// Deterministic development key pair from a 32-byte seed (FIPS 204 `KeyGen_internal`).
    pub fn keypair(seed: &[u8; 32]) -> (DevSigningKey, EpochPublicKey) {
        let sk = DevSigningKey::from_seed(&(*seed).into());
        let encoded = sk.verifying_key().encode();
        let mut pk = [0u8; PUBLIC_KEY_BYTES];
        pk.copy_from_slice(encoded.as_slice());
        (sk, EpochPublicKey(pk))
    }

    /// Deterministic FIPS 204 signature with an empty context string.
    pub fn sign(key: &DevSigningKey, message: &[u8]) -> [u8; SIGNATURE_BYTES] {
        let sig = key
            .sign_deterministic(message, &[])
            .expect("empty context is valid");
        let encoded = sig.encode();
        let mut out = [0u8; SIGNATURE_BYTES];
        out.copy_from_slice(encoded.as_slice());
        out
    }
}
