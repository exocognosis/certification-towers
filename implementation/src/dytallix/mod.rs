//! Dytallix tower checkpoint certificates: wire formats and signature check.
//!
//! The encoders are re-implemented here rather than taken from the Dytallix
//! `protocol-types` crate; `tests/dytallix_wire.rs` pins them byte for byte
//! against a verbatim copy of the public vectors file.

pub mod opening;
pub mod vote_root;
pub mod wire;

use ml_dsa::{EncodedVerifyingKey, KeyInit, MlDsa65, Signature, VerifyingKey};

/// Pure ML-DSA-65 (FIPS 204) verification with an empty context, as the
/// Dytallix runtime verifies tower signatures.
pub fn verify(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let Ok(encoded) = EncodedVerifyingKey::<MlDsa65>::try_from(public_key) else {
        return false;
    };
    let Ok(sig) = Signature::<MlDsa65>::try_from(signature) else {
        return false;
    };
    VerifyingKey::<MlDsa65>::new(&encoded).verify_with_context(message, &[], &sig)
}
