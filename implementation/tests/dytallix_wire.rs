//! Dytallix tower wire conformance, pinned by a verbatim copy of the public
//! vectors file (`tests/fixtures/dytallix/tower_vectors.json`).
//!
//! The vectors carry encodings and keys but no message bytes, so message
//! equality is pinned twice: against a layout built here from the encoded fields,
//! and by the vector signatures verifying (pure FIPS 204, empty context) over our
//! message, with the tampered vector failing.
#![cfg(feature = "dytallix")]

use lattice_aggregation::checkpoint::dev;
use lattice_aggregation::dytallix::verify;
use lattice_aggregation::dytallix::wire::{
    key_id, CheckpointCertificate, CommitteeRotation, WireError, CERTIFICATE_BYTES,
    CERTIFICATE_DOMAIN, PUBLIC_KEY_BYTES, ROTATION_BYTES, ROTATION_DOMAIN, SIGNATURE_BYTES,
};
use serde_json::Value;
use sha3::{Digest, Sha3_256};

const VECTORS: &str = include_str!("fixtures/dytallix/tower_vectors.json");
const MU_FIXTURE: &str = include_str!("fixtures/dytallix/ref_mu_signature.json");

struct Vector {
    name: String,
    chain_id: String,
    encoded: Vec<u8>,
    public_key: Vec<u8>,
    expect_valid: bool,
}

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2), "odd hex length");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn vectors() -> Vec<Vector> {
    let list: Vec<Value> = serde_json::from_str(VECTORS).expect("vectors json");
    list.iter()
        .map(|v| Vector {
            name: v["name"].as_str().unwrap().to_owned(),
            chain_id: v["chain_id"].as_str().unwrap().to_owned(),
            encoded: unhex(v["encoded_hex"].as_str().unwrap()),
            public_key: unhex(v["public_key_hex"].as_str().unwrap()),
            expect_valid: v["expect_valid"].as_bool().unwrap(),
        })
        .collect()
}

fn is_rotation(v: &Vector) -> bool {
    v.name.starts_with("rotation")
}

fn certificates() -> Vec<Vector> {
    vectors().into_iter().filter(|v| !is_rotation(v)).collect()
}

fn rotations() -> Vec<Vector> {
    vectors().into_iter().filter(is_rotation).collect()
}

fn prefix(domain: &[u8], chain_id: &str) -> Vec<u8> {
    let mut out = domain.to_vec();
    out.extend_from_slice(&(chain_id.len() as u16).to_be_bytes());
    out.extend_from_slice(chain_id.as_bytes());
    out
}

#[test]
fn sizes_and_domains_match_the_public_wire() {
    assert_eq!(PUBLIC_KEY_BYTES, 1952);
    assert_eq!(SIGNATURE_BYTES, 3309);
    assert_eq!(CERTIFICATE_BYTES, 3422);
    assert_eq!(ROTATION_BYTES, 5302);
    assert_eq!(CERTIFICATE_DOMAIN, b"dytallix/checkpoint-certificate/v1");
    assert_eq!(ROTATION_DOMAIN, b"dytallix/committee-rotation/v1");
}

#[test]
fn vectors_file_has_the_three_public_entries() {
    let names: Vec<String> = vectors().into_iter().map(|v| v.name).collect();
    assert_eq!(
        names,
        [
            "certificate_valid",
            "rotation_valid",
            "certificate_tampered_digest"
        ]
    );
}

#[test]
fn certificate_encoding_round_trips_byte_for_byte() {
    for v in certificates() {
        assert_eq!(v.encoded.len(), CERTIFICATE_BYTES, "{}", v.name);
        let c = CheckpointCertificate::decode(&v.encoded).expect(&v.name);
        assert_eq!(c.version, 1, "{}", v.name);
        assert_eq!(c.epoch.to_be_bytes(), v.encoded[1..9], "{}", v.name);
        assert_eq!(c.height.to_be_bytes(), v.encoded[9..17], "{}", v.name);
        assert_eq!(c.block_hash, v.encoded[17..49], "{}", v.name);
        assert_eq!(c.digest, v.encoded[49..81], "{}", v.name);
        assert_eq!(c.key_id, v.encoded[81..113], "{}", v.name);
        assert_eq!(c.signature, v.encoded[113..], "{}", v.name);
        assert_eq!(c.encode(), v.encoded, "{}", v.name);
    }
}

#[test]
fn rotation_encoding_round_trips_byte_for_byte() {
    for v in rotations() {
        assert_eq!(v.encoded.len(), ROTATION_BYTES, "{}", v.name);
        let r = CommitteeRotation::decode(&v.encoded).expect(&v.name);
        assert_eq!(r.version, 1, "{}", v.name);
        assert_eq!(
            r.effective_epoch.to_be_bytes(),
            v.encoded[1..9],
            "{}",
            v.name
        );
        assert_eq!(r.new_key, v.encoded[9..1961], "{}", v.name);
        assert_eq!(r.signer_key_id, v.encoded[1961..1993], "{}", v.name);
        assert_eq!(r.signature, v.encoded[1993..], "{}", v.name);
        assert_eq!(r.encode(), v.encoded, "{}", v.name);
    }
}

#[test]
fn certificate_message_is_domain_chain_id_and_fields() {
    for v in certificates() {
        let c = CheckpointCertificate::decode(&v.encoded).expect(&v.name);
        let mut expected = prefix(b"dytallix/checkpoint-certificate/v1", &v.chain_id);
        expected.extend_from_slice(&v.encoded[1..81]);
        assert_eq!(c.message(&v.chain_id), Ok(expected), "{}", v.name);
    }
}

#[test]
fn rotation_message_is_domain_chain_id_epoch_and_new_key() {
    for v in rotations() {
        let r = CommitteeRotation::decode(&v.encoded).expect(&v.name);
        let mut expected = prefix(b"dytallix/committee-rotation/v1", &v.chain_id);
        expected.extend_from_slice(&v.encoded[1..1961]);
        assert_eq!(r.message(&v.chain_id), Ok(expected), "{}", v.name);
    }
}

#[test]
fn vector_signatures_verify_over_our_message_with_empty_context() {
    for v in vectors() {
        let (message, signature) = if is_rotation(&v) {
            let r = CommitteeRotation::decode(&v.encoded).unwrap();
            (r.message(&v.chain_id).unwrap(), r.signature)
        } else {
            let c = CheckpointCertificate::decode(&v.encoded).unwrap();
            (c.message(&v.chain_id).unwrap(), c.signature)
        };
        assert_eq!(
            verify(&v.public_key, &message, &signature),
            v.expect_valid,
            "{}",
            v.name
        );
    }
}

#[test]
fn key_id_is_sha3_256_of_the_public_key() {
    for v in vectors() {
        let expected: [u8; 32] = Sha3_256::digest(&v.public_key).into();
        assert_eq!(key_id(&v.public_key), expected, "{}", v.name);
        let field = if is_rotation(&v) {
            CommitteeRotation::decode(&v.encoded).unwrap().signer_key_id
        } else {
            CheckpointCertificate::decode(&v.encoded).unwrap().key_id
        };
        assert_eq!(field, expected, "{}", v.name);
    }
}

#[test]
fn decode_rejects_wrong_length_and_version() {
    let cert = certificates().remove(0).encoded;
    let rot = rotations().remove(0).encoded;
    for bytes in [
        &cert[..CERTIFICATE_BYTES - 1],
        &[cert.clone(), vec![0]].concat(),
    ] {
        assert_eq!(CheckpointCertificate::decode(bytes), Err(WireError::Length));
    }
    for bytes in [&rot[..ROTATION_BYTES - 1], &[rot.clone(), vec![0]].concat()] {
        assert_eq!(CommitteeRotation::decode(bytes), Err(WireError::Length));
    }
    assert_eq!(CheckpointCertificate::decode(&rot), Err(WireError::Length));
    assert_eq!(CommitteeRotation::decode(&cert), Err(WireError::Length));
    for version in [0u8, 2, 0xff] {
        let mut c = cert.clone();
        c[0] = version;
        assert_eq!(CheckpointCertificate::decode(&c), Err(WireError::Version));
        let mut r = rot.clone();
        r[0] = version;
        assert_eq!(CommitteeRotation::decode(&r), Err(WireError::Version));
    }
}

#[test]
fn message_rejects_a_chain_id_over_u16() {
    let c = CheckpointCertificate::decode(&certificates().remove(0).encoded).unwrap();
    let r = CommitteeRotation::decode(&rotations().remove(0).encoded).unwrap();
    let long = "a".repeat(65_536);
    assert_eq!(c.message(&long), Err(WireError::ChainId));
    assert_eq!(r.message(&long), Err(WireError::ChainId));
    let max = "a".repeat(65_535);
    assert!(c.message(&max).is_ok());
    assert!(r.message(&max).is_ok());
}

/// The committee signer's mu path (`mldsa65_ref.py`: SHAKE256(tr || 0x00 0x00 || M))
/// over a vector certificate message is pure FIPS 204 with an empty context: the
/// reference signature equals the deterministic `ml-dsa` signature byte for byte
/// and verifies with an empty context. The fixture is regenerated by
/// `script_tests/test_dytallix_vectors.py`.
#[test]
fn reference_mu_path_signature_is_pure_fips204_over_our_message() {
    let f: Value = serde_json::from_str(MU_FIXTURE).expect("mu fixture json");
    assert_eq!(f["rnd_hex"].as_str().unwrap(), "00".repeat(32));
    let v = vectors()
        .into_iter()
        .find(|v| v.name == f["vector"].as_str().unwrap())
        .expect("fixture vector");
    let ours = CheckpointCertificate::decode(&v.encoded)
        .unwrap()
        .message(&v.chain_id)
        .unwrap();
    assert_eq!(unhex(f["message_hex"].as_str().unwrap()), ours);

    let seed: [u8; 32] = unhex(f["seed_hex"].as_str().unwrap()).try_into().unwrap();
    let (sk, pk) = dev::keypair(&seed);
    let ref_pk = unhex(f["public_key_hex"].as_str().unwrap());
    let ref_sig = unhex(f["signature_hex"].as_str().unwrap());
    assert_eq!(pk.0.as_slice(), ref_pk.as_slice());
    assert_eq!(dev::sign(&sk, &ours).as_slice(), ref_sig.as_slice());
    assert!(verify(&ref_pk, &ours, &ref_sig));
    let mut other = ours.clone();
    let last = other.len() - 1;
    other[last] ^= 1;
    assert!(!verify(&ref_pk, &other, &ref_sig));
}
