//! Checkpoint certificates: one standard ML-DSA-65 signature per checkpoint, epoch rotation,
//! and the light-client verifier.
#![cfg(feature = "pq-checkpoint")]

use lattice_aggregation::checkpoint::{
    dev, Checkpoint, CheckpointCertificate, CheckpointError, EpochPublicKey, EpochRotation,
    LightClient, CERTIFICATE_MAGIC, CHECKPOINT_DOMAIN, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
};

const CHAIN: &[u8] = b"pq-testnet-1";

fn checkpoint(epoch: u64, height: u64) -> Checkpoint {
    Checkpoint {
        chain_id: CHAIN.to_vec(),
        epoch,
        height,
        block_hash: [0xb1; 32],
        validator_set_hash: [0x5e; 32],
        vote_root: None,
    }
}

fn certify(seed: u8, cp: Checkpoint) -> (CheckpointCertificate, EpochPublicKey) {
    let (sk, pk) = dev::keypair(&[seed; 32]);
    let key_id = pk.key_id();
    let signature = dev::sign(&sk, &cp.signing_message(&key_id).unwrap());
    (
        CheckpointCertificate {
            checkpoint: cp,
            epoch_key_id: key_id,
            signature,
        },
        pk,
    )
}

fn rotate(chain: &[u8], from_epoch: u64, old_seed: u8, new_seed: u8) -> EpochRotation {
    let (old_sk, old_pk) = dev::keypair(&[old_seed; 32]);
    let (_, new_pk) = dev::keypair(&[new_seed; 32]);
    let vset = [new_seed; 32];
    let msg = EpochRotation::signing_message(chain, from_epoch, &old_pk.key_id(), &vset, &new_pk)
        .unwrap();
    EpochRotation {
        chain_id: chain.to_vec(),
        from_epoch,
        new_validator_set_hash: vset,
        new_key: new_pk,
        signature: dev::sign(&old_sk, &msg),
    }
}

#[test]
fn certificate_is_one_standard_signature_and_verifies() {
    let (cert, pk) = certify(1, checkpoint(7, 1_000));
    assert_eq!(cert.signature.len(), SIGNATURE_BYTES);
    assert_eq!(pk.0.len(), PUBLIC_KEY_BYTES);
    cert.verify(&pk).unwrap();
    // The encoded certificate is the signature plus a fixed-size header.
    let bytes = cert.to_bytes().unwrap();
    assert_eq!(
        bytes.len(),
        4 + 1 + 1 + CHAIN.len() + 8 + 8 + 32 + 32 + 32 + SIGNATURE_BYTES
    );
    assert_eq!(&bytes[..4], CERTIFICATE_MAGIC);
}

#[test]
fn certificate_roundtrips_byte_exactly() {
    let (cert, pk) = certify(2, checkpoint(3, 99));
    let bytes = cert.to_bytes().unwrap();
    let back = CheckpointCertificate::from_bytes(&bytes).unwrap();
    assert_eq!(back, cert);
    assert_eq!(back.to_bytes().unwrap(), bytes);
    back.verify(&pk).unwrap();
}

#[test]
fn every_signed_field_is_bound() {
    let (cert, pk) = certify(3, checkpoint(4, 500));
    let mut variants = Vec::new();
    let mut c = cert.clone();
    c.checkpoint.chain_id = b"pq-testnet-2".to_vec();
    variants.push(("chain_id", c));
    let mut c = cert.clone();
    c.checkpoint.epoch += 1;
    variants.push(("epoch", c));
    let mut c = cert.clone();
    c.checkpoint.height += 1;
    variants.push(("height", c));
    let mut c = cert.clone();
    c.checkpoint.block_hash[31] ^= 1;
    variants.push(("block_hash", c));
    let mut c = cert.clone();
    c.checkpoint.validator_set_hash[0] ^= 1;
    variants.push(("validator_set_hash", c));
    let mut c = cert.clone();
    c.signature[100] ^= 1;
    variants.push(("signature", c));
    for (field, c) in variants {
        assert_eq!(
            c.verify(&pk),
            Err(CheckpointError::BadSignature),
            "tampered {field} must not verify"
        );
    }
}

#[test]
fn certificate_under_another_key_is_rejected() {
    let (cert, _) = certify(4, checkpoint(1, 10));
    let (_, other) = dev::keypair(&[5; 32]);
    assert_eq!(cert.verify(&other), Err(CheckpointError::KeyMismatch));
    // Even with the key id rewritten, the signature does not verify under the other key.
    let mut forged = cert.clone();
    forged.epoch_key_id = other.key_id();
    assert_eq!(forged.verify(&other), Err(CheckpointError::BadSignature));
}

#[test]
fn signing_message_is_domain_separated_and_canonical() {
    let (_, pk) = dev::keypair(&[6; 32]);
    let m = checkpoint(1, 2).signing_message(&pk.key_id()).unwrap();
    assert!(m.starts_with(CHECKPOINT_DOMAIN));
    assert_eq!(
        m.len(),
        CHECKPOINT_DOMAIN.len() + 1 + CHAIN.len() + 8 + 8 + 32 + 32 + 32
    );
    // The length prefix stops chain-id/epoch ambiguity: moving a byte between them changes
    // the message.
    let mut a = checkpoint(1, 2);
    a.chain_id = b"ab".to_vec();
    let mut b = checkpoint(1, 2);
    b.chain_id = b"a".to_vec();
    assert_ne!(
        a.signing_message(&pk.key_id()).unwrap(),
        b.signing_message(&pk.key_id()).unwrap()
    );
}

#[test]
fn bad_chain_ids_are_rejected() {
    let (_, pk) = dev::keypair(&[7; 32]);
    let mut c = checkpoint(0, 0);
    c.chain_id = Vec::new();
    assert_eq!(
        c.signing_message(&pk.key_id()),
        Err(CheckpointError::BadChainId(0))
    );
    c.chain_id = vec![b'x'; 256];
    assert_eq!(
        c.signing_message(&pk.key_id()),
        Err(CheckpointError::BadChainId(256))
    );
    c.chain_id = vec![b'x'; 255];
    assert!(c.signing_message(&pk.key_id()).is_ok());
}

#[test]
fn decoders_are_strict() {
    let (cert, _) = certify(8, checkpoint(2, 3));
    let bytes = cert.to_bytes().unwrap();
    // truncated anywhere
    for cut in [0, 3, 5, 6, 10, bytes.len() - 1] {
        assert!(
            CheckpointCertificate::from_bytes(&bytes[..cut]).is_err(),
            "cut {cut}"
        );
    }
    // trailing byte
    let mut long = bytes.clone();
    long.push(0);
    assert_eq!(
        CheckpointCertificate::from_bytes(&long),
        Err(CheckpointError::Malformed("trailing bytes"))
    );
    // bad magic, unknown version
    let mut m = bytes.clone();
    m[0] = b'X';
    assert_eq!(
        CheckpointCertificate::from_bytes(&m),
        Err(CheckpointError::Malformed("bad magic"))
    );
    let mut v = bytes.clone();
    v[4] = 3;
    assert_eq!(
        CheckpointCertificate::from_bytes(&v),
        Err(CheckpointError::Malformed("unknown version"))
    );
    // a version-1 certificate relabelled as version 2 lacks the vote root's 32 bytes
    v[4] = 2;
    assert!(CheckpointCertificate::from_bytes(&v).is_err());
    // a rotation is not a certificate
    let r = rotate(CHAIN, 0, 1, 2).to_bytes().unwrap();
    assert!(CheckpointCertificate::from_bytes(&r).is_err());
    assert!(EpochRotation::from_bytes(&bytes).is_err());
}

#[test]
fn light_client_follows_a_rotation_chain() {
    let (_, genesis) = dev::keypair(&[10; 32]);
    let mut lc = LightClient::new(CHAIN.to_vec(), 0, genesis).unwrap();
    for e in 0..5u8 {
        let rot = rotate(CHAIN, e as u64, 10 + e, 11 + e);
        let decoded = EpochRotation::from_bytes(&rot.to_bytes().unwrap()).unwrap();
        lc.apply_rotation(&decoded).unwrap();
    }
    assert_eq!(lc.epoch(), 5);
    let (cert, pk) = certify(15, checkpoint(5, 12_345));
    assert_eq!(lc.key(), &pk);
    lc.verify_checkpoint(&cert).unwrap();
}

#[test]
fn light_client_rejects_wrong_chain_epoch_and_stale_keys() {
    let (_, genesis) = dev::keypair(&[20; 32]);
    let mut lc = LightClient::new(CHAIN.to_vec(), 0, genesis).unwrap();

    // a certificate from the right key but the wrong epoch
    let (cert, _) = certify(20, checkpoint(1, 1));
    assert_eq!(
        lc.verify_checkpoint(&cert),
        Err(CheckpointError::WrongEpoch {
            expected: 0,
            got: 1
        })
    );
    // the right epoch but another chain
    let mut other = checkpoint(0, 1);
    other.chain_id = b"other-chain".to_vec();
    let (cert, _) = certify(20, other);
    assert_eq!(
        lc.verify_checkpoint(&cert),
        Err(CheckpointError::WrongChain)
    );

    // rotations: skipping an epoch, wrong chain, wrong signer: all rejected, state unchanged
    let before = lc.clone();
    assert!(matches!(
        lc.apply_rotation(&rotate(CHAIN, 1, 20, 21)),
        Err(CheckpointError::WrongEpoch { .. })
    ));
    assert_eq!(
        lc.apply_rotation(&rotate(b"other-chain", 0, 20, 21)),
        Err(CheckpointError::WrongChain)
    );
    assert_eq!(
        lc.apply_rotation(&rotate(CHAIN, 0, 99, 21)),
        Err(CheckpointError::BadSignature)
    );
    assert_eq!(lc, before);

    // after a valid rotation, the old key's certificates are no longer accepted
    lc.apply_rotation(&rotate(CHAIN, 0, 20, 21)).unwrap();
    let (old_cert, _) = certify(20, checkpoint(1, 2));
    assert_eq!(
        lc.verify_checkpoint(&old_cert),
        Err(CheckpointError::KeyMismatch)
    );
    let (new_cert, _) = certify(21, checkpoint(1, 2));
    lc.verify_checkpoint(&new_cert).unwrap();
}

#[test]
fn tampered_rotation_is_rejected() {
    let (_, genesis) = dev::keypair(&[30; 32]);
    let rot = rotate(CHAIN, 0, 30, 31);
    let mut bad_key = rot.clone();
    bad_key.new_key.0[0] ^= 1;
    assert_eq!(bad_key.verify(&genesis), Err(CheckpointError::BadSignature));
    let mut bad_vset = rot.clone();
    bad_vset.new_validator_set_hash[0] ^= 1;
    assert_eq!(
        bad_vset.verify(&genesis),
        Err(CheckpointError::BadSignature)
    );
    rot.verify(&genesis).unwrap();
}

#[test]
fn epoch_overflow_is_an_error() {
    let (_, pk) = dev::keypair(&[40; 32]);
    assert_eq!(
        EpochRotation::signing_message(CHAIN, u64::MAX, &pk.key_id(), &[0; 32], &pk),
        Err(CheckpointError::EpochOverflow)
    );
}

/// The repository's own from-scratch FIPS 204 signer (the code path the threshold backends
/// use) produces certificates that the RustCrypto verifier accepts.
#[cfg(feature = "raw-real-mldsa")]
#[test]
fn in_repo_fips204_signer_produces_accepted_certificates() {
    use lattice_aggregation::backend::{keygen_from_seed, sign_internal_empty_ctx};
    let secret = keygen_from_seed(&[0x42; 32]).unwrap();
    let pk = EpochPublicKey(secret.public_key.0);
    let (_, ml_pk) = dev::keypair(&[0x42; 32]);
    assert_eq!(pk, ml_pk, "in-repo keygen matches RustCrypto keygen");
    let cp = checkpoint(9, 77);
    let msg = cp.signing_message(&pk.key_id()).unwrap();
    let (sig, _, _) = sign_internal_empty_ctx(&secret, &msg, &[0x24; 32]).unwrap();
    let cert = CheckpointCertificate {
        checkpoint: cp,
        epoch_key_id: pk.key_id(),
        signature: sig.0,
    };
    cert.verify(&pk).unwrap();
}

/// An epoch committee certifies many checkpoints, then rotates; the client accepts every
/// certificate of the current epoch and none from a past one.
#[test]
fn light_client_accepts_many_certificates_per_epoch() {
    let (_, genesis) = dev::keypair(&[50; 32]);
    let mut lc = LightClient::new(CHAIN.to_vec(), 0, genesis).unwrap();
    let mut height = 0;
    for e in 0..3u8 {
        for _ in 0..4 {
            height += 100;
            let (cert, _) = certify(50 + e, checkpoint(e as u64, height));
            lc.verify_checkpoint(&cert).unwrap();
        }
        lc.apply_rotation(&rotate(CHAIN, e as u64, 50 + e, 51 + e))
            .unwrap();
        let (stale, _) = certify(50 + e, checkpoint(e as u64, height + 1));
        assert!(
            lc.verify_checkpoint(&stale).is_err(),
            "epoch {e} certificate after rotation"
        );
    }
    assert_eq!(lc.epoch(), 3);
}

mod finality {
    use super::*;
    use lattice_aggregation::checkpoint::{
        verify_finality, FinalityProof, Validator, ValidatorSet,
    };

    fn set(powers: &[u64]) -> ValidatorSet {
        ValidatorSet {
            validators: powers
                .iter()
                .enumerate()
                .map(|(i, &power)| Validator {
                    key: dev::keypair(&[0x80 + i as u8; 32]).1,
                    power,
                })
                .collect(),
        }
    }

    fn vote(i: usize, message: &[u8]) -> (u32, [u8; SIGNATURE_BYTES]) {
        let (sk, _) = dev::keypair(&[0x80 + i as u8; 32]);
        (i as u32, dev::sign(&sk, message))
    }

    #[test]
    fn more_than_two_thirds_of_power_is_required() {
        let s = set(&[10, 10, 10, 10]);
        let m = b"the exact bytes the committee signs";
        let three = FinalityProof {
            votes: (0..3).map(|i| vote(i, m)).collect(),
        };
        assert_eq!(verify_finality(m, &s, &s.hash(), &three), Ok(30));
        let two = FinalityProof {
            votes: (0..2).map(|i| vote(i, m)).collect(),
        };
        assert_eq!(
            verify_finality(m, &s, &s.hash(), &two),
            Err(CheckpointError::InsufficientPower {
                signed: 20,
                total: 40
            })
        );
        // exactly 2/3 is not enough
        let s3 = set(&[1, 1, 1]);
        let p = FinalityProof {
            votes: (0..2).map(|i| vote(i, m)).collect(),
        };
        assert!(matches!(
            verify_finality(m, &s3, &s3.hash(), &p),
            Err(CheckpointError::InsufficientPower { .. })
        ));
    }

    #[test]
    fn votes_must_be_on_the_exact_message_by_distinct_members() {
        let s = set(&[1, 1, 1, 1]);
        let m = b"checkpoint message";
        let mut wrong = FinalityProof {
            votes: (0..3).map(|i| vote(i, m)).collect(),
        };
        wrong.votes[1] = vote(1, b"another message");
        assert_eq!(
            verify_finality(m, &s, &s.hash(), &wrong),
            Err(CheckpointError::BadVote(1))
        );
        let repeated = FinalityProof {
            votes: vec![vote(0, m), vote(0, m), vote(1, m)],
        };
        assert_eq!(
            verify_finality(m, &s, &s.hash(), &repeated),
            Err(CheckpointError::BadVoteIndex(0))
        );
        let outside = FinalityProof {
            votes: vec![vote(0, m), vote(1, m), (9, vote(2, m).1)],
        };
        assert_eq!(
            verify_finality(m, &s, &s.hash(), &outside),
            Err(CheckpointError::BadVoteIndex(9))
        );
    }

    #[test]
    fn the_validator_set_must_be_the_expected_one() {
        let s = set(&[1, 1, 1]);
        let mut heavier = s.clone();
        heavier.validators[0].power = 2;
        assert_ne!(s.hash(), heavier.hash(), "power is part of the hash");
        let m = b"m";
        let p = FinalityProof {
            votes: (0..3).map(|i| vote(i, m)).collect(),
        };
        assert_eq!(
            verify_finality(m, &heavier, &s.hash(), &p),
            Err(CheckpointError::ValidatorSetMismatch)
        );
    }
}
