//! Version-2 checkpoint certificates: the vote root, deaggregation openings, the member's
//! version-2 finality check, version pinning in the light client, and accountable safety.
#![cfg(feature = "pq-checkpoint")]

use lattice_aggregation::checkpoint::{
    dev, find_equivocations, verify_finality_v2, vote_leaf, vote_tree_depth, Checkpoint,
    CheckpointCertificate, CheckpointError, EpochPublicKey, FinalityProof, LightClient, Validator,
    ValidatorSet, VoteOpening, VoteSet, CHECKPOINT_DOMAIN_V2, FORMAT_VERSION, FORMAT_VERSION_V2,
    SIGNATURE_BYTES, VOTE_DOMAIN,
};

const CHAIN: &[u8] = b"pq-testnet-1";
const EPOCH_SEED: u8 = 0x42;

/// `n` validators with development keys from seeds 0x80 + i, and the given powers.
fn validators(powers: &[u64]) -> (ValidatorSet, Vec<dev::DevSigningKey>) {
    let mut keys = Vec::new();
    let mut set = ValidatorSet::default();
    for (i, power) in powers.iter().enumerate() {
        let (sk, pk) = dev::keypair(&[0x80 + i as u8; 32]);
        keys.push(sk);
        set.validators.push(Validator {
            key: pk,
            power: *power,
        });
    }
    (set, keys)
}

fn checkpoint(set: &ValidatorSet, height: u64, block: u8) -> Checkpoint {
    Checkpoint {
        chain_id: CHAIN.to_vec(),
        epoch: 3,
        height,
        block_hash: [block; 32],
        validator_set_hash: set.hash(),
        vote_root: None,
    }
}

fn votes(cp: &Checkpoint, keys: &[dev::DevSigningKey], signers: &[u32]) -> FinalityProof {
    let message = cp.vote_message().unwrap();
    FinalityProof {
        votes: signers
            .iter()
            .map(|&i| (i, dev::sign(&keys[i as usize], &message)))
            .collect(),
    }
}

/// The committee's side, played by the development signer: root the votes, sign v2.
fn certify_v2(
    set: &ValidatorSet,
    mut cp: Checkpoint,
    proof: &FinalityProof,
) -> (CheckpointCertificate, EpochPublicKey, VoteSet) {
    let (root, _) = verify_finality_v2(&cp, set, proof).unwrap();
    let vote_set = VoteSet::from_proof(set.validators.len() as u32, proof).unwrap();
    assert_eq!(vote_set.root().unwrap(), root);
    cp.vote_root = Some(root);
    let (sk, pk) = dev::keypair(&[EPOCH_SEED; 32]);
    let key_id = pk.key_id();
    let signature = dev::sign(&sk, &cp.signing_message(&key_id).unwrap());
    let cert = CheckpointCertificate {
        checkpoint: cp,
        epoch_key_id: key_id,
        signature,
    };
    (cert, pk, vote_set)
}

#[test]
fn depth_is_fixed_by_the_set_size() {
    let cases = [
        (1, 0),
        (2, 1),
        (3, 2),
        (4, 2),
        (5, 3),
        (84, 7),
        (128, 7),
        (129, 8),
        (10_000, 14),
    ];
    for (n, depth) in cases {
        assert_eq!(vote_tree_depth(n), depth, "n = {n}");
    }
}

#[test]
fn leaves_are_domain_separated() {
    // a present vote, the absent marker and a vote of other bytes all differ, per position
    assert_ne!(vote_leaf(0, None), vote_leaf(1, None));
    assert_ne!(vote_leaf(0, None), vote_leaf(0, Some(&[])));
    assert_ne!(vote_leaf(0, Some(&[1])), vote_leaf(0, Some(&[1, 0])));
}

#[test]
fn version_2_certificate_roundtrips_and_is_32_bytes_longer() {
    let (set, keys) = validators(&[1, 1, 1, 1]);
    let cp = checkpoint(&set, 100, 0xb1);
    let proof = votes(&cp, &keys, &[0, 1, 3]);
    let (cert, pk, _) = certify_v2(&set, cp.clone(), &proof);
    cert.verify(&pk).unwrap();
    assert_eq!(cert.checkpoint.version(), FORMAT_VERSION_V2);
    let bytes = cert.to_bytes().unwrap();
    assert_eq!(bytes[4], FORMAT_VERSION_V2);
    assert_eq!(CheckpointCertificate::from_bytes(&bytes).unwrap(), cert);
    // 16-byte chain id: 3,475 bytes, against 3,443 for version 1
    let mut v1 = cert.clone();
    v1.checkpoint.vote_root = None;
    let v1_len = v1.to_bytes().unwrap().len();
    assert_eq!(bytes.len(), v1_len + 32);
    assert_eq!(bytes.len() - CHAIN.len() + 16, 3475);
    // v2 bytes relabelled as v1 have 32 trailing bytes
    let mut relabelled = bytes.clone();
    relabelled[4] = FORMAT_VERSION;
    assert!(CheckpointCertificate::from_bytes(&relabelled).is_err());
    // the vote root is signed: changing it breaks the signature
    let mut forged = cert.clone();
    forged.checkpoint.vote_root = Some([0; 32]);
    assert_eq!(forged.verify(&pk), Err(CheckpointError::BadSignature));
    // its signing message has its own domain and ends with the root
    let m = cert.checkpoint.signing_message(&pk.key_id()).unwrap();
    assert!(m.starts_with(CHECKPOINT_DOMAIN_V2));
    assert!(m.ends_with(&cert.checkpoint.vote_root.unwrap()));
    assert!(cp.vote_message().unwrap().starts_with(VOTE_DOMAIN));
}

#[test]
fn light_client_pins_the_certificate_version() {
    let (set, keys) = validators(&[1, 1, 1, 1]);
    let cp = checkpoint(&set, 100, 0xb1);
    let (v2, pk, _) = certify_v2(
        &set,
        cp,
        &votes(&checkpoint(&set, 100, 0xb1), &keys, &[0, 1, 2]),
    );
    // the same epoch key signs a version-1 certificate for a conflicting block
    let (sk, _) = dev::keypair(&[EPOCH_SEED; 32]);
    let v1_cp = checkpoint(&set, 100, 0xee);
    let v1 = CheckpointCertificate {
        signature: dev::sign(&sk, &v1_cp.signing_message(&pk.key_id()).unwrap()),
        checkpoint: v1_cp,
        epoch_key_id: pk.key_id(),
    };
    v1.verify(&pk).unwrap();
    let v2_client = LightClient::new(CHAIN.to_vec(), 3, pk.clone())
        .unwrap()
        .with_certificate_version(FORMAT_VERSION_V2)
        .unwrap();
    v2_client.verify_checkpoint(&v2).unwrap();
    assert_eq!(
        v2_client.verify_checkpoint(&v1),
        Err(CheckpointError::WrongCertificateVersion {
            expected: 2,
            got: 1
        })
    );
    let v1_client = LightClient::new(CHAIN.to_vec(), 3, pk).unwrap();
    assert_eq!(v1_client.certificate_version(), FORMAT_VERSION);
    assert_eq!(
        v1_client.verify_checkpoint(&v2),
        Err(CheckpointError::WrongCertificateVersion {
            expected: 1,
            got: 2
        })
    );
    assert!(
        LightClient::new(CHAIN.to_vec(), 3, dev::keypair(&[1; 32]).1)
            .unwrap()
            .with_certificate_version(3)
            .is_err()
    );
}

#[test]
fn every_position_opens_for_several_set_sizes() {
    for n in [1u32, 2, 3, 5, 7, 84] {
        let powers = vec![1; n as usize];
        let (set, keys) = validators(&powers);
        let cp = checkpoint(&set, 7, 0xb1);
        // every validator but the second votes (so more than 2/3 whenever n >= 4)
        let signers: Vec<u32> = (0..n).filter(|&i| i != 1 || n == 1).collect();
        let proof = votes(&cp, &keys, &signers);
        let vote_set = VoteSet::from_proof(n, &proof).unwrap();
        let mut cp2 = cp.clone();
        cp2.vote_root = Some(vote_set.root().unwrap());
        let (sk, pk) = dev::keypair(&[EPOCH_SEED; 32]);
        let cert = CheckpointCertificate {
            signature: dev::sign(&sk, &cp2.signing_message(&pk.key_id()).unwrap()),
            checkpoint: cp2,
            epoch_key_id: pk.key_id(),
        };
        for i in 0..n {
            let opening = vote_set.open(i).unwrap();
            assert_eq!(opening.path.len() as u32, vote_tree_depth(n));
            let vote = opening.verify(&cert, &set).unwrap();
            assert_eq!(vote.is_some(), signers.contains(&i), "n = {n}, i = {i}");
        }
        assert!(vote_set.open(n).is_err());
    }
}

#[test]
fn bad_openings_are_rejected() {
    let (set, keys) = validators(&[1, 1, 1, 1, 1]);
    let cp = checkpoint(&set, 9, 0xb1);
    let proof = votes(&cp, &keys, &[0, 2, 3, 4]);
    let (cert, _, vote_set) = certify_v2(&set, cp, &proof);
    let good = vote_set.open(2).unwrap();
    good.verify(&cert, &set).unwrap();

    let mut path = good.clone();
    path.path[0][0] ^= 1;
    assert!(matches!(
        path.verify(&cert, &set),
        Err(CheckpointError::BadOpening(_))
    ));
    let mut short = good.clone();
    short.path.pop();
    assert!(matches!(
        short.verify(&cert, &set),
        Err(CheckpointError::BadOpening(_))
    ));
    // moving an opening to another index fails: the leaf hashes its position
    let mut moved = good.clone();
    moved.index = 3;
    assert!(matches!(
        moved.verify(&cert, &set),
        Err(CheckpointError::BadOpening(_))
    ));
    // claiming absence for a validator that voted fails
    let mut hidden = good.clone();
    hidden.vote = None;
    assert!(matches!(
        hidden.verify(&cert, &set),
        Err(CheckpointError::BadOpening(_))
    ));
    // an index outside the set
    let outside = VoteOpening {
        index: 5,
        vote: None,
        path: good.path.clone(),
    };
    assert!(matches!(
        outside.verify(&cert, &set),
        Err(CheckpointError::BadOpening(_))
    ));
    // another validator set
    let (other, _) = validators(&[1, 1, 1, 1, 2]);
    assert_eq!(
        good.verify(&cert, &other),
        Err(CheckpointError::ValidatorSetMismatch)
    );
    // a version-1 certificate has nothing to open
    let mut v1 = cert.clone();
    v1.checkpoint.vote_root = None;
    assert_eq!(good.verify(&v1, &set), Err(CheckpointError::NoVoteRoot));
}

#[test]
fn a_committed_invalid_vote_is_caught_at_opening() {
    // An operator-built proof may carry bytes that are not a valid vote; the root commits to
    // them, and opening that position shows the vote is bad.
    let (set, keys) = validators(&[1, 1, 1, 1]);
    let cp = checkpoint(&set, 11, 0xb1);
    let mut proof = votes(&cp, &keys, &[0, 1, 2]);
    proof.votes.push((3, [7u8; SIGNATURE_BYTES]));
    let vote_set = VoteSet::from_proof(4, &proof).unwrap();
    let mut cp2 = cp.clone();
    cp2.vote_root = Some(vote_set.root().unwrap());
    let (sk, pk) = dev::keypair(&[EPOCH_SEED; 32]);
    let cert = CheckpointCertificate {
        signature: dev::sign(&sk, &cp2.signing_message(&pk.key_id()).unwrap()),
        checkpoint: cp2,
        epoch_key_id: pk.key_id(),
    };
    assert_eq!(
        vote_set.open(3).unwrap().verify(&cert, &set),
        Err(CheckpointError::BadVote(3))
    );
    // and the member's own check refuses such a proof before anything is signed
    assert_eq!(
        verify_finality_v2(&cp, &set, &proof),
        Err(CheckpointError::BadVote(3))
    );
}

#[test]
fn member_check_v2_needs_more_than_two_thirds_on_the_vote_message() {
    let (set, keys) = validators(&[3, 2, 2]);
    let cp = checkpoint(&set, 20, 0xb1);
    let (root, power) = verify_finality_v2(&cp, &set, &votes(&cp, &keys, &[0, 1])).unwrap();
    assert_eq!(power, 5);
    assert_eq!(
        root,
        VoteSet::from_proof(3, &votes(&cp, &keys, &[0, 1]))
            .unwrap()
            .root()
            .unwrap()
    );
    assert_eq!(
        verify_finality_v2(&cp, &set, &votes(&cp, &keys, &[1, 2])),
        Err(CheckpointError::InsufficientPower {
            signed: 4,
            total: 7
        })
    );
    // votes on the certificate's signing message (version-1 style) are not votes on the
    // vote message
    let (sk, pk) = (&keys, dev::keypair(&[EPOCH_SEED; 32]).1);
    let signing = cp.signing_message(&pk.key_id()).unwrap();
    let wrong = FinalityProof {
        votes: vec![
            (0, dev::sign(&sk[0], &signing)),
            (1, dev::sign(&sk[1], &signing)),
        ],
    };
    assert_eq!(
        verify_finality_v2(&cp, &set, &wrong),
        Err(CheckpointError::BadVote(0))
    );
    // a repeated index
    let mut repeated = votes(&cp, &keys, &[0, 1]);
    repeated.votes.push(repeated.votes[0]);
    assert!(verify_finality_v2(&cp, &set, &repeated).is_err());
}

#[test]
fn conflicting_certificates_name_exactly_the_double_signers() {
    // 6 validators, power 1 each. Block X: 0,1,2,3,4 vote. Block Y: 1,2,3,4,5 vote (1..4
    // double-sign). Each set holds 5 of 6 > 2/3; the intersection holds 4 > 1/3.
    let (set, keys) = validators(&[1, 1, 1, 1, 1, 1]);
    let x = checkpoint(&set, 50, 0xaa);
    let y = checkpoint(&set, 50, 0xbb);
    let (cert_x, pk, votes_x) = certify_v2(&set, x.clone(), &votes(&x, &keys, &[0, 1, 2, 3, 4]));
    let (cert_y, _, votes_y) = certify_v2(&set, y.clone(), &votes(&y, &keys, &[1, 2, 3, 4, 5]));
    let found = find_equivocations(&cert_x, &votes_x, &cert_y, &votes_y, &pk, &set).unwrap();
    let named: Vec<u32> = found.iter().map(|e| e.index).collect();
    assert_eq!(named, vec![1, 2, 3, 4]);
    let power: u64 = named
        .iter()
        .map(|&i| set.validators[i as usize].power)
        .sum();
    assert!(3 * u128::from(power) > set.total_power());
    // each piece of evidence stands on its own against the two certificates
    for e in &found {
        e.verify(&cert_x, &cert_y, &pk, &set).unwrap();
    }
    // evidence moved to an honest validator does not verify
    let mut framed = found[0].clone();
    framed.index = 0;
    assert!(framed.verify(&cert_x, &cert_y, &pk, &set).is_err());
}

#[test]
fn non_conflicting_pairs_and_wrong_vote_sets_are_refused() {
    let (set, keys) = validators(&[1, 1, 1, 1]);
    let x = checkpoint(&set, 60, 0xaa);
    let (cert_x, pk, votes_x) = certify_v2(&set, x.clone(), &votes(&x, &keys, &[0, 1, 2]));
    // the same block twice
    let (cert_x2, _, votes_x2) = certify_v2(&set, x.clone(), &votes(&x, &keys, &[1, 2, 3]));
    assert_eq!(
        find_equivocations(&cert_x, &votes_x, &cert_x2, &votes_x2, &pk, &set),
        Err(CheckpointError::NotConflicting("same block"))
    );
    // different heights
    let z = checkpoint(&set, 61, 0xcc);
    let (cert_z, _, votes_z) = certify_v2(&set, z.clone(), &votes(&z, &keys, &[1, 2, 3]));
    assert_eq!(
        find_equivocations(&cert_x, &votes_x, &cert_z, &votes_z, &pk, &set),
        Err(CheckpointError::NotConflicting("different heights"))
    );
    // a vote set that is not the one a certificate committed to
    let y = checkpoint(&set, 60, 0xbb);
    let (cert_y, _, _) = certify_v2(&set, y.clone(), &votes(&y, &keys, &[1, 2, 3]));
    let other_y = VoteSet::from_proof(4, &votes(&y, &keys, &[0, 1, 2])).unwrap();
    assert_eq!(
        find_equivocations(&cert_x, &votes_x, &cert_y, &other_y, &pk, &set),
        Err(CheckpointError::VoteRootMismatch)
    );
    // certificates under another key are not evidence against this epoch's validators
    let other_key = dev::keypair(&[0x99; 32]).1;
    assert!(matches!(
        find_equivocations(&cert_x, &votes_x, &cert_y, &votes_x, &other_key, &set),
        Err(CheckpointError::KeyMismatch)
    ));
}
