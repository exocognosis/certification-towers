//! Core chain-agnostic layer: vote-set check in both vote modes, vote root, openings.

use lattice_aggregation::pos::adapter::*;
use lattice_aggregation::pos::message::*;

/// A verifier for tests: a vote is valid when its signature is `sign_bytes || pk`.
struct EchoVerifier;
impl VoteVerifier for EchoVerifier {
    fn verify(&self, v: &ValidatorEntry, vote: &Vote) -> bool {
        let mut want = vote.sign_bytes.clone();
        want.extend_from_slice(&v.public_key);
        vote.signature == want
    }
}

struct StubChain {
    mode: VoteMode,
    final_height: u64,
    weights: Vec<u64>,
    votes: Vec<Vote>,
}

impl StubChain {
    fn validators(&self) -> Vec<ValidatorEntry> {
        self.weights
            .iter()
            .enumerate()
            .map(|(i, &w)| ValidatorEntry { weight: w, public_key: vec![i as u8; 4], scheme: "test".into() })
            .collect()
    }
}

impl ChainAdapter for StubChain {
    fn chain_id(&self) -> &str {
        "stub-1"
    }
    fn vote_mode(&self) -> VoteMode {
        self.mode
    }
    fn finality(&self) -> Finality {
        Finality::Instant
    }
    fn finalized_height(&self) -> Result<u64, AdapterError> {
        Ok(self.final_height)
    }
    fn validator_set(&self, _h: u64) -> Result<Vec<ValidatorEntry>, AdapterError> {
        Ok(self.validators())
    }
    fn block_hash(&self, _h: u64) -> Result<Vec<u8>, AdapterError> {
        Ok(vec![0xab; 32])
    }
    fn raw_votes(&self, _h: u64) -> Result<Vec<Vote>, AdapterError> {
        Ok(self.votes.clone())
    }
    fn block_payloads(&self, _h: u64) -> Result<Vec<Vec<u8>>, AdapterError> {
        Err(AdapterError::Node("no payloads in this stub".into()))
    }
}

fn vote(i: usize, block: u8, at: Option<u64>) -> Vote {
    let sign_bytes = vec![b'v', i as u8, block];
    let mut signature = sign_bytes.clone();
    signature.extend_from_slice(&[i as u8; 4]);
    Vote { index: i, sign_bytes, signature, block_hash: vec![block; 32], included_at: at }
}

fn carried(votes: Vec<Vote>) -> StubChain {
    StubChain { mode: VoteMode::Carried { window: 5 }, final_height: 110, weights: vec![1; 7], votes }
}

#[test]
fn recorded_quorum_is_accepted_and_absent_slots_kept() {
    let chain = StubChain {
        mode: VoteMode::Recorded,
        final_height: 101,
        weights: vec![1; 7],
        votes: (0..5).map(|i| vote(i, 0xab, None)).collect(),
    };
    let set = read_vote_set(&chain, &EchoVerifier, 100).unwrap();
    assert_eq!(set.weight, 5);
    assert_eq!(set.slots.iter().filter(|s| s.is_none()).count(), 2);
}

#[test]
fn two_thirds_exactly_is_not_a_quorum() {
    let chain = StubChain {
        mode: VoteMode::Recorded,
        final_height: 101,
        weights: vec![1; 6],
        votes: (0..4).map(|i| vote(i, 0xab, None)).collect(),
    };
    assert_eq!(read_vote_set(&chain, &EchoVerifier, 100), Err(CheckError::NoQuorum { weight: 4, total: 6 }));
}

#[test]
fn recorded_mode_waits_for_the_next_block() {
    let chain = StubChain { mode: VoteMode::Recorded, final_height: 100, weights: vec![1; 3], votes: vec![] };
    assert!(matches!(
        read_vote_set(&chain, &EchoVerifier, 100),
        Err(CheckError::Adapter(AdapterError::NotFinal { need: 101, have: 100 }))
    ));
}

#[test]
fn carried_mode_waits_for_the_whole_window() {
    let mut chain = carried((0..5).map(|i| vote(i, 0xab, Some(101))).collect());
    chain.final_height = 104;
    assert!(matches!(
        read_vote_set(&chain, &EchoVerifier, 100),
        Err(CheckError::Adapter(AdapterError::NotFinal { need: 105, .. }))
    ));
    chain.final_height = 105;
    assert!(read_vote_set(&chain, &EchoVerifier, 100).is_ok());
}

#[test]
fn carried_vote_outside_the_window_is_refused() {
    let mut votes: Vec<Vote> = (0..5).map(|i| vote(i, 0xab, Some(102))).collect();
    votes[3].included_at = Some(106);
    assert_eq!(read_vote_set(&carried(votes), &EchoVerifier, 100), Err(CheckError::OutsideWindow(3)));
}

#[test]
fn vote_for_another_block_and_bad_signature_are_refused() {
    let mut votes: Vec<Vote> = (0..5).map(|i| vote(i, 0xab, Some(101))).collect();
    votes.push(vote(1, 0xcd, Some(102)));
    assert_eq!(read_vote_set(&carried(votes), &EchoVerifier, 100), Err(CheckError::WrongBlock(1)));
    let mut votes: Vec<Vote> = (0..5).map(|i| vote(i, 0xab, Some(101))).collect();
    votes[2].signature[0] ^= 1;
    assert_eq!(read_vote_set(&carried(votes), &EchoVerifier, 100), Err(CheckError::BadSignature(2)));
}

#[test]
fn openings_verify_and_bind_position_and_content() {
    let chain = carried((0..5).map(|i| vote(i, 0xab, Some(101))).collect());
    let set = read_vote_set(&chain, &EchoVerifier, 100).unwrap();
    let root = vote_root(&set.slots);
    for i in 0..7 {
        let path = open(&set.slots, i);
        assert!(verify_opening(&root, 7, i, set.slots[i].as_ref(), &path), "position {i}");
    }
    let path = open(&set.slots, 2);
    // wrong content, wrong position, absent claimed for a present vote, wrong shape
    let other = vote(3, 0xab, Some(101));
    assert!(!verify_opening(&root, 7, 2, Some(&other), &path));
    assert!(!verify_opening(&root, 7, 3, set.slots[2].as_ref(), &path));
    assert!(!verify_opening(&root, 7, 2, None, &path));
    assert!(!verify_opening(&root, 7, 2, set.slots[2].as_ref(), &path[..2]));
    assert!(!verify_opening(&root, 16, 2, set.slots[2].as_ref(), &path));
}

#[test]
fn message_binds_root_chain_epoch_and_key() {
    let chain = carried((0..5).map(|i| vote(i, 0xab, Some(101))).collect());
    let set = read_vote_set(&chain, &EchoVerifier, 100).unwrap();
    let pk = vec![7u8; 1952];
    let m = certificate_message("stub-1", 3, &set, &pk).unwrap();
    let mut fewer = set.clone();
    fewer.slots[4] = None;
    assert_ne!(m, certificate_message("stub-1", 3, &fewer, &pk).unwrap());
    assert_ne!(m, certificate_message("stub-2", 3, &set, &pk).unwrap());
    assert_ne!(m, certificate_message("stub-1", 4, &set, &pk).unwrap());
    assert_ne!(m, certificate_message("stub-1", 3, &set, &[8u8; 1952]).unwrap());
    assert!(m.starts_with(CERTIFICATE_DOMAIN));
    let r = rotation_message("stub-1", 4, &[1; 32], &pk).unwrap();
    assert!(r.starts_with(ROTATION_DOMAIN));
    assert_ne!(r, rotation_message("stub-1", 5, &[1; 32], &pk).unwrap());
    assert_ne!(r, rotation_message("stub-1", 4, &[2; 32], &pk).unwrap());
}
