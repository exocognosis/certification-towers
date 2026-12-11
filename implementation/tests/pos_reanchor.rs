//! Rule 4 (re-key by commit) in the chain-agnostic layer: a re-anchor block's own commit
//! anchors a new committee key; nothing else does.

use lattice_aggregation::pos::adapter::*;
use lattice_aggregation::pos::message::*;
use lattice_aggregation::pos::reanchor::*;

/// A vote is valid when its signature is `sign_bytes || pk` (as in pos_core).
struct EchoVerifier;
impl VoteVerifier for EchoVerifier {
    fn verify(&self, v: &ValidatorEntry, vote: &Vote) -> bool {
        let mut want = vote.sign_bytes.clone();
        want.extend_from_slice(&v.public_key);
        vote.signature == want
    }
}

const CHAIN: &str = "stub-1";
const H: u64 = 500;
const EPOCH: u64 = 9;
const OLD: [u8; 32] = [0x0d; 32];

struct Chain {
    final_height: u64,
    voters: usize,
    payloads: Result<Vec<Vec<u8>>, AdapterError>,
}

impl ChainAdapter for Chain {
    fn chain_id(&self) -> &str {
        CHAIN
    }
    fn vote_mode(&self) -> VoteMode {
        VoteMode::Recorded
    }
    fn finality(&self) -> Finality {
        Finality::Instant
    }
    fn finalized_height(&self) -> Result<u64, AdapterError> {
        Ok(self.final_height)
    }
    fn validator_set(&self, _h: u64) -> Result<Vec<ValidatorEntry>, AdapterError> {
        Ok((0..7).map(|i| ValidatorEntry { weight: 1, public_key: vec![i as u8; 4], scheme: "test".into() }).collect())
    }
    fn block_hash(&self, _h: u64) -> Result<Vec<u8>, AdapterError> {
        Ok(vec![0xab; 32])
    }
    fn raw_votes(&self, _h: u64) -> Result<Vec<Vote>, AdapterError> {
        Ok((0..self.voters)
            .map(|i| {
                let sign_bytes = vec![b'v', i as u8];
                let mut signature = sign_bytes.clone();
                signature.extend_from_slice(&[i as u8; 4]);
                Vote { index: i, sign_bytes, signature, block_hash: vec![0xab; 32], included_at: None }
            })
            .collect())
    }
    fn block_payloads(&self, _h: u64) -> Result<Vec<Vec<u8>>, AdapterError> {
        self.payloads.clone()
    }
}

fn new_key() -> Vec<u8> {
    vec![0x5a; 1952]
}

fn msg(chain: &str, epoch: u64, old: &[u8; 32], key: &[u8]) -> Vec<u8> {
    reanchor_message(chain, epoch, old, key).unwrap()
}

fn chain(voters: usize, payloads: Vec<Vec<u8>>) -> Chain {
    Chain { final_height: H + 1, voters, payloads: Ok(payloads) }
}

fn check(c: &Chain) -> Result<CheckedVoteSet, ReAnchorError> {
    verify_reanchor(c, &EchoVerifier, H, EPOCH, &OLD, &new_key())
}

#[test]
fn a_block_carrying_the_message_with_a_quorum_commit_anchors_the_key() {
    let c = chain(5, vec![b"other tx".to_vec(), msg(CHAIN, EPOCH, &OLD, &new_key())]);
    let commit = check(&c).unwrap();
    assert_eq!(commit.height, H);
    assert_eq!(commit.weight, 5);
}

#[test]
fn no_quorum_no_anchor() {
    let c = chain(4, vec![msg(CHAIN, EPOCH, &OLD, &new_key())]); // 4 of 7 <= 2W/3
    assert_eq!(check(&c), Err(ReAnchorError::Votes(CheckError::NoQuorum { weight: 4, total: 7 })));
}

#[test]
fn the_block_must_carry_exactly_this_message() {
    for wrong in [
        msg("stub-2", EPOCH, &OLD, &new_key()),
        msg(CHAIN, EPOCH + 1, &OLD, &new_key()),
        msg(CHAIN, EPOCH, &[0x0e; 32], &new_key()),
        msg(CHAIN, EPOCH, &OLD, &[0x5b; 1952]),
    ] {
        let c = chain(7, vec![wrong.clone()]);
        let got = check(&c);
        // another chain's re-anchor is not this chain's: absent; this chain's other one: conflict
        if wrong.starts_with(&msg(CHAIN, 0, &OLD, &[])[..REANCHOR_DOMAIN.len() + 2 + CHAIN.len()]) {
            assert_eq!(got, Err(ReAnchorError::Conflict));
        } else {
            assert_eq!(got, Err(ReAnchorError::Absent));
        }
    }
    assert_eq!(check(&chain(7, vec![])), Err(ReAnchorError::Absent));
}

#[test]
fn two_reanchors_for_one_chain_in_a_block_are_refused() {
    let c = chain(7, vec![msg(CHAIN, EPOCH, &OLD, &new_key()), msg(CHAIN, EPOCH, &OLD, &[0x5b; 1952])]);
    assert_eq!(check(&c), Err(ReAnchorError::Conflict));
}

#[test]
fn not_final_or_no_payloads_fails_closed() {
    let mut c = chain(7, vec![msg(CHAIN, EPOCH, &OLD, &new_key())]);
    c.final_height = H;
    assert!(matches!(check(&c), Err(ReAnchorError::Votes(CheckError::Adapter(AdapterError::NotFinal { .. })))));
    let c = Chain { final_height: H + 1, voters: 7, payloads: Err(AdapterError::Node("unsupported".into())) };
    assert!(matches!(check(&c), Err(ReAnchorError::Votes(CheckError::Adapter(AdapterError::Node(_))))));
}

#[test]
fn the_message_layout_is_fixed() {
    let m = msg(CHAIN, EPOCH, &OLD, &[1, 2, 3]);
    let mut want = b"core/re-anchor/v2".to_vec();
    want.extend_from_slice(&(CHAIN.len() as u16).to_be_bytes());
    want.extend_from_slice(CHAIN.as_bytes());
    want.extend_from_slice(&EPOCH.to_be_bytes());
    want.extend_from_slice(&OLD);
    want.extend_from_slice(&3u16.to_be_bytes());
    want.extend_from_slice(&[1, 2, 3]);
    assert_eq!(m, want);
}

// ---- Rule rekey: cross-block uniqueness, a fresh index, provenance -------------------------

const RUN: [u8; 32] = [0x11; 32];

/// e′'s committee: five holders, seats 2, 1, 1, 2, 1 (2t + 1 = 7, so more than t is 4).
fn committee() -> Vec<SeatHolder> {
    [2u64, 1, 1, 2, 1]
        .iter()
        .enumerate()
        .map(|(i, &seats)| SeatHolder {
            key: ValidatorEntry { weight: 1, public_key: vec![0xc0 + i as u8; 4], scheme: "test".into() },
            seats,
        })
        .collect()
}

/// Holder `i`'s authorisation payload, signed with the echo scheme unless `forged`.
fn auth(i: u32, epoch: u64, run: &[u8; 32], key: &[u8], forged: bool) -> Vec<u8> {
    let statement = rekey_authorisation_message(CHAIN, epoch, run, key).unwrap();
    let mut sig = statement.clone();
    sig.extend_from_slice(&[if forged { 0 } else { 0xc0 + i as u8 }; 4]);
    let mut p = statement;
    p.extend_from_slice(&i.to_be_bytes());
    p.extend_from_slice(&(sig.len() as u16).to_be_bytes());
    p.extend_from_slice(&sig);
    p
}

fn rekey_block(holders: &[u32]) -> Chain {
    let mut payloads = vec![msg(CHAIN, EPOCH, &OLD, &new_key())];
    payloads.extend(holders.iter().map(|&i| auth(i, EPOCH, &RUN, &new_key(), false)));
    chain(7, payloads)
}

/// A verifier that saw the lost key `OLD` anchored for index e = EPOCH - 1.
fn known() -> ReKeyLedger {
    let mut l = ReKeyLedger::default();
    l.record_rotation(EPOCH - 1, &OLD);
    l
}

fn new_id() -> [u8; 32] {
    key_id(&new_key())
}

fn hexs(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn rekey(c: &Chain, ledger: &ReKeyLedger) -> Result<CheckedReKey, ReKeyError> {
    verify_rekey(c, &EchoVerifier, ledger, H, EPOCH, &OLD, &new_key(), &committee())
}

#[test]
fn more_than_t_seats_authorising_one_run_anchor_the_key() {
    let got = rekey(&rekey_block(&[0, 3]), &known()).unwrap(); // 2 + 2 = 4 of 7
    assert_eq!((got.run_id, got.authorised_seats, got.commit.height), (RUN, 4, H));
}

#[test]
fn at_most_t_seats_are_refused() {
    let got = rekey(&rekey_block(&[0, 1, 2]), &known()); // 2 + 1 + 1 = 4: passes
    assert!(got.is_ok());
    let got = rekey(&rekey_block(&[1, 2, 4]), &known()); // 3 of 7
    assert_eq!(got, Err(ReKeyError::TooFewAuthorisations { seats: 3, total: 7 }));
}

#[test]
fn a_holder_counts_once_and_bad_or_foreign_authorisations_do_not_count() {
    let mut c = rekey_block(&[0, 0, 0]); // the same holder three times: 2 seats
    let p = c.payloads.as_mut().unwrap();
    p.push(auth(3, EPOCH, &RUN, &new_key(), true)); // bad signature
    p.push(auth(1, EPOCH + 1, &RUN, &new_key(), false)); // another index
    p.push(auth(2, EPOCH, &RUN, &[0x5b; 1952], false)); // another key
    p.push(auth(9, EPOCH, &RUN, &new_key(), false)); // no such holder
    let mut truncated = auth(4, EPOCH, &RUN, &new_key(), false);
    truncated.pop(); // malformed
    p.push(truncated);
    assert_eq!(rekey(&c, &known()), Err(ReKeyError::TooFewAuthorisations { seats: 2, total: 7 }));
}

#[test]
fn two_runs_each_with_more_than_t_seats_are_refused() {
    let mut c = rekey_block(&[0, 3]);
    let other = [0x22; 32];
    c.payloads.as_mut().unwrap().extend([0u32, 1, 2].iter().map(|&i| auth(i, EPOCH, &other, &new_key(), false)));
    assert_eq!(rekey(&c, &known()), Err(ReKeyError::ConflictingRuns));
}

#[test]
fn a_second_block_re_anchoring_from_the_same_key_is_refused() {
    let mut ledger = known();
    assert!(rekey(&rekey_block(&[0, 3]), &ledger).is_ok());
    ledger.record_rekey(H - 100, EPOCH, &OLD, &new_id()); // an earlier block re-anchored from OLD
    assert_eq!(rekey(&rekey_block(&[0, 3]), &ledger), Err(ReKeyError::AlreadyReanchored(H - 100)));
    let mut same = known();
    same.record_rekey(H, EPOCH, &OLD, &new_id()); // re-checking the recorded block itself is allowed
    assert!(rekey(&rekey_block(&[0, 3]), &same).is_ok());
}

#[test]
fn an_index_that_already_has_a_key_is_refused() {
    let mut ledger = known();
    ledger.record_rotation(EPOCH, &[0x33; 32]);
    assert_eq!(rekey(&rekey_block(&[0, 3]), &ledger), Err(ReKeyError::IndexClosed(EPOCH)));
}

#[test]
fn the_rekey_block_still_needs_its_commit_and_message() {
    let mut c = rekey_block(&[0, 3]);
    c.voters = 4;
    assert!(matches!(rekey(&c, &known()), Err(ReKeyError::ReAnchor(ReAnchorError::Votes(_)))));
    let mut c = rekey_block(&[0, 3]);
    c.payloads.as_mut().unwrap().remove(0);
    assert_eq!(rekey(&c, &known()), Err(ReKeyError::ReAnchor(ReAnchorError::Absent)));
    assert_eq!(
        verify_rekey(&rekey_block(&[0, 3]), &EchoVerifier, &known(), H, EPOCH, &OLD, &new_key(), &[]),
        Err(ReKeyError::BadSeats)
    );
}

#[test]
fn the_authorisation_layout_is_fixed() {
    let m = rekey_authorisation_message("ab", 2, &[7; 32], &[9, 9]).unwrap();
    let mut want = b"core/re-key-authorisation/v1".to_vec();
    want.extend_from_slice(&[0, 2, b'a', b'b']);
    want.extend_from_slice(&2u64.to_be_bytes());
    want.extend_from_slice(&[7; 32]);
    want.extend_from_slice(&[0, 2, 9, 9]);
    assert_eq!(m, want);
}

#[test]
fn the_lost_key_must_be_known_and_e_prime_the_first_open_index_after_it() {
    // a verifier that never saw OLD anchored cannot place e′
    assert_eq!(rekey(&rekey_block(&[0, 3]), &ReKeyLedger::default()), Err(ReKeyError::UnknownKey));
    // OLD served EPOCH - 2 and EPOCH - 1 is still open: the re-key belongs there, not at EPOCH
    let mut gap = ReKeyLedger::default();
    gap.record_rotation(EPOCH - 2, &OLD);
    assert_eq!(rekey(&rekey_block(&[0, 3]), &gap), Err(ReKeyError::NotFirstIndex(Some(EPOCH - 1))));
    // EPOCH - 1 closed by another key in between: EPOCH is first again
    gap.record_rotation(EPOCH - 1, &[0x44; 32]);
    assert!(rekey(&rekey_block(&[0, 3]), &gap).is_ok());
    // the lost key at the top of the range: no open index after u64::MAX
    let mut top = ReKeyLedger::default();
    top.record_rotation(u64::MAX, &OLD);
    assert_eq!(rekey(&rekey_block(&[0, 3]), &top), Err(ReKeyError::NotFirstIndex(None)));
}

#[test]
fn the_bytes_match_the_python_members_vectors() {
    // the same hex is asserted in script_tests/test_committee_members.py (MemberReKeyTest)
    let old: [u8; 32] = core::array::from_fn(|i| i as u8);
    let re = reanchor_message("core-test", 7, &old, &[0xaa, 0xbb]).unwrap();
    assert_eq!(
        hexs(&re),
        concat!(
            "636f72652f72652d616e63686f722f76320009636f72652d746573740000000000000007",
            "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f0002aabb"
        )
    );
    let mut p = rekey_authorisation_message("core-test", 7, &[9; 32], &[0xaa, 0xbb]).unwrap();
    p.extend_from_slice(&2u32.to_be_bytes());
    p.extend_from_slice(&[0, 3, 1, 2, 3]);
    let want = format!(
        "{}0000000000000007{}0002aabb000000020003010203",
        "636f72652f72652d6b65792d617574686f7269736174696f6e2f76310009636f72652d74657374",
        "09".repeat(32)
    );
    assert_eq!(hexs(&p), want);
}

fn store_path(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("rekey-store-{}-{}", tag, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir.join("ledger.bin")
}

#[test]
fn the_store_keeps_every_record_across_reopen() {
    let path = store_path("reopen");
    let mut store = ReKeyStore::open(&path, false).unwrap();
    store.record_rotation(EPOCH - 1, &OLD).unwrap();
    let c = committee();
    assert!(verify_rekey(&rekey_block(&[0, 3]), &EchoVerifier, &store, H, EPOCH, &OLD, &new_key(), &c).is_ok());
    store.record_rekey(H, EPOCH, &OLD, &new_id()).unwrap();
    let again = ReKeyStore::open(&path, true).unwrap();
    assert_eq!(again.ledger(), store.ledger());
    assert_eq!(again.reanchored_from(&OLD), Some(H));
    assert_eq!(again.key_index(&new_id()), Some(EPOCH));
    // a second block from OLD is refused by the reopened store
    assert_eq!(
        verify_rekey(&rekey_block(&[0, 3]), &EchoVerifier, &again, H + 7, EPOCH, &OLD, &new_key(), &c),
        Err(ReKeyError::AlreadyReanchored(H))
    );
}

#[test]
fn a_lost_corrupt_or_pruning_store_fails_closed() {
    let path = store_path("closed");
    assert!(matches!(ReKeyStore::open(&path, true), Err(StoreError::Missing)));
    let mut a = ReKeyStore::open(&path, false).unwrap();
    a.record_rotation(1, &OLD).unwrap();
    let mut stale = ReKeyStore::open(&path, true).unwrap(); // opened before b's record
    let mut b = ReKeyStore::open(&path, true).unwrap();
    b.record_rotation(2, &[0x44; 32]).unwrap();
    // `stale` lacks b's entry: saving its view would prune it
    assert!(matches!(stale.record_rotation(3, &[0x55; 32]), Err(StoreError::WouldPrune)));
    let mut bytes = std::fs::read(&path).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    std::fs::write(&path, &bytes).unwrap();
    assert!(matches!(ReKeyStore::open(&path, true), Err(StoreError::Corrupt)));
    assert_eq!(ReKeyLedger::decode(&known().encode()), Some(known()));
}
