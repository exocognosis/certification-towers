//! Openings of the tower vote root R and accountability over Dytallix commits
//! (Plan 2, Task 3; spec §9.2).
//!
//! Real fixtures (`tests/fixtures/dytallix/commits/`, 4 validators, h7 with an
//! absent entry and round 1) cover openings. Double-signs and conflicts need
//! validator keys, so they run on a synthetic chain: dev ML-DSA-65 keys, served
//! as RPC JSON and parsed by the same parsers, and accepted by
//! `certificate_for` (header hash, ValidatorsHash and LastCommitHash all bind).
#![cfg(feature = "dytallix")]

use std::path::{Path, PathBuf};
use std::process::Command;

use lattice_aggregation::checkpoint::dev;
use lattice_aggregation::dytallix::opening::{
    conflict_signers, double_signers, verify_certificate, ChainData, Opening, SignedVote,
};
use lattice_aggregation::dytallix::vote_root::{
    certificate_for, parse_block, parse_header, parse_timestamp, parse_validators, BlockId,
    BlockIdFlag, Commit, Header, PartSetHeader, ValidatorSet, VoteRootError, PRECOMMIT,
};
use lattice_aggregation::dytallix::wire::{
    key_id, CertificateConflict, CheckpointCertificate, CERTIFICATE_BYTES, CONFLICT_BYTES, VERSION,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

const COMMITTEE_SEED: [u8; 32] = [0xC0; 32];

fn hex_lower(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn hex_upper(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02X}")).collect()
}

fn b64(data: &[u8]) -> String {
    const A: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for c in data.chunks(3) {
        let n = (c[0] as u32) << 16
            | (*c.get(1).unwrap_or(&0) as u32) << 8
            | *c.get(2).unwrap_or(&0) as u32;
        for k in 0..4 {
            if k <= c.len() {
                out.push(A[(n >> (18 - 6 * k) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// Header h, commit (block h+1) and validators at h, as parsed.
#[derive(Clone)]
struct Chain {
    chain_id: String,
    header: Header,
    commit: Commit,
    validators: ValidatorSet,
    /// Raw RPC bodies: block?height=h, block?height=h+1, validators?height=h.
    json: [String; 3],
}

impl Chain {
    fn data(&self) -> ChainData<'_> {
        ChainData {
            header: &self.header,
            commit: &self.commit,
            validators: &self.validators,
        }
    }

    fn block_hash(&self) -> [u8; 32] {
        self.header.hash()
    }

    /// A certificate over this chain's R, signed by the dev committee key.
    fn certificate(&self, epoch: u64) -> CheckpointCertificate {
        let (message, r, _) = certificate_for(
            &self.chain_id,
            epoch,
            self.header.height,
            &self.block_hash(),
            &self.header,
            &self.commit,
            &self.validators,
            None,
        )
        .expect("certificate_for accepts the chain");
        let (sk, pk) = dev::keypair(&COMMITTEE_SEED);
        CheckpointCertificate {
            version: VERSION,
            epoch,
            height: self.header.height,
            block_hash: self.block_hash(),
            digest: r,
            key_id: key_id(&pk.0),
            signature: dev::sign(&sk, &message).to_vec(),
        }
    }

    fn write(&self, dir: &Path, tag: &str) -> [PathBuf; 3] {
        std::fs::create_dir_all(dir).unwrap();
        let names = ["header", "block", "validators"];
        std::array::from_fn(|i| {
            let p = dir.join(format!("{tag}-{}.json", names[i]));
            std::fs::write(&p, &self.json[i]).unwrap();
            p
        })
    }
}

fn committee_key() -> Vec<u8> {
    dev::keypair(&COMMITTEE_SEED).1 .0.to_vec()
}

fn fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/dytallix/commits")
}

fn fixture_names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(fixture_dir())
        .unwrap()
        .filter_map(|e| {
            let n = e.ok()?.file_name().into_string().ok()?;
            n.strip_suffix("-block.json").map(str::to_owned)
        })
        .collect();
    names.sort();
    assert!(names.len() >= 3);
    names
}

fn fixture(name: &str) -> Chain {
    let read = |k: &str| std::fs::read_to_string(fixture_dir().join(format!("{name}-{k}.json")));
    let json = [
        read("header").unwrap(),
        read("block").unwrap(),
        read("validators").unwrap(),
    ];
    let commit = parse_block(&json[1]).unwrap();
    Chain {
        chain_id: commit.chain_id.clone(),
        header: parse_header(&json[0]).unwrap(),
        validators: parse_validators(&json[2]).unwrap(),
        commit,
        json,
    }
}

// ------------------------------------------------------------ synthetic chain

fn val_seed(i: usize) -> [u8; 32] {
    let mut s = [0x5A; 32];
    s[0] = i as u8;
    s
}

fn address(pk: &[u8]) -> Vec<u8> {
    Sha256::digest(pk)[..20].to_vec()
}

fn h32(tag: &str) -> String {
    hex_upper(&Sha256::digest(tag.as_bytes()))
}

fn block_id_json(id: &BlockId) -> Value {
    json!({"hash": hex_upper(&id.hash), "parts": {"total": id.parts.total, "hash": hex_upper(&id.parts.hash)}})
}

fn vote_time(i: usize, salt: u32) -> String {
    format!("2026-11-07T12:00:{:02}.{:09}Z", 10 + i, 100 + salt)
}

/// How validator i appears in the synthetic commit.
#[derive(Clone, Copy, PartialEq)]
enum Entry {
    Block,
    Nil,
    Absent,
}

/// A synthetic chain at `height`/`round` whose block differs by `fork_tag`.
fn synth(height: u64, round: i32, powers: &[i64], entries: &[Entry], fork_tag: &str) -> Chain {
    let chain_id = "tower-synth-1".to_string();
    let keys: Vec<_> = (0..powers.len())
        .map(|i| dev::keypair(&val_seed(i)))
        .collect();
    let vals: Vec<Value> = keys
        .iter()
        .zip(powers)
        .map(|((_, pk), p)| {
            json!({"address": hex_upper(&address(&pk.0)),
                   "pub_key": {"type": "cometbft/PubKeyMlDsa65", "value": b64(&pk.0)},
                   "voting_power": p.to_string(), "proposer_priority": "0"})
        })
        .collect();
    let n = powers.len().to_string();
    let validators_json = json!({"jsonrpc": "2.0", "id": -1, "result": {
        "block_height": height.to_string(), "validators": vals, "count": n, "total": n}})
    .to_string();
    let vset = parse_validators(&validators_json).unwrap();
    let header_value = |h: u64, last_id: Value, last_commit: String, app: &str| {
        json!({"version": {"block": "11", "app": "2"}, "chain_id": chain_id, "height": h.to_string(),
               "time": format!("2026-11-07T12:00:0{}.5Z", h % 10),
               "last_block_id": last_id, "last_commit_hash": last_commit,
               "data_hash": h32("data"), "validators_hash": hex_upper(&vset.hash()),
               "next_validators_hash": hex_upper(&vset.hash()), "consensus_hash": h32("consensus"),
               "app_hash": h32(app), "last_results_hash": h32("results"),
               "evidence_hash": h32("evidence"), "proposer_address": hex_upper(&address(&keys[0].1 .0))})
    };
    let prev = json!({"hash": h32("prev"), "parts": {"total": 1, "hash": h32("prev-parts")}});
    let header_json = json!({"result": {"block": {"header":
        header_value(height, prev, h32("prev-commit"), &format!("app-{fork_tag}"))}}})
    .to_string();
    let header = parse_header(&header_json).unwrap();
    let id = BlockId {
        hash: header.hash().to_vec(),
        parts: PartSetHeader {
            total: 1,
            hash: Sha256::digest(format!("parts-{fork_tag}")).to_vec(),
        },
    };
    let sigs: Vec<Value> = entries
        .iter()
        .enumerate()
        .map(|(i, e)| {
            if *e == Entry::Absent {
                return json!({"block_id_flag": 1, "validator_address": "",
                              "timestamp": "0001-01-01T00:00:00Z", "signature": null});
            }
            let ts = parse_timestamp(&vote_time(i, 0)).unwrap();
            let bid = (*e == Entry::Block).then_some(&id);
            let sb = lattice_aggregation::dytallix::vote_root::canonical_vote_sign_bytes(
                PRECOMMIT,
                &chain_id,
                height as i64,
                round as i64,
                bid,
                ts,
            );
            let sig = dev::sign(&keys[i].0, &sb);
            json!({"block_id_flag": if *e == Entry::Block {2} else {3},
                   "validator_address": hex_upper(&address(&keys[i].1 .0)),
                   "timestamp": vote_time(i, 0), "signature": b64(&sig)})
        })
        .collect();
    let block = |last_commit_hash: String| {
        json!({"result": {"block": {
            "header": header_value(height + 1, block_id_json(&id), last_commit_hash, "next"),
            "last_commit": {"height": height.to_string(), "round": round,
                            "block_id": block_id_json(&id), "signatures": sigs}}}})
        .to_string()
    };
    let draft = parse_block(&block(h32("placeholder"))).unwrap();
    let block_json = block(hex_upper(&draft.hash()));
    let commit = parse_block(&block_json).unwrap();
    Chain {
        chain_id,
        header,
        commit,
        validators: vset,
        json: [header_json, block_json, validators_json],
    }
}

/// A precommit by synthetic validator `i`, signed with its dev key.
fn precommit(
    chain: &Chain,
    i: usize,
    height: u64,
    round: i32,
    block_id: Option<BlockId>,
    salt: u32,
) -> SignedVote {
    let (sk, pk) = dev::keypair(&val_seed(i));
    let mut v = SignedVote {
        msg_type: PRECOMMIT,
        height,
        round,
        block_id,
        timestamp: parse_timestamp(&vote_time(i, salt)).unwrap(),
        validator_address: address(&pk.0),
        validator_index: i as u32,
        signature: Vec::new(),
    };
    v.signature = dev::sign(&sk, &v.sign_bytes(&chain.chain_id)).to_vec();
    v
}

fn other_block(tag: &str) -> BlockId {
    BlockId {
        hash: Sha256::digest(tag.as_bytes()).to_vec(),
        parts: PartSetHeader {
            total: 1,
            hash: Sha256::digest(format!("{tag}-parts")).to_vec(),
        },
    }
}

const FOUR: [i64; 4] = [10, 10, 10, 10];

// ------------------------------------------------------------ (a) and (c)

#[test]
fn every_fixture_opening_verifies_against_r() {
    for name in fixture_names() {
        let c = fixture(&name);
        let cert = c.certificate(1);
        verify_certificate(&c.chain_id, &cert, &committee_key()).unwrap();
        for i in 0..c.commit.signatures.len() {
            let o = Opening::open(&c.chain_id, &cert, c.data(), i as u32).unwrap();
            let got = o
                .verify(&c.chain_id, &cert, &c.header, &c.validators)
                .unwrap_or_else(|e| panic!("{name} #{i}: {e:?}"));
            let sig = &c.commit.signatures[i];
            match got {
                None => assert_eq!(sig.flag, BlockIdFlag::Absent, "{name} #{i}"),
                Some(v) => {
                    assert_eq!(v.validator_index, i as u32);
                    assert_eq!(v.signature, sig.signature);
                    assert_eq!(v.height, c.commit.height);
                    assert_eq!(v.round, c.commit.round);
                    assert_eq!(v.block_id.as_ref(), Some(&c.commit.block_id));
                    // the sign bytes are the commit's own, recomputed
                    assert_eq!(
                        Some(v.sign_bytes(&c.chain_id)),
                        c.commit.sign_bytes(&c.chain_id, i)
                    );
                }
            }
            // JSON round trip
            let back = Opening::from_json(&o.to_json()).unwrap();
            assert_eq!(back, o);
        }
    }
}

#[test]
fn the_re_implemented_node_hash_matches_the_vote_set_tree() {
    // certificate_for's R is VoteSet::root. An opening built from
    // VoteSet::open reaches it only through the re-implemented node hash
    // (private in LACC), at every position and both child sides.
    for name in fixture_names() {
        let c = fixture(&name);
        let cert = c.certificate(1);
        for i in 0..c.commit.signatures.len() as u32 {
            let o = Opening::open(&c.chain_id, &cert, c.data(), i).unwrap();
            assert_eq!(o.path.len(), 2);
            assert!(o
                .verify(&c.chain_id, &cert, &c.header, &c.validators)
                .is_ok());
            // swapping the two path levels breaks it
            let mut x = o.clone();
            x.path.swap(0, 1);
            assert!(x
                .verify(&c.chain_id, &cert, &c.header, &c.validators)
                .is_err());
        }
    }
}

#[test]
fn an_absent_index_opens_to_proven_absence() {
    let c = fixture("h7");
    let absent = c
        .commit
        .signatures
        .iter()
        .position(|s| s.flag == BlockIdFlag::Absent)
        .expect("h7 has an absent entry") as u32;
    let cert = c.certificate(1);
    let o = Opening::open(&c.chain_id, &cert, c.data(), absent).unwrap();
    assert!(o.vote.is_none());
    assert_eq!(
        o.verify(&c.chain_id, &cert, &c.header, &c.validators),
        Ok(None)
    );
    // Claiming a vote there (another validator's vote moved in) fails.
    let donor = Opening::open(&c.chain_id, &cert, c.data(), (absent + 1) % 4).unwrap();
    let mut forged = o.clone();
    forged.vote = donor.vote.clone();
    assert!(forged
        .verify(&c.chain_id, &cert, &c.header, &c.validators)
        .is_err());
    // Claiming absence for a present vote fails.
    let mut hidden = donor.clone();
    hidden.vote = None;
    assert!(hidden
        .verify(&c.chain_id, &cert, &c.header, &c.validators)
        .is_err());
}

// ------------------------------------------------------------ (b)

#[test]
fn tampered_openings_fail() {
    let c = fixture("h7");
    let cert = c.certificate(1);
    let o = Opening::open(&c.chain_id, &cert, c.data(), 1).unwrap();
    let check = |x: &Opening, what: &str| {
        assert!(
            x.verify(&c.chain_id, &cert, &c.header, &c.validators)
                .is_err(),
            "{what} must fail"
        );
    };
    // changed path
    for k in 0..o.path.len() {
        let mut x = o.clone();
        x.path[k][0] ^= 1;
        check(&x, "flipped path digest");
    }
    let mut x = o.clone();
    x.path.pop();
    check(&x, "short path");
    let mut x = o.clone();
    x.path.push([0; 32]);
    check(&x, "long path");
    // changed vote fields
    let v = o.vote.clone().unwrap();
    let mutate = |f: &dyn Fn(&mut lattice_aggregation::dytallix::opening::OpenedVote), what| {
        let mut x = o.clone();
        f(x.vote.as_mut().unwrap());
        check(&x, what);
    };
    mutate(&|v| v.timestamp.nanos += 1, "timestamp");
    mutate(&|v| v.round += 1, "round");
    mutate(&|v| v.flag = BlockIdFlag::Nil, "flag to nil");
    mutate(&|v| v.signature[10] ^= 1, "signature");
    mutate(&|v| v.validator_address[0] ^= 1, "address");
    mutate(&|v| v.parts.as_mut().unwrap().total += 1, "part-set header");
    mutate(&|v| v.parts = None, "missing part-set header");
    assert!(v.parts.is_some());
    // wrong index: index 1's vote and path presented as index 0 or 3
    for wrong in [0, 3] {
        let mut x = o.clone();
        x.index = wrong;
        check(&x, "wrong index");
    }
    let mut x = o.clone();
    x.index = 4;
    check(&x, "index outside the set");
    // wrong key: another validator's key at position 1
    let mut vs = c.validators.clone();
    vs.validators.swap(0, 1);
    assert!(o.verify(&c.chain_id, &cert, &c.header, &vs).is_err());
    let mut vs = c.validators.clone();
    vs.validators[1].public_key = dev::keypair(&[9; 32]).1 .0.to_vec();
    vs.validators[1].address = address(&vs.validators[1].public_key);
    assert!(o.verify(&c.chain_id, &cert, &c.header, &vs).is_err());
    // a served address that is not the key's
    let mut vs = c.validators.clone();
    vs.validators[1].address[0] ^= 1;
    assert!(o.verify(&c.chain_id, &cert, &c.header, &vs).is_err());
    // wrong chain id, wrong header, wrong certificate digest
    assert!(o
        .verify("other-chain", &cert, &c.header, &c.validators)
        .is_err());
    let h3 = fixture("h3");
    assert!(o
        .verify(&c.chain_id, &cert, &h3.header, &c.validators)
        .is_err());
    let mut bad = cert.clone();
    bad.digest[0] ^= 1;
    assert!(o
        .verify(&c.chain_id, &bad, &c.header, &c.validators)
        .is_err());
}

#[test]
fn a_certificate_under_another_key_or_digest_is_refused() {
    let c = fixture("h3");
    let cert = c.certificate(1);
    let other = dev::keypair(&[1; 32]).1 .0.to_vec();
    assert!(verify_certificate(&c.chain_id, &cert, &other).is_err());
    let mut bad = cert.clone();
    bad.digest[0] ^= 1;
    assert!(verify_certificate(&c.chain_id, &bad, &committee_key()).is_err());
    // Opening refuses a certificate whose R is not this commit's.
    assert!(Opening::open(&c.chain_id, &bad, c.data(), 0).is_err());
}

#[test]
fn a_synthetic_nil_vote_opens_and_verifies() {
    let c = synth(
        5,
        0,
        &FOUR,
        &[Entry::Block, Entry::Nil, Entry::Block, Entry::Block],
        "a",
    );
    let cert = c.certificate(2);
    let o = Opening::open(&c.chain_id, &cert, c.data(), 1).unwrap();
    let v = o
        .verify(&c.chain_id, &cert, &c.header, &c.validators)
        .unwrap()
        .unwrap();
    assert_eq!(v.block_id, None);
    assert_eq!(o.vote.as_ref().unwrap().parts, None);
    let mut x = o.clone();
    x.vote.as_mut().unwrap().flag = BlockIdFlag::Commit;
    assert!(x
        .verify(&c.chain_id, &cert, &c.header, &c.validators)
        .is_err());
}

// ------------------------------------------------------------ (d)

fn names(found: &[lattice_aggregation::dytallix::opening::DoubleSign]) -> Vec<u32> {
    found.iter().map(|d| d.index).collect()
}

#[test]
fn an_injected_double_sign_names_exactly_the_double_signers() {
    let c = synth(9, 1, &FOUR, &[Entry::Block; 4], "a");
    let cert = c.certificate(3);
    let x = other_block("fork");
    let evidence = vec![
        precommit(&c, 1, 9, 1, Some(x.clone()), 0),
        precommit(&c, 3, 9, 1, Some(x.clone()), 0),
        // the same vote twice names validator 3 once
        precommit(&c, 3, 9, 1, Some(x.clone()), 7),
        // honest: validator 0 re-signs the certified block at another time
        precommit(&c, 0, 9, 1, Some(c.commit.block_id.clone()), 5),
    ];
    let found = double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &evidence).unwrap();
    assert_eq!(names(&found), vec![1, 3]);
    for d in &found {
        assert_eq!(
            d.validator_address,
            c.commit.signatures[d.index as usize].validator_address
        );
        assert_eq!(d.voting_power, 10);
        // the certified vote is in R and the conflicting one is for another block
        let certified = d
            .certified
            .verify(&c.chain_id, &cert, &c.header, &c.validators)
            .unwrap()
            .unwrap();
        assert_ne!(certified.block_id, d.conflicting.block_id);
        assert_eq!(certified.round, d.conflicting.round);
    }
    // no evidence, no one
    assert!(
        double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &[])
            .unwrap()
            .is_empty()
    );
}

#[test]
fn a_nil_vote_against_a_block_vote_is_a_double_sign() {
    // CometBFT DuplicateVoteEvidence: same height, round and type, different BlockID.
    let c = synth(
        9,
        0,
        &FOUR,
        &[Entry::Block, Entry::Nil, Entry::Block, Entry::Block],
        "a",
    );
    let cert = c.certificate(3);
    let evidence = vec![
        precommit(&c, 1, 9, 0, Some(c.commit.block_id.clone()), 1), // nil in R, block here
        precommit(&c, 2, 9, 0, None, 1),                            // block in R, nil here
        precommit(&c, 1, 9, 0, None, 2), // nil in R, nil again: not a conflict on its own
    ];
    let found = double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &evidence).unwrap();
    assert_eq!(names(&found), vec![1, 2]);
}

// ------------------------------------------------------------ (e)

#[test]
fn framed_evidence_names_no_one() {
    let c = synth(
        9,
        1,
        &[10, 10, 10, 10, 10],
        &[
            Entry::Block,
            Entry::Block,
            Entry::Block,
            Entry::Block,
            Entry::Absent,
        ],
        "a",
    );
    let cert = c.certificate(3);
    let x = Some(other_block("fork"));
    let mut bad_sig = precommit(&c, 1, 9, 1, x.clone(), 0);
    bad_sig.signature[20] ^= 1;
    // validator 2's vote, signed by validator 0's key
    let mut wrong_key = precommit(&c, 0, 9, 1, x.clone(), 0);
    wrong_key.validator_index = 2;
    wrong_key.validator_address = c.commit.signatures[2].validator_address.clone();
    let mut out_of_range = precommit(&c, 1, 9, 1, x.clone(), 0);
    out_of_range.validator_index = 9;
    let mut wrong_address = precommit(&c, 1, 9, 1, x.clone(), 0);
    wrong_address.validator_address = c.commit.signatures[2].validator_address.clone();
    let mut prevote = precommit(&c, 2, 9, 1, x.clone(), 0);
    prevote.msg_type = 1;
    prevote.signature = dev::sign(
        &dev::keypair(&val_seed(2)).0,
        &prevote.sign_bytes(&c.chain_id),
    )
    .to_vec();
    let framed = vec![
        bad_sig,
        wrong_key,
        out_of_range,
        wrong_address,
        prevote,
        // not in R: validator 4 is absent from the certified commit
        precommit(&c, 4, 9, 1, x.clone(), 0),
        // another height
        precommit(&c, 1, 10, 1, x.clone(), 0),
        // another round
        precommit(&c, 1, 9, 2, x.clone(), 0),
        precommit(&c, 1, 9, 0, x.clone(), 0),
        // same block as certified (a re-signed timestamp)
        precommit(&c, 3, 9, 1, Some(c.commit.block_id.clone()), 9),
    ];
    let found = double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &framed).unwrap();
    assert_eq!(names(&found), Vec::<u32>::new());
    // a real double-sign mixed in is still found, alone
    let mut mixed = framed.clone();
    mixed.push(precommit(&c, 2, 9, 1, x, 0));
    let found = double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &mixed).unwrap();
    assert_eq!(names(&found), vec![2]);
}

#[test]
fn accountability_refuses_a_certificate_that_does_not_match_the_chain() {
    let c = synth(9, 1, &FOUR, &[Entry::Block; 4], "a");
    let mut cert = c.certificate(3);
    let ev = [precommit(&c, 1, 9, 1, Some(other_block("x")), 0)];
    // a certificate under another committee key
    let other = dev::keypair(&[1; 32]).1 .0.to_vec();
    assert!(double_signers(&c.chain_id, &cert, &other, c.data(), &ev).is_err());
    // a certificate for another chain's R
    let d = synth(9, 1, &FOUR, &[Entry::Block; 4], "b");
    assert!(double_signers(&c.chain_id, &cert, &committee_key(), d.data(), &ev).is_err());
    // a tampered digest
    cert.digest[0] ^= 1;
    assert!(double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &ev).is_err());
}

// ------------------------------------------------------------ (f)

#[test]
fn a_conflict_names_the_validators_that_signed_both_blocks() {
    use Entry::*;
    let a = synth(9, 0, &FOUR, &[Block, Block, Block, Absent], "a");
    let b = synth(9, 0, &FOUR, &[Absent, Block, Block, Block], "b");
    let (ca, cb) = (a.certificate(4), b.certificate(4));
    assert_ne!(ca.block_hash, cb.block_hash);
    let report =
        conflict_signers(&a.chain_id, &ca, &cb, &committee_key(), a.data(), b.data()).unwrap();
    let signed: Vec<Vec<u8>> = report
        .signers
        .iter()
        .map(|s| s.validator_address.clone())
        .collect();
    assert_eq!(
        signed,
        vec![
            a.commit.signatures[1].validator_address.clone(),
            a.commit.signatures[2].validator_address.clone()
        ]
    );
    assert_eq!(report.heights, (9, 9));
    assert_eq!(report.rounds, (0, 0));
    assert_eq!(report.signed_both, report.signers);
    assert_eq!(report.total_power, 40);
    for s in &report.signers {
        assert!(s
            .first
            .verify(&a.chain_id, &ca, &a.header, &a.validators)
            .unwrap()
            .is_some());
        assert!(s
            .second
            .verify(&b.chain_id, &cb, &b.header, &b.validators)
            .unwrap()
            .is_some());
    }
    // a nil vote on one side is not a signature for that block: validator 0
    // signed block a and voted nil on block n
    let n = synth(9, 0, &FOUR, &[Nil, Block, Block, Block], "n");
    let cn = n.certificate(4);
    let report =
        conflict_signers(&a.chain_id, &ca, &cn, &committee_key(), a.data(), n.data()).unwrap();
    let named: Vec<&[u8]> = report
        .signers
        .iter()
        .map(|s| s.validator_address.as_slice())
        .collect();
    assert_eq!(
        named,
        vec![
            a.commit.signatures[1].validator_address.as_slice(),
            a.commit.signatures[2].validator_address.as_slice()
        ]
    );
}

#[test]
fn a_conflict_across_rounds_lists_but_names_no_validator() {
    // Precommitting block a in round 0 and block b in round 1 can be honest
    // (a lock change after a POL): listed in signed_both, never in signers.
    use Entry::*;
    let a = synth(9, 0, &FOUR, &[Block, Block, Block, Absent], "a");
    let b = synth(9, 1, &FOUR, &[Absent, Block, Block, Block], "b");
    let (ca, cb) = (a.certificate(4), b.certificate(4));
    let report =
        conflict_signers(&a.chain_id, &ca, &cb, &committee_key(), a.data(), b.data()).unwrap();
    assert_eq!(report.rounds, (0, 1));
    assert!(report.signers.is_empty());
    assert_eq!(report.signed_both.len(), 2);
}

#[test]
fn a_conflict_across_heights_names_no_validator() {
    use Entry::*;
    let a = synth(9, 0, &FOUR, &[Block; 4], "a");
    let b = synth(10, 0, &FOUR, &[Block; 4], "b");
    let (ca, cb) = (a.certificate(4), b.certificate(4));
    let report =
        conflict_signers(&a.chain_id, &ca, &cb, &committee_key(), a.data(), b.data()).unwrap();
    assert_eq!(report.heights, (9, 10));
    assert!(report.signers.is_empty());
    assert!(report.signed_both.is_empty());
}

#[test]
fn a_non_conflict_is_refused() {
    use Entry::*;
    let a = synth(9, 0, &FOUR, &[Block; 4], "a");
    let b = synth(9, 0, &FOUR, &[Block; 4], "b");
    let k = committee_key();
    let ca = a.certificate(4);
    // same block
    assert!(conflict_signers(&a.chain_id, &ca, &ca, &k, a.data(), a.data()).is_err());
    // different epochs
    let cb = b.certificate(5);
    assert!(conflict_signers(&a.chain_id, &ca, &cb, &k, a.data(), b.data()).is_err());
    // chain data that does not match the certificate
    let cb = b.certificate(4);
    assert!(conflict_signers(&a.chain_id, &ca, &cb, &k, a.data(), a.data()).is_err());
    // a forged second certificate
    let mut forged = cb.clone();
    forged.signature[5] ^= 1;
    assert!(conflict_signers(&a.chain_id, &ca, &forged, &k, a.data(), b.data()).is_err());
}

#[test]
fn the_conflict_payload_is_two_certificates() {
    let a = synth(9, 0, &FOUR, &[Entry::Block; 4], "a");
    let b = synth(9, 0, &FOUR, &[Entry::Block; 4], "b");
    let x = CertificateConflict {
        first: a.certificate(4),
        second: b.certificate(4),
    };
    let bytes = x.encode();
    assert_eq!(CONFLICT_BYTES, 6844);
    assert_eq!(bytes.len(), CONFLICT_BYTES);
    assert_eq!(&bytes[..CERTIFICATE_BYTES], &x.first.encode()[..]);
    assert_eq!(&bytes[CERTIFICATE_BYTES..], &x.second.encode()[..]);
    assert_eq!(CertificateConflict::decode(&bytes), Ok(x));
    assert!(CertificateConflict::decode(&bytes[1..]).is_err());
    let mut bad = bytes.clone();
    bad[CERTIFICATE_BYTES] = 2; // second certificate version
    assert!(CertificateConflict::decode(&bad).is_err());
}

#[test]
fn signed_vote_json_round_trips_in_cometbft_shape() {
    let c = synth(9, 1, &FOUR, &[Entry::Block; 4], "a");
    for v in [
        precommit(&c, 1, 9, 1, Some(other_block("x")), 3),
        precommit(&c, 2, 9, 1, None, 0),
    ] {
        let j = v.to_json();
        assert_eq!(j["type"], 2);
        assert_eq!(j["height"], "9");
        assert!(j["timestamp"].as_str().unwrap().ends_with('Z'));
        assert_eq!(SignedVote::from_json(&j).unwrap(), v);
    }
}

// ------------------------------------------------------------ CLI

fn cli(args: &[&str]) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_latagg-checkpoint"))
        .args(args)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let v = serde_json::from_str(stdout.trim()).unwrap_or_else(|_| {
        panic!(
            "{args:?}: not JSON: {stdout} / {}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code().unwrap(), v)
}

fn tmp(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("dytallix_opening")
        .join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn at(p: &Path) -> String {
    format!("@{}", p.display())
}

#[test]
fn cli_opens_and_verifies_fixture_votes() {
    let c = fixture("h7");
    let cert = c.certificate(1);
    let dir = tmp("cli_open");
    let [h, b, v] = c.write(&dir, "h7");
    // the certificate as the public query serves it
    let cert_path = dir.join("cert.json");
    std::fs::write(
        &cert_path,
        json!({"encoded_hex": hex_lower(&cert.encode())}).to_string(),
    )
    .unwrap();
    let pk = hex_lower(&committee_key());
    for i in 0..4 {
        let (code, opening) = cli(&[
            "dytallix-open",
            "--chain-id",
            &c.chain_id,
            "--certificate",
            &at(&cert_path),
            "--header",
            &at(&h),
            "--block",
            &at(&b),
            "--validators",
            &at(&v),
            "--index",
            &i.to_string(),
        ]);
        assert_eq!(code, 0);
        let op = dir.join(format!("opening{i}.json"));
        std::fs::write(&op, opening.to_string()).unwrap();
        let (code, res) = cli(&[
            "dytallix-verify-opening",
            "--chain-id",
            &c.chain_id,
            "--certificate",
            &at(&cert_path),
            "--public-key",
            &pk,
            "--header",
            &at(&h),
            "--validators",
            &at(&v),
            "--opening",
            &at(&op),
        ]);
        assert_eq!(code, 0, "{res}");
        assert_eq!(res["valid"], true);
        assert_eq!(res["index"], i);
        assert_eq!(
            res["voted"],
            c.commit.signatures[i as usize].flag != BlockIdFlag::Absent
        );
    }
    // tampered opening: exit 1, valid false
    let mut o: Value =
        serde_json::from_str(&std::fs::read_to_string(dir.join("opening0.json")).unwrap()).unwrap();
    o["index"] = json!(1);
    let op = dir.join("tampered.json");
    std::fs::write(&op, o.to_string()).unwrap();
    let (code, res) = cli(&[
        "dytallix-verify-opening",
        "--chain-id",
        &c.chain_id,
        "--certificate",
        &at(&cert_path),
        "--public-key",
        &pk,
        "--header",
        &at(&h),
        "--validators",
        &at(&v),
        "--opening",
        &at(&op),
    ]);
    assert_eq!(code, 1);
    assert_eq!(res["valid"], false);
    // wrong committee key: exit 1
    let (code, res) = cli(&[
        "dytallix-verify-opening",
        "--chain-id",
        &c.chain_id,
        "--certificate",
        &at(&cert_path),
        "--public-key",
        &hex_lower(&dev::keypair(&[1; 32]).1 .0),
        "--header",
        &at(&h),
        "--validators",
        &at(&v),
        "--opening",
        &at(&dir.join("opening0.json")),
    ]);
    assert_eq!(code, 1);
    assert_eq!(res["valid"], false);
}

#[test]
fn cli_accountability_names_double_signers_and_conflict_signers() {
    use Entry::*;
    let a = synth(9, 0, &FOUR, &[Block, Block, Block, Absent], "a");
    let b = synth(9, 0, &FOUR, &[Absent, Block, Block, Block], "b");
    let (ca, cb) = (a.certificate(4), b.certificate(4));
    let dir = tmp("cli_accountability");
    let [ha, ba, va] = a.write(&dir, "a");
    let [hb, bb, vb] = b.write(&dir, "b");
    let pk = hex_lower(&committee_key());
    // double-sign mode
    let votes = dir.join("votes.json");
    let ev = [
        precommit(&a, 0, 9, 0, Some(other_block("x")), 0),
        precommit(&a, 3, 9, 0, Some(other_block("x")), 0), // absent from R: framed
    ];
    std::fs::write(
        &votes,
        Value::Array(ev.iter().map(SignedVote::to_json).collect()).to_string(),
    )
    .unwrap();
    let (code, res) = cli(&[
        "dytallix-accountability",
        "--chain-id",
        &a.chain_id,
        "--certificate",
        &hex_lower(&ca.encode()),
        "--public-key",
        &pk,
        "--header",
        &at(&ha),
        "--block",
        &at(&ba),
        "--validators",
        &at(&va),
        "--votes",
        &at(&votes),
    ]);
    assert_eq!(code, 0, "{res}");
    assert_eq!(res["double_signers"], json!([0]));
    // conflict mode, from the 6,844 B conflict payload
    let conflict = CertificateConflict {
        first: ca.clone(),
        second: cb.clone(),
    };
    let cpath = dir.join("conflict.bin");
    std::fs::write(&cpath, conflict.encode()).unwrap();
    let (code, res) = cli(&[
        "dytallix-accountability",
        "--chain-id",
        &a.chain_id,
        "--conflict",
        &at(&cpath),
        "--public-key",
        &pk,
        "--header-a",
        &at(&ha),
        "--block-a",
        &at(&ba),
        "--validators-a",
        &at(&va),
        "--header-b",
        &at(&hb),
        "--block-b",
        &at(&bb),
        "--validators-b",
        &at(&vb),
    ]);
    assert_eq!(code, 0, "{res}");
    let want: Vec<Value> = [1, 2]
        .iter()
        .map(|&i| json!(hex_lower(&a.commit.signatures[i].validator_address)))
        .collect();
    assert_eq!(res["signers"], Value::Array(want.clone()));
    assert_eq!(res["signed_both"], Value::Array(want));
    assert_eq!(res["same_height"], true);
    assert_eq!(res["more_than_a_third"], true);
    // a certificate pair that is not a conflict: exit 1
    let not = CertificateConflict {
        first: ca.clone(),
        second: ca,
    };
    std::fs::write(&cpath, not.encode()).unwrap();
    let (code, res) = cli(&[
        "dytallix-accountability",
        "--chain-id",
        &a.chain_id,
        "--conflict",
        &at(&cpath),
        "--public-key",
        &pk,
        "--header-a",
        &at(&ha),
        "--block-a",
        &at(&ba),
        "--validators-a",
        &at(&va),
        "--header-b",
        &at(&ha),
        "--block-b",
        &at(&ba),
        "--validators-b",
        &at(&va),
    ]);
    assert_eq!(code, 1);
    assert!(res["error"].is_string());
}

// ------------------------------------------------------------ (g) Go cross-check

/// Build `integrations/dytallix/votecheck` once. A missing `go` or a missing
/// fork checkout (the go.mod `replace` target) fails the test unless
/// DYTALLIX_SKIP_GO=1 opts out, which prints SKIPPED (P2-R27: never pass
/// silently). DYTALLIX_REPO names another Dytallix checkout; the build then
/// uses a copy of go.mod (and go.sum) whose replace points into it.
fn votecheck() -> Option<PathBuf> {
    static BIN: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    BIN.get_or_init(|| {
        if std::env::var("DYTALLIX_SKIP_GO").as_deref() == Ok("1") {
            eprintln!("SKIPPED: Go votecheck cross-check (DYTALLIX_SKIP_GO=1)");
            return None;
        }
        let src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("integrations/dytallix/votecheck");
        if Command::new("go").arg("version").output().is_err() {
            panic!("go not found: install Go or set DYTALLIX_SKIP_GO=1 to skip the votecheck cross-check");
        }
        let go_mod = std::fs::read_to_string(src.join("go.mod")).unwrap();
        let fork = go_mod
            .lines()
            .find_map(|l| l.strip_prefix("replace github.com/cometbft/cometbft => "))
            .expect("votecheck go.mod replaces cometbft");
        let out_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
        let (fork, modfile) = match std::env::var_os("DYTALLIX_REPO") {
            Some(repo) => {
                let repo = PathBuf::from(repo);
                assert!(repo.is_absolute(), "DYTALLIX_REPO must be an absolute path (go resolves a relative replace from the votecheck directory)");
                let fork = repo.join("node/consensus/cometbft/upstream");
                let modfile = out_dir.join("votecheck-go.mod");
                let replace = format!("replace github.com/cometbft/cometbft => {}", fork.display());
                let text: String = go_mod
                    .lines()
                    .map(|l| if l.starts_with("replace github.com/cometbft/cometbft => ") { replace.as_str() } else { l })
                    .collect::<Vec<_>>()
                    .join("\n");
                std::fs::write(&modfile, text + "\n").unwrap();
                std::fs::copy(src.join("go.sum"), out_dir.join("votecheck-go.sum")).unwrap();
                (fork, Some(modfile))
            }
            None => (src.join(fork.trim()), None),
        };
        assert!(
            fork.join("go.mod").is_file(),
            "the Dytallix CometBFT fork is not at {} (votecheck go.mod replace target); \
             check it out there, set DYTALLIX_REPO, or set DYTALLIX_SKIP_GO=1",
            fork.display()
        );
        let out = out_dir.join("votecheck-bin");
        let mut build = Command::new("go");
        build.arg("build");
        if let Some(modfile) = &modfile {
            build.arg(format!("-modfile={}", modfile.display()));
        }
        let st = build
            .arg("-o")
            .arg(&out)
            .arg(".")
            .current_dir(&src)
            .status()
            .unwrap();
        assert!(st.success(), "go build of votecheck failed");
        Some(out)
    })
    .clone()
}

fn go_check(bin: &Path, files: &[PathBuf; 3]) -> Value {
    let out = Command::new(bin)
        .arg("-header")
        .arg(&files[0])
        .arg("-block")
        .arg(&files[1])
        .arg("-validators")
        .arg(&files[2])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "votecheck: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}

fn assert_go_matches_rust(c: &Chain, g: &Value, what: &str) {
    assert_eq!(g["chain_id"], c.chain_id, "{what}");
    assert_eq!(g["height"], c.commit.height, "{what}");
    assert_eq!(g["round"], c.commit.round, "{what}");
    assert_eq!(g["header_hash"], hex_lower(&c.header.hash()), "{what}");
    assert_eq!(
        g["next_header_hash"],
        hex_lower(&c.commit.next_header.hash()),
        "{what}"
    );
    assert_eq!(
        g["validators_hash"],
        hex_lower(&c.validators.hash()),
        "{what}"
    );
    assert_eq!(g["last_commit_hash"], hex_lower(&c.commit.hash()), "{what}");
    for (i, s) in c.commit.signatures.iter().enumerate() {
        let leaf = Sha256::digest([&[0u8][..], &s.proto_bytes()].concat());
        assert_eq!(
            g["commit_sig_leaf_hashes"][i],
            hex_lower(&leaf),
            "{what} #{i}"
        );
        match c.commit.sign_bytes(&c.chain_id, i) {
            None => assert!(g["sign_bytes"][i].is_null(), "{what} #{i}"),
            Some(sb) => assert_eq!(g["sign_bytes"][i], hex_lower(&sb), "{what} #{i}"),
        }
        // the address checks certificate_for makes, computed by the fork
        let v = &c.validators.validators[i];
        let key_ok = v.address[..] == Sha256::digest(&v.public_key)[..20];
        assert_eq!(g["address_matches_key"][i], json!(key_ok), "{what} #{i}");
        let named = if s.flag == BlockIdFlag::Absent {
            Value::Null
        } else {
            json!(s.validator_address == v.address)
        };
        assert_eq!(g["commit_address_matches"][i], named, "{what} #{i}");
    }
}

#[test]
fn go_votecheck_agrees_with_rust_on_every_fixture() {
    let Some(bin) = votecheck() else { return };
    let dir = fixture_dir();
    for name in fixture_names() {
        let c = fixture(&name);
        let files = ["header", "block", "validators"].map(|k| dir.join(format!("{name}-{k}.json")));
        let g = go_check(&bin, &files);
        assert_go_matches_rust(&c, &g, &name);
        // and the fork verifies every present signature
        for (i, s) in c.commit.signatures.iter().enumerate() {
            let want = if s.flag == BlockIdFlag::Absent {
                Value::Null
            } else {
                json!(true)
            };
            assert_eq!(g["signature_valid"][i], want, "{name} #{i}");
        }
    }
}

#[test]
fn go_votecheck_agrees_on_synthetic_nil_and_absent_entries() {
    let Some(bin) = votecheck() else { return };
    use Entry::*;
    let c = synth(
        12,
        2,
        &[7, 11, 13, 17, 19],
        &[Block, Nil, Absent, Block, Block],
        "g",
    );
    let files = c.write(&tmp("go_synth"), "s");
    let g = go_check(&bin, &files);
    assert_go_matches_rust(&c, &g, "synthetic");
    assert_eq!(g["signature_valid"], json!([true, true, null, true, true]));
}

#[test]
fn go_votecheck_and_rust_both_catch_an_address_not_hashed_from_its_key() {
    let Some(bin) = votecheck() else { return };
    use Entry::*;
    let mut c = synth(12, 2, &[7, 11, 13], &[Block, Block, Block], "g");
    let good = hex_upper(&c.validators.validators[1].address);
    let mut bad = c.validators.validators[1].address.clone();
    bad[0] ^= 1;
    assert_eq!(c.json[2].matches(good.as_str()).count(), 1);
    c.json[2] = c.json[2].replace(good.as_str(), &hex_upper(&bad));
    c.validators = parse_validators(&c.json[2]).expect("parses");
    assert_eq!(c.validators.validators[1].address, bad);
    let g = go_check(&bin, &c.write(&tmp("go_addr"), "a"));
    assert_eq!(g["address_matches_key"], json!([true, false, true]));
    assert_eq!(g["commit_address_matches"], json!([true, false, true]));
    assert_go_matches_rust(&c, &g, "altered address");
    let refused = certificate_for(
        &c.chain_id,
        1,
        c.header.height,
        &c.block_hash(),
        &c.header,
        &c.commit,
        &c.validators,
        None,
    );
    assert!(
        matches!(refused, Err(VoteRootError::Address(1))),
        "{refused:?}"
    );
}

// ------------------------------------------------- evidence BlockID shape

/// BlockIDs that CometBFT `Vote.ValidateBasic` rejects: neither zero nor complete.
fn incomplete_block_ids() -> Vec<BlockId> {
    let full = other_block("fork");
    let mut short_hash = full.clone();
    short_hash.hash.truncate(31);
    let mut empty_hash = full.clone();
    empty_hash.hash.clear();
    let mut zero_total = full.clone();
    zero_total.parts.total = 0;
    let mut short_parts = full.clone();
    short_parts.parts.hash.truncate(31);
    let mut no_parts = full.clone();
    no_parts.parts = PartSetHeader {
        total: 0,
        hash: Vec::new(),
    };
    let mut parts_only = full;
    parts_only.hash.clear();
    parts_only.parts.hash.clear();
    vec![
        short_hash,
        empty_hash,
        zero_total,
        short_parts,
        no_parts,
        parts_only,
    ]
}

#[test]
fn evidence_json_with_an_incomplete_block_id_is_refused() {
    let c = synth(9, 1, &FOUR, &[Entry::Block; 4], "a");
    for id in incomplete_block_ids() {
        let j = precommit(&c, 1, 9, 1, Some(id.clone()), 0).to_json();
        assert!(
            SignedVote::from_json(&j).is_err(),
            "accepted incomplete block id {id:?}"
        );
    }
    // zero (nil) and complete still parse
    for id in [None, Some(other_block("fork"))] {
        let v = precommit(&c, 1, 9, 1, id, 0);
        assert_eq!(SignedVote::from_json(&v.to_json()).unwrap(), v);
    }
}

#[test]
fn evidence_with_an_incomplete_block_id_names_no_one() {
    let c = synth(9, 1, &FOUR, &[Entry::Block; 4], "a");
    let cert = c.certificate(3);
    // validly signed, but CometBFT would reject each vote in ValidateBasic
    let mut evidence: Vec<SignedVote> = incomplete_block_ids()
        .into_iter()
        .map(|id| precommit(&c, 1, 9, 1, Some(id), 0))
        .collect();
    // a zero BlockID carried as Some is nil spelled wrongly: not evidence either
    evidence.push(precommit(
        &c,
        2,
        9,
        1,
        Some(BlockId {
            hash: Vec::new(),
            parts: PartSetHeader {
                total: 0,
                hash: Vec::new(),
            },
        }),
        0,
    ));
    let found = double_signers(&c.chain_id, &cert, &committee_key(), c.data(), &evidence).unwrap();
    assert_eq!(names(&found), Vec::<u32>::new());
}
