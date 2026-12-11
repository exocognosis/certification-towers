//! The tower vote root R over Dytallix `LastCommit(h+1)` (Plan 2, Task 2).
//!
//! Fixtures in `tests/fixtures/dytallix/commits/` are raw JSON-RPC bodies served
//! by a 4-validator Dytallix chain (`integrations/dytallix/capture/`):
//! `h<H>-header.json` is `block?height=H`, `h<H>-block.json` is
//! `block?height=H+1`, `h<H>-validators.json` is `validators?height=H`. The h7
//! commit has one absent signature.
#![cfg(feature = "dytallix")]

use std::path::PathBuf;

use lattice_aggregation::checkpoint::{vote_leaf, VoteSet};
use lattice_aggregation::dytallix::verify;
use lattice_aggregation::dytallix::vote_root::{
    canonical_vote_sign_bytes, certificate_for, leaf_bytes, merkle_root, parse_block, parse_header,
    parse_validators, BlockId, BlockIdFlag, Commit, CommitSig, Header, PartSetHeader, Timestamp,
    ValidatorSet, VoteRootError, LEAF_TAG, PRECOMMIT, ZERO_TIME,
};
use lattice_aggregation::dytallix::wire::CheckpointCertificate;
use serde_json::Value;

#[derive(Clone)]
struct Fixture {
    name: String,
    header: Header,
    commit: Commit,
    validators: ValidatorSet,
    /// `result.block_id.hash` of block h and of block h+1, as served.
    served_ids: (Vec<u8>, Vec<u8>),
}

fn served_id(json: &str) -> Vec<u8> {
    let v: Value = serde_json::from_str(json).unwrap();
    unhex(v["result"]["block_id"]["hash"].as_str().unwrap())
}

fn fixtures() -> Vec<Fixture> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/dytallix/commits");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("fixture dir")
        .filter_map(|e| {
            let name = e.ok()?.file_name().into_string().ok()?;
            name.strip_suffix("-block.json").map(str::to_owned)
        })
        .collect();
    names.sort();
    assert!(names.len() >= 3, "expected at least 3 captured commits");
    names
        .into_iter()
        .map(|name| {
            let read = |kind: &str| {
                std::fs::read_to_string(dir.join(format!("{name}-{kind}.json"))).unwrap()
            };
            let (header, block, vals) = (read("header"), read("block"), read("validators"));
            Fixture {
                header: parse_header(&header).expect("header parses"),
                commit: parse_block(&block).expect("block parses"),
                validators: parse_validators(&vals).expect("validators parse"),
                served_ids: (served_id(&header), served_id(&block)),
                name,
            }
        })
        .collect()
}

/// The vote set of an unchecked commit, from the public leaf and sign-bytes
/// builders (`vote_set` itself is crate-private, P2-R15).
fn unchecked_set(chain_id: &str, commit: &Commit) -> VoteSet {
    let votes = (0..commit.signatures.len())
        .filter_map(|i| {
            let sb = commit.sign_bytes(chain_id, i)?;
            Some((i as u32, leaf_bytes(&commit.signatures[i], &sb)?))
        })
        .collect();
    VoteSet {
        size: commit.signatures.len() as u32,
        votes,
    }
}

fn root(chain_id: &str, commit: &Commit) -> [u8; 32] {
    unchecked_set(chain_id, commit).root().unwrap()
}

fn cert(f: &Fixture) -> Result<(Vec<u8>, [u8; 32], VoteSet), VoteRootError> {
    let c = &f.commit;
    certificate_for(
        &c.chain_id,
        7,
        c.height,
        &block_hash(c),
        &f.header,
        c,
        &f.validators,
        None,
    )
}

/// Make every served hash consistent again after a test edit: validators
/// hash and header hash, block IDs, and last_commit_hash. Isolates the check
/// a test aims at from the hash bindings.
fn reseal(f: &mut Fixture) {
    f.header.validators_hash = f.validators.hash().to_vec();
    f.header.next_validators_hash = f.header.validators_hash.clone();
    let hash = f.header.hash().to_vec();
    f.commit.block_id.hash = hash.clone();
    f.commit.next_header.last_block_id.hash = hash;
    f.commit.next_header.last_commit_hash = f.commit.hash().to_vec();
}

fn block_hash(c: &Commit) -> [u8; 32] {
    c.block_id.hash.as_slice().try_into().expect("32-byte hash")
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

// ------------------------------------------------------------- sign bytes

/// Upstream CometBFT `TestVoteSignBytesTestVectors` cases 0, 1, 2, 3 and 4
/// (`types/vote_test.go`): zero vote, precommit/prevote with height and round,
/// typeless, and a non-empty chain id. Go's zero time is 0001-01-01T00:00:00Z.
#[test]
fn sign_bytes_match_upstream_vectors() {
    let zero = Timestamp {
        seconds: -62_135_596_800,
        nanos: 0,
    };
    let ts = [
        0x2a, 0xb, 0x8, 0x80, 0x92, 0xb8, 0xc3, 0x98, 0xfe, 0xff, 0xff, 0xff, 0x1,
    ];
    let hr = [0x11, 1, 0, 0, 0, 0, 0, 0, 0, 0x19, 1, 0, 0, 0, 0, 0, 0, 0];
    let cat = |parts: &[&[u8]]| parts.concat();

    assert_eq!(
        canonical_vote_sign_bytes(0, "", 0, 0, None, zero),
        cat(&[&[0xd], &ts])
    );
    assert_eq!(
        canonical_vote_sign_bytes(PRECOMMIT, "", 1, 1, None, zero),
        cat(&[&[0x21, 0x8, 0x2], &hr, &ts])
    );
    assert_eq!(
        canonical_vote_sign_bytes(1, "", 1, 1, None, zero),
        cat(&[&[0x21, 0x8, 0x1], &hr, &ts])
    );
    assert_eq!(
        canonical_vote_sign_bytes(0, "", 1, 1, None, zero),
        cat(&[&[0x1f], &hr, &ts])
    );
    assert_eq!(
        canonical_vote_sign_bytes(0, "test_chain_id", 1, 1, None, zero),
        cat(&[&[0x2e], &hr, &ts, &[0x32, 0xd], b"test_chain_id"])
    );
}

/// The block ID field: hash, then the non-nullable part-set header.
#[test]
fn sign_bytes_block_id_layout() {
    let id = BlockId {
        hash: vec![0xaa; 32],
        parts: PartSetHeader {
            total: 1,
            hash: vec![0xbb; 32],
        },
    };
    let ts = Timestamp {
        seconds: 1,
        nanos: 2,
    };
    let got = canonical_vote_sign_bytes(PRECOMMIT, "c", 5, 0, Some(&id), ts);
    let mut body = vec![0x08, 0x02, 0x11, 5, 0, 0, 0, 0, 0, 0, 0];
    body.extend([0x22, 72, 0x0a, 32]);
    body.extend([0xaa; 32]);
    body.extend([0x12, 36, 0x08, 1, 0x12, 32]);
    body.extend([0xbb; 32]);
    body.extend([0x2a, 4, 0x08, 1, 0x10, 2]);
    body.extend([0x32, 1, b'c']);
    let mut want = vec![body.len() as u8];
    want.extend(body);
    assert_eq!(got, want);
}

/// Sign bytes recomputed from commit fields and the chain id verify every
/// present signature in every fixture under the validator's ML-DSA-65 key.
#[test]
fn recomputed_sign_bytes_verify_every_present_signature() {
    let mut checked = 0;
    for f in fixtures() {
        for (i, sig) in f.commit.signatures.iter().enumerate() {
            let Some(bytes) = f.commit.sign_bytes(&f.commit.chain_id, i) else {
                assert_eq!(sig.flag, BlockIdFlag::Absent, "{} #{i}", f.name);
                continue;
            };
            let key = &f.validators.validators[i].public_key;
            assert!(verify(key, &bytes, &sig.signature), "{} #{i}", f.name);
            let mut wrong = bytes.clone();
            *wrong.last_mut().unwrap() ^= 1;
            assert!(!verify(key, &wrong, &sig.signature), "{} #{i}", f.name);
            checked += 1;
        }
    }
    assert!(checked >= 11, "checked {checked}");
}

// ------------------------------------------------------------- leaves

/// The leaf bytes, concatenated by hand.
#[test]
fn leaf_golden_bytes() {
    assert_eq!(LEAF_TAG, b"dytallix/tower-vote-leaf/v1");
    let sig = CommitSig {
        flag: BlockIdFlag::Commit,
        validator_address: (1..=20).collect(),
        timestamp: Timestamp {
            seconds: 0x0102_0304_0506_0708,
            nanos: 0x0a0b_0c0d,
        },
        signature: vec![0xee; 3],
    };
    let sign_bytes = [0x51, 0x52];
    let mut want = b"dytallix/tower-vote-leaf/v1".to_vec();
    want.push(2);
    want.extend(1..=20u8);
    want.extend([1, 2, 3, 4, 5, 6, 7, 8, 0x0a, 0x0b, 0x0c, 0x0d]);
    want.extend([0, 0, 0, 2, 0x51, 0x52]);
    want.extend([0, 0, 0, 3, 0xee, 0xee, 0xee]);
    assert_eq!(leaf_bytes(&sig, &sign_bytes).unwrap(), want);

    let absent = CommitSig {
        flag: BlockIdFlag::Absent,
        validator_address: vec![],
        timestamp: Timestamp {
            seconds: -62_135_596_800,
            nanos: 0,
        },
        signature: vec![],
    };
    assert_eq!(leaf_bytes(&absent, &[]), None);
}

/// R equals a VoteSet built here from hand-built leaves; absent entries are
/// the existing absent leaf.
#[test]
fn root_over_fixtures() {
    let mut saw_absent = false;
    for f in fixtures() {
        let c = &f.commit;
        let (_, r, set) = cert(&f).unwrap_or_else(|e| panic!("{}: {e}", f.name));
        let mut votes = std::collections::BTreeMap::new();
        for (i, sig) in c.signatures.iter().enumerate() {
            if sig.flag == BlockIdFlag::Absent {
                saw_absent = true;
                assert!(!set.votes.contains_key(&(i as u32)));
                continue;
            }
            let id = (sig.flag == BlockIdFlag::Commit).then_some(&c.block_id);
            let sb = canonical_vote_sign_bytes(
                PRECOMMIT,
                &c.chain_id,
                c.height as i64,
                c.round as i64,
                id,
                sig.timestamp,
            );
            let mut leaf = LEAF_TAG.to_vec();
            leaf.push(sig.flag as u8);
            leaf.extend(&sig.validator_address);
            leaf.extend((sig.timestamp.seconds as u64).to_be_bytes());
            leaf.extend((sig.timestamp.nanos as u32).to_be_bytes());
            leaf.extend((sb.len() as u32).to_be_bytes());
            leaf.extend(&sb);
            leaf.extend((sig.signature.len() as u32).to_be_bytes());
            leaf.extend(&sig.signature);
            votes.insert(i as u32, leaf);
        }
        let want = VoteSet {
            size: c.signatures.len() as u32,
            votes,
        };
        assert_eq!(set, want, "{}", f.name);
        assert_eq!(r, want.root().unwrap(), "{}", f.name);
        assert_eq!(set.size, 4);
    }
    assert!(saw_absent, "no fixture has an absent signature");
}

/// The absent position opens to the absent marker, whose leaf is
/// `vote_leaf(i, None)`.
#[test]
fn absent_entry_opens_to_absent_leaf() {
    let f = fixtures().into_iter().find(|f| f.name == "h7").unwrap();
    let (_, r, set) = cert(&f).unwrap();
    let i = f
        .commit
        .signatures
        .iter()
        .position(|s| s.flag == BlockIdFlag::Absent)
        .unwrap() as u32;
    let opening = set.open(i).unwrap();
    assert_eq!(opening.vote, None);
    let mut node = vote_leaf(i, None);
    let mut pos = i;
    for sibling in &opening.path {
        let mut h = vec![0x01]; // node domain
        if pos.is_multiple_of(2) {
            h.extend_from_slice(&node);
            h.extend_from_slice(sibling);
        } else {
            h.extend_from_slice(sibling);
            h.extend_from_slice(&node);
        }
        node = sha3(&h);
        pos /= 2;
    }
    assert_eq!(node, r);
}

fn sha3(bytes: &[u8]) -> [u8; 32] {
    use sha3::{Digest, Sha3_256};
    Sha3_256::digest(bytes).into()
}

/// Nil votes are present leaves carrying flag 3, signed over a CanonicalVote
/// with no block ID.
#[test]
fn nil_vote_is_present_with_its_flag() {
    let f = fixtures().into_iter().next().unwrap();
    let mut c = f.commit.clone();
    c.signatures[0].flag = BlockIdFlag::Nil;
    let set = unchecked_set(&c.chain_id, &c);
    let leaf = set.votes.get(&0).expect("nil vote is present");
    assert_eq!(leaf[LEAF_TAG.len()], 3);
    let sb = c.sign_bytes(&c.chain_id, 0).unwrap();
    let ts = c.signatures[0].timestamp;
    assert_eq!(
        sb,
        canonical_vote_sign_bytes(
            PRECOMMIT,
            &c.chain_id,
            c.height as i64,
            c.round as i64,
            None,
            ts
        )
    );
    assert!(
        !sb.windows(2).any(|w| w == [0x22, 72]),
        "nil carries no block id"
    );
    assert_ne!(set.root().unwrap(), root(&f.commit.chain_id, &f.commit));
}

/// R over each captured commit, pinned: any change to parsing, sign bytes,
/// leaf layout or tree breaks this.
#[test]
fn roots_are_pinned() {
    let pinned = [
        (
            "h3",
            "94400a84f3afe47531eb9e37d4df6943ec3bfd586198bf7ad7824b41358ac76a",
        ),
        (
            "h4",
            "376a093aae35d40fc2f80d8fb0584075c2da20da88194842262e482364d36a45",
        ),
        (
            "h7",
            "9008d8a6277ddc71a704ee32d5dedbd068f38399337c9b65b6df452fa66233d0",
        ),
    ];
    let all = fixtures();
    assert_eq!(all.len(), pinned.len());
    for (f, (name, hex)) in all.iter().zip(pinned) {
        assert_eq!(f.name, name);
        assert_eq!(cert(f).unwrap().1.to_vec(), unhex(hex), "{name}");
    }
}

#[test]
fn root_is_deterministic() {
    for f in fixtures() {
        let a = cert(&f).unwrap();
        let again = fixtures().into_iter().find(|g| g.name == f.name).unwrap();
        let b = cert(&again).unwrap();
        assert_eq!(a.0, b.0);
        assert_eq!(a.1, b.1);
        assert_eq!(a.2, b.2);
    }
}

/// Changing any one field of any entry, or any commit field the sign bytes
/// cover, changes R.
#[test]
fn any_single_field_change_changes_root() {
    for f in fixtures() {
        let c = &f.commit;
        let base = root(&c.chain_id, c);
        let mut variants: Vec<(String, Commit, String)> = Vec::new();
        let mut push = |what: String, m: &dyn Fn(&mut Commit, &mut String)| {
            let mut c2 = c.clone();
            let mut chain = c.chain_id.clone();
            m(&mut c2, &mut chain);
            variants.push((what, c2, chain));
        };
        for i in 0..c.signatures.len() {
            if c.signatures[i].flag == BlockIdFlag::Absent {
                continue;
            }
            push(format!("#{i} flag commit->nil"), &|c, _| {
                c.signatures[i].flag = BlockIdFlag::Nil
            });
            push(format!("#{i} absent"), &|c, _| {
                c.signatures[i].flag = BlockIdFlag::Absent
            });
            push(format!("#{i} address"), &|c, _| {
                c.signatures[i].validator_address[19] ^= 1
            });
            push(format!("#{i} seconds"), &|c, _| {
                c.signatures[i].timestamp.seconds += 1
            });
            push(format!("#{i} nanos"), &|c, _| {
                c.signatures[i].timestamp.nanos ^= 1
            });
            push(format!("#{i} signature first"), &|c, _| {
                c.signatures[i].signature[0] ^= 1
            });
            push(format!("#{i} signature last"), &|c, _| {
                *c.signatures[i].signature.last_mut().unwrap() ^= 1
            });
        }
        push("height".into(), &|c, _| c.height += 1);
        push("round".into(), &|c, _| c.round += 1);
        push("block hash".into(), &|c, _| c.block_id.hash[0] ^= 1);
        push("parts total".into(), &|c, _| c.block_id.parts.total += 1);
        push("parts hash".into(), &|c, _| c.block_id.parts.hash[0] ^= 1);
        push("chain id".into(), &|_, chain| chain.push('x'));
        assert!(variants.len() >= 6 * 3 + 6);
        for (what, c2, chain) in &variants {
            assert_ne!(root(chain, c2), base, "{}: {what}", f.name);
        }
    }
}

// ------------------------------------------------------------- certificate

#[test]
fn certificate_message_binds_r() {
    for f in fixtures() {
        let c = &f.commit;
        let (message, r, set) = cert(&f).unwrap();
        assert_eq!(r, set.root().unwrap());
        let want = CheckpointCertificate {
            version: 1,
            epoch: 7,
            height: c.height,
            block_hash: block_hash(c),
            digest: r,
            key_id: [0; 32],
            signature: vec![],
        }
        .message(&c.chain_id)
        .unwrap();
        assert_eq!(message, want);
    }
}

#[test]
fn parse_reads_the_served_fields() {
    let f = fixtures().into_iter().find(|f| f.name == "h7").unwrap();
    assert_eq!(f.commit.chain_id, "tower-e2e-local");
    assert_eq!(f.commit.height, 7);
    assert_eq!(f.commit.round, 1); // round 1: exercises the sfixed64 round field
    assert_eq!(
        f.commit.block_id.hash,
        unhex("D717C272A481E389157499A838CC3797812AC52C086C2F43F53F16EF5F2002A9")
    );
    assert_eq!(f.commit.block_id.parts.total, 1);
    assert_eq!(f.validators.height, 7);
    assert_eq!(f.validators.validators.len(), 4);
    for v in &f.validators.validators {
        assert_eq!(v.public_key.len(), 1952);
        assert_eq!(v.voting_power, 100);
    }
    let flags: Vec<_> = f.commit.signatures.iter().map(|s| s.flag).collect();
    assert_eq!(
        flags,
        [
            BlockIdFlag::Commit,
            BlockIdFlag::Commit,
            BlockIdFlag::Absent,
            BlockIdFlag::Commit
        ]
    );
}

#[test]
fn timestamps_parse_rfc3339_nano() {
    use lattice_aggregation::dytallix::vote_root::parse_timestamp;
    assert_eq!(
        parse_timestamp("1970-01-01T00:00:01.5Z"),
        Ok(Timestamp {
            seconds: 1,
            nanos: 500_000_000
        })
    );
    assert_eq!(
        parse_timestamp("0001-01-01T00:00:00Z"),
        Ok(Timestamp {
            seconds: -62_135_596_800,
            nanos: 0
        })
    );
    assert_eq!(
        parse_timestamp("2026-11-07T21:03:50.123456789Z"),
        Ok(Timestamp {
            seconds: 1_794_085_430,
            nanos: 123_456_789
        })
    );
    for bad in [
        "2026-11-07T21:03:50+00:00",
        "2026-11-07T21:03:50.Z",
        "2026-11-07T21:03:50.1234567890Z",
        "2026-13-07T21:03:50Z",
        "2026-11-07 21:03:50Z",
    ] {
        assert!(parse_timestamp(bad).is_err(), "{bad}");
    }
}

// ------------------------------------------------------------- chain bindings

/// CometBFT simple Merkle: empty, one leaf, and the 2^k split for 3 leaves.
#[test]
fn merkle_root_matches_cometbft() {
    use sha2::{Digest, Sha256};
    let sha = |parts: &[&[u8]]| -> [u8; 32] { Sha256::digest(parts.concat()).into() };
    assert_eq!(merkle_root(&[]), sha(&[]));
    assert_eq!(merkle_root(&[b"a".to_vec()]), sha(&[&[0], b"a"]));
    let (a, b, c) = (sha(&[&[0], b"a"]), sha(&[&[0], b"b"]), sha(&[&[0], b"c"]));
    let ab = sha(&[&[1], &a, &b]);
    let items = [b"a".to_vec(), b"b".to_vec(), b"c".to_vec()];
    assert_eq!(merkle_root(&items), sha(&[&[1], &ab, &c]));
}

/// The recomputed header hashes equal the block IDs the node served, for
/// header h and header h+1; ValidatorsHash and LastCommitHash recompute to
/// the served header fields.
#[test]
fn recomputed_hashes_match_served_chain() {
    for f in fixtures() {
        assert_eq!(
            f.header.hash().to_vec(),
            f.served_ids.0,
            "{} header h",
            f.name
        );
        assert_eq!(
            f.commit.next_header.hash().to_vec(),
            f.served_ids.1,
            "{} header h+1",
            f.name
        );
        assert_eq!(
            f.header.hash().to_vec(),
            f.commit.block_id.hash,
            "{}",
            f.name
        );
        assert_eq!(
            f.validators.hash().to_vec(),
            f.header.validators_hash,
            "{}",
            f.name
        );
        assert_eq!(
            f.commit.hash().to_vec(),
            f.commit.next_header.last_commit_hash,
            "{}",
            f.name
        );
    }
}

/// A node serving its own validator set (its own keys, consistent addresses
/// and signatures) does not match header h's ValidatorsHash.
#[test]
fn fabricated_validator_set_is_refused() {
    let f = fixtures().into_iter().find(|f| f.name == "h3").unwrap();
    let mut vals = f.validators.clone();
    let key = f.validators.validators[1].public_key.clone();
    vals.validators[0].public_key = key.clone();
    vals.validators[0].address = vals.validators[1].address.clone();
    let mut g = f.clone();
    g.validators = vals;
    assert_eq!(cert(&g).err(), Some(VoteRootError::ValidatorsHash));
    let mut g = f.clone();
    g.validators.validators[3].voting_power += 1;
    assert_eq!(cert(&g).err(), Some(VoteRootError::ValidatorsHash));
}

/// Turning a real signature into an absent entry keeps > 2/3 power but no
/// longer matches header h+1's LastCommitHash.
#[test]
fn present_signature_flipped_to_absent_is_refused() {
    let f = fixtures().into_iter().find(|f| f.name == "h3").unwrap();
    let mut g = f.clone();
    let s = &mut g.commit.signatures[0];
    s.flag = BlockIdFlag::Absent;
    s.validator_address.clear();
    s.signature.clear();
    s.timestamp = ZERO_TIME;
    assert_eq!(cert(&g).err(), Some(VoteRootError::LastCommitHash));
}

/// Absent entries carry an empty address, an empty signature and Go's zero
/// time, as the fork requires; anything else is refused, even when the
/// commit hash is made consistent.
#[test]
fn malformed_absent_entry_is_refused() {
    let f = fixtures().into_iter().find(|f| f.name == "h7").unwrap();
    let i = f
        .commit
        .signatures
        .iter()
        .position(|s| s.flag == BlockIdFlag::Absent)
        .unwrap();
    let mut g = f.clone();
    g.commit.signatures[i].timestamp.seconds += 1;
    assert_eq!(cert(&g).err(), Some(VoteRootError::LastCommitHash));
    reseal(&mut g);
    let (c, v) = (&g.commit, &g.validators);
    let refused = certificate_for(
        &c.chain_id,
        7,
        c.height,
        &block_hash(c),
        &g.header,
        c,
        v,
        None,
    );
    assert_eq!(refused.err(), Some(VoteRootError::AbsentEntry(i as u32)));
    for edit in [0, 1] {
        let mut g = f.clone();
        let s = &mut g.commit.signatures[i];
        if edit == 0 {
            s.validator_address = vec![1; 20];
        } else {
            s.signature = vec![1; 3309];
        }
        reseal(&mut g);
        assert_eq!(cert(&g).err(), Some(VoteRootError::AbsentEntry(i as u32)));
    }
}

#[test]
fn header_hash_must_equal_block_hash() {
    let f = fixtures().into_iter().find(|f| f.name == "h4").unwrap();
    let mut g = f.clone();
    g.header.app_hash[0] ^= 1;
    assert_eq!(cert(&g).err(), Some(VoteRootError::HeaderHash));
    let mut g = f.clone();
    g.header.time.nanos ^= 1;
    assert_eq!(cert(&g).err(), Some(VoteRootError::HeaderHash));
}

#[test]
fn certificate_for_refuses() {
    let all = fixtures();
    let full = all.iter().find(|f| f.name == "h3").unwrap();
    let c = &full.commit;
    let hash = block_hash(c);
    let run = |chain: &str, height: u64, hash: &[u8; 32], f: &Fixture| {
        certificate_for(
            chain,
            1,
            height,
            hash,
            &f.header,
            &f.commit,
            &f.validators,
            None,
        )
        .err()
    };

    assert_eq!(
        run(&c.chain_id, c.height + 1, &hash, full),
        Some(VoteRootError::Height)
    );
    let mut other = hash;
    other[0] ^= 1;
    assert_eq!(
        run(&c.chain_id, c.height, &other, full),
        Some(VoteRootError::HeaderHash)
    );
    assert_eq!(
        run("other-chain", c.height, &hash, full),
        Some(VoteRootError::ChainId)
    );

    let mut g = full.clone();
    g.validators.validators.pop();
    reseal(&mut g);
    let gh = block_hash(&g.commit);
    assert_eq!(
        run(&c.chain_id, c.height, &gh, &g),
        Some(VoteRootError::ValidatorCount)
    );

    // The commit's part-set header must be the one block h+1 names as its
    // last block, not just the same hash (else only the signatures catch it).
    let mut g = full.clone();
    g.commit.block_id.parts.hash[0] ^= 1;
    assert_eq!(
        run(&c.chain_id, c.height, &hash, &g),
        Some(VoteRootError::BlockHash)
    );
    let mut g = full.clone();
    g.commit.block_id.parts.total += 1;
    assert_eq!(
        run(&c.chain_id, c.height, &hash, &g),
        Some(VoteRootError::BlockHash)
    );

    let mut g = full.clone();
    g.validators.height += 1;
    assert_eq!(
        run(&c.chain_id, c.height, &hash, &g),
        Some(VoteRootError::ValidatorHeight)
    );

    let mut g = full.clone();
    g.validators.validators.swap(0, 1);
    reseal(&mut g);
    let gh = block_hash(&g.commit);
    assert_eq!(
        run(&c.chain_id, c.height, &gh, &g),
        Some(VoteRootError::Address(0))
    );

    let mut g = full.clone();
    g.commit.signatures[2].signature[10] ^= 1;
    reseal(&mut g);
    assert_eq!(
        run(&c.chain_id, c.height, &hash, &g),
        Some(VoteRootError::Signature(2))
    );

    let mut g = full.clone();
    g.validators.validators[1].voting_power = 0;
    reseal(&mut g);
    let gh = block_hash(&g.commit);
    assert_eq!(
        run(&c.chain_id, c.height, &gh, &g),
        Some(VoteRootError::VotingPower(1))
    );

    // h7: 3 of 4 equal powers sign (> 2/3). Drop one more: 2 of 4, refused
    // even with every hash made consistent.
    let absent = all.iter().find(|f| f.name == "h7").unwrap();
    let a = &absent.commit;
    let a_hash = block_hash(a);
    assert!(run(&a.chain_id, a.height, &a_hash, absent).is_none());
    let mut g = absent.clone();
    let i = g
        .commit
        .signatures
        .iter()
        .position(|s| s.flag == BlockIdFlag::Commit)
        .unwrap();
    let s = &mut g.commit.signatures[i];
    s.flag = BlockIdFlag::Absent;
    s.signature.clear();
    s.validator_address.clear();
    s.timestamp = ZERO_TIME;
    reseal(&mut g);
    assert_eq!(
        run(&a.chain_id, a.height, &a_hash, &g),
        Some(VoteRootError::Power)
    );

    // Exactly 2/3 of the power for the block is not enough.
    let mut g = absent.clone();
    let j = a
        .signatures
        .iter()
        .position(|s| s.flag == BlockIdFlag::Absent)
        .unwrap();
    g.validators.validators[j].voting_power = 150; // present 300 of 450
    reseal(&mut g);
    let gh = block_hash(&g.commit);
    assert_eq!(
        run(&a.chain_id, a.height, &gh, &g),
        Some(VoteRootError::Power)
    );
}
