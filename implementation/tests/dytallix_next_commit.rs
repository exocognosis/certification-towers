//! Header `h+1` is authenticated by block `h+2`'s `LastCommit` (P2-R69).
//!
//! `certificate_for` binds the commit for `h` to header `h+1`'s
//! `last_commit_hash`; given block `h+2` and the validator set at `h+1`, it
//! also requires `LastCommit(h+2)` to carry more than 2/3 of that set's power
//! for `hash(header h+1)`, the set anchored to header `h`'s
//! `next_validators_hash`. Without them (openings over kept data) nothing
//! changes, and `R` never depends on them.
//!
//! Fixtures: `final/h24172-*` are raw JSON-RPC bodies from the gate48 devnet
//! (`header` = block?height=H, `block` = block?height=H+1, `validators` =
//! validators?height=H, `next-block` = block?height=H+2, `next-validators` =
//! validators?height=H+1). `commits/h3` with `commits/h4-block` and
//! `commits/h4-validators` is the same shape from the capture chain.
#![cfg(feature = "dytallix")]

use std::path::PathBuf;

use lattice_aggregation::dytallix::vote_root::{
    certificate_for, parse_block, parse_header, parse_validators, BlockIdFlag, Commit, Header,
    ValidatorSet, VoteRootError, ZERO_TIME,
};

#[derive(Clone)]
struct Final {
    header: Header,
    commit: Commit,
    validators: ValidatorSet,
    next_commit: Commit,
    next_validators: ValidatorSet,
}

fn read(path: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/dytallix");
    std::fs::read_to_string(dir.join(path)).unwrap()
}

fn load(header: &str, block: &str, vals: &str, next_block: &str, next_vals: &str) -> Final {
    Final {
        header: parse_header(&read(header)).unwrap(),
        commit: parse_block(&read(block)).unwrap(),
        validators: parse_validators(&read(vals)).unwrap(),
        next_commit: parse_block(&read(next_block)).unwrap(),
        next_validators: parse_validators(&read(next_vals)).unwrap(),
    }
}

fn fixtures() -> Vec<Final> {
    vec![
        load(
            "final/h24172-header.json",
            "final/h24172-block.json",
            "final/h24172-validators.json",
            "final/h24172-next-block.json",
            "final/h24172-next-validators.json",
        ),
        load(
            "commits/h3-header.json",
            "commits/h3-block.json",
            "commits/h3-validators.json",
            "commits/h4-block.json",
            "commits/h4-validators.json",
        ),
    ]
}

fn cert(f: &Final, next: bool) -> Result<[u8; 32], VoteRootError> {
    let c = &f.commit;
    let hash: [u8; 32] = f.header.hash();
    certificate_for(
        &c.chain_id,
        7,
        c.height,
        &hash,
        &f.header,
        c,
        &f.validators,
        next.then_some((&f.next_commit, &f.next_validators)),
    )
    .map(|(_, r, _)| r)
}

fn next_err(e: VoteRootError) -> Result<[u8; 32], VoteRootError> {
    Err(VoteRootError::NextCommit(Box::new(e)))
}

/// Header h+1 with entry `i` of its LastCommit dropped (absent, empty) and its
/// last_commit_hash recomputed: self-consistent, a different R, and signed by
/// nobody.
fn drop_signer(f: &mut Final, i: usize) {
    let s = &mut f.commit.signatures[i];
    s.flag = BlockIdFlag::Absent;
    s.validator_address.clear();
    s.signature.clear();
    s.timestamp = ZERO_TIME;
    f.commit.next_header.last_commit_hash = f.commit.hash().to_vec();
}

#[test]
fn honest_fixtures_accept_and_r_ignores_block_h2() {
    for f in fixtures() {
        let r = cert(&f, true).expect("honest chain certifies with h+2");
        assert_eq!(cert(&f, false).unwrap(), r, "R is LastCommit(h+1)'s alone");
    }
}

#[test]
fn a_fake_header_h1_is_refused_once_h2_is_supplied() {
    for f in fixtures() {
        let mut fake = f.clone();
        drop_signer(&mut fake, 0);
        let r = cert(&fake, false).expect("without h+2 the fake header h+1 passes");
        assert_ne!(r, cert(&f, false).unwrap());
        assert_eq!(cert(&fake, true), next_err(VoteRootError::BlockHash));
    }
}

#[test]
fn the_h1_set_is_anchored_to_header_h() {
    // A forged header h+1 naming another set (here: one power changed), whose
    // hash it carries: refused on header h's next_validators_hash.
    for f in fixtures() {
        let mut fake = f.clone();
        fake.next_validators.validators[0].voting_power += 1;
        fake.commit.next_header.validators_hash = fake.next_validators.hash().to_vec();
        assert_eq!(cert(&fake, true), next_err(VoteRootError::ValidatorsHash));
        // and a set header h names that header h+1 does not
        let mut fake = f.clone();
        fake.commit.next_header.validators_hash = vec![0; 32];
        assert_eq!(cert(&fake, true), next_err(VoteRootError::ValidatorsHash));
    }
}

#[test]
fn block_h2_must_be_the_next_block() {
    for f in fixtures() {
        let mut g = f.clone();
        g.next_validators.height += 1;
        assert_eq!(cert(&g, true), next_err(VoteRootError::ValidatorHeight));

        // block h+1 again in place of h+2: wrong height
        let mut g = f.clone();
        g.next_commit = f.commit.clone();
        assert_eq!(cert(&g, true), next_err(VoteRootError::Height));

        let mut g = f.clone();
        g.next_commit.next_header.height += 1;
        assert_eq!(cert(&g, true), next_err(VoteRootError::Height));

        let mut g = f.clone();
        g.next_commit.chain_id.push('x');
        assert_eq!(cert(&g, true), next_err(VoteRootError::ChainId));

        let mut g = f.clone();
        g.next_commit.next_header.chain_id.push('x');
        assert_eq!(cert(&g, true), next_err(VoteRootError::ChainId));

        let mut g = f.clone();
        g.next_validators.validators.pop();
        assert_eq!(cert(&g, true), next_err(VoteRootError::ValidatorCount));
    }
}

#[test]
fn block_h2_votes_are_checked() {
    for f in fixtures() {
        let present = |c: &Commit| {
            c.signatures
                .iter()
                .position(|s| s.flag == BlockIdFlag::Commit)
                .unwrap()
        };
        // a bad signature
        let mut g = f.clone();
        let i = present(&g.next_commit);
        g.next_commit.signatures[i].signature[0] ^= 1;
        assert_eq!(cert(&g, true), next_err(VoteRootError::Signature(i as u32)));

        // an entry naming another validator
        let mut g = f.clone();
        g.next_commit.signatures[i].validator_address[0] ^= 1;
        assert_eq!(cert(&g, true), next_err(VoteRootError::Address(i as u32)));

        // no more than 2/3 of the h+1 set's power for hash(header h+1)
        let mut g = f.clone();
        for s in g.next_commit.signatures.iter_mut().take(2) {
            s.flag = BlockIdFlag::Absent;
            s.validator_address.clear();
            s.signature.clear();
            s.timestamp = ZERO_TIME;
        }
        assert_eq!(cert(&g, true), next_err(VoteRootError::Power));
    }
}
