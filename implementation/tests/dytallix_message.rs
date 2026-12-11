//! `latagg-checkpoint dytallix-message`: the certificate message a member
//! derives from its own node's block h, block h+1 and validators h (Plan 2,
//! Task 4). It must equal `certificate_for` and carry every refusal.
#![cfg(feature = "dytallix")]

use std::path::PathBuf;
use std::process::Command;

use lattice_aggregation::dytallix::vote_root::{
    certificate_for, parse_block, parse_header, parse_validators,
};
use serde_json::Value;

const CHAIN_ID: &str = "tower-e2e-local";
const EPOCH: u64 = 5;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/dytallix/commits")
}

fn path(name: &str, kind: &str) -> String {
    dir()
        .join(format!("{name}-{kind}.json"))
        .to_string_lossy()
        .into_owned()
}

fn read(name: &str, kind: &str) -> String {
    std::fs::read_to_string(path(name, kind)).unwrap()
}

fn tmp(name: &str, body: &str) -> String {
    let d = std::env::temp_dir().join(format!("dytallix-message-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let p = d.join(name);
    std::fs::write(&p, body).unwrap();
    p.to_string_lossy().into_owned()
}

fn message_cli(chain_id: &str, height: u64, files: [&str; 3]) -> (i32, Value) {
    message_cli_with(chain_id, height, files, &[])
}

fn message_cli_with(chain_id: &str, height: u64, files: [&str; 3], extra: &[&str]) -> (i32, Value) {
    let (epoch, height) = (EPOCH.to_string(), height.to_string());
    let base = [
        "dytallix-message",
        "--chain-id",
        chain_id,
        "--epoch",
        &epoch,
        "--height",
        &height,
        "--header",
        files[0],
        "--block",
        files[1],
        "--validators",
        files[2],
    ];
    let args = [&base[..], extra].concat();
    let out = Command::new(env!("CARGO_BIN_EXE_latagg-checkpoint"))
        .args(&args)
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

fn files(f: &[String; 3]) -> [&str; 3] {
    [f[0].as_str(), f[1].as_str(), f[2].as_str()]
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn the_message_equals_certificate_for_on_every_fixture() {
    for (name, height, power) in [("h3", 3u64, 4u64), ("h4", 4, 4), ("h7", 7, 3)] {
        let header = parse_header(&read(name, "header")).unwrap();
        let commit = parse_block(&read(name, "block")).unwrap();
        let vals = parse_validators(&read(name, "validators")).unwrap();
        let block_hash = header.hash();
        let (msg, r, _) = certificate_for(
            CHAIN_ID,
            EPOCH,
            height,
            &block_hash,
            &header,
            &commit,
            &vals,
            None,
        )
        .unwrap();
        let (code, out) = message_cli(
            CHAIN_ID,
            height,
            [
                &path(name, "header"),
                &format!("@{}", path(name, "block")),
                &path(name, "validators"),
            ],
        );
        assert_eq!(code, 0, "{name}: {out}");
        assert_eq!(out["valid"], true);
        assert_eq!(out["message"], hex(&msg), "{name}");
        assert_eq!(out["vote_root"], hex(&r), "{name}");
        assert_eq!(out["block_hash"], hex(&block_hash), "{name}");
        assert_eq!(out["chain_id"], CHAIN_ID);
        assert_eq!(out["epoch"], EPOCH);
        assert_eq!(out["height"], height);
        // each fixture validator has power 1 (h7: one absent)
        let per = vals.validators[0].voting_power as u64;
        assert_eq!(out["certified_power"], (power * per).to_string(), "{name}");
        assert_eq!(out["total_power"], (4 * per).to_string(), "{name}");
    }
}

#[test]
fn certificate_for_refusals_carry_over() {
    let ok = [
        path("h3", "header"),
        path("h3", "block"),
        path("h3", "validators"),
    ];
    // another chain id, another height
    for (chain, height) in [("other-chain", 3), (CHAIN_ID, 4), (CHAIN_ID, 2)] {
        let (code, out) = message_cli(chain, height, files(&ok));
        assert_eq!(code, 1, "{chain}/{height}: {out}");
        assert_eq!(out["valid"], false);
        assert!(out["error"].as_str().is_some());
    }
    // block h+1 from another height (h4's commit against h3's header)
    let mixed = [ok[0].clone(), path("h4", "block"), ok[2].clone()];
    assert_eq!(message_cli(CHAIN_ID, 3, files(&mixed)).0, 1);
    // a partial validator page: one validator dropped, count lowered
    let mut v: Value = serde_json::from_str(&read("h3", "validators")).unwrap();
    v["result"]["validators"].as_array_mut().unwrap().pop();
    v["result"]["count"] = Value::from("3");
    let partial = [
        ok[0].clone(),
        ok[1].clone(),
        tmp("partial.json", &v.to_string()),
    ];
    let (code, out) = message_cli(CHAIN_ID, 3, files(&partial));
    assert_eq!(code, 1, "{out}");
    assert_eq!(out["valid"], false);
    // a validator's power changed: ValidatorsHash no longer matches header h
    let mut v: Value = serde_json::from_str(&read("h3", "validators")).unwrap();
    v["result"]["validators"][0]["voting_power"] = Value::from("7");
    let lying = [
        ok[0].clone(),
        ok[1].clone(),
        tmp("lying.json", &v.to_string()),
    ];
    let (code, out) = message_cli(CHAIN_ID, 3, files(&lying));
    assert_eq!(code, 1, "{out}");
    assert_eq!(out["valid"], false);
}

// --- Task 5 step 4: dytallix-assemble-certificate -------------------------

struct Fields {
    chain_id: String,
    public_key: Vec<u8>,
    cert: lattice_aggregation::dytallix::wire::CheckpointCertificate,
    encoded: Vec<u8>,
}

fn certificate_vector() -> Fields {
    use lattice_aggregation::dytallix::wire::CheckpointCertificate;
    let text = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/dytallix/tower_vectors.json"),
    )
    .unwrap();
    let all: Value = serde_json::from_str(&text).unwrap();
    let v = all
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["name"] == "certificate_valid")
        .unwrap();
    let unhex = |s: &str| -> Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    };
    let encoded = unhex(v["encoded_hex"].as_str().unwrap());
    Fields {
        chain_id: v["chain_id"].as_str().unwrap().to_owned(),
        public_key: unhex(v["public_key_hex"].as_str().unwrap()),
        cert: CheckpointCertificate::decode(&encoded).unwrap(),
        encoded,
    }
}

fn assemble_cli(f: &Fields, digest: &[u8], key: &[u8], signature: &[u8]) -> (i32, Value) {
    let (epoch, height) = (f.cert.epoch.to_string(), f.cert.height.to_string());
    let (block_hash, digest, key, signature) = (
        hex(&f.cert.block_hash),
        hex(digest),
        hex(key),
        hex(signature),
    );
    let args = [
        "dytallix-assemble-certificate",
        "--chain-id",
        &f.chain_id,
        "--epoch",
        &epoch,
        "--height",
        &height,
        "--block-hash",
        &block_hash,
        "--digest",
        &digest,
        "--public-key",
        &key,
        "--signature",
        &signature,
    ];
    let out = Command::new(env!("CARGO_BIN_EXE_latagg-checkpoint"))
        .args(args)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let v = serde_json::from_str(stdout.trim()).unwrap_or_else(|_| {
        panic!(
            "not JSON: {stdout} / {}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code().unwrap(), v)
}

#[test]
fn assemble_certificate_round_trips_vector() {
    let f = certificate_vector();
    let (code, v) = assemble_cli(&f, &f.cert.digest, &f.public_key, &f.cert.signature);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["valid"], true);
    assert_eq!(v["encoded_hex"].as_str().unwrap(), hex(&f.encoded));
    assert_eq!(f.encoded.len(), 3422);
}

fn assert_refused(f: &Fields, digest: &[u8], key: &[u8], signature: &[u8]) {
    let (code, v) = assemble_cli(f, digest, key, signature);
    assert_eq!(code, 1, "{v}");
    assert_eq!(v["valid"], false, "{v}");
    assert!(v.get("encoded_hex").is_none(), "{v}");
}

#[test]
fn assemble_certificate_refuses_tampered_signature() {
    let f = certificate_vector();
    let mut sig = f.cert.signature.clone();
    sig[100] ^= 1;
    assert_refused(&f, &f.cert.digest, &f.public_key, &sig);
}

#[test]
fn assemble_certificate_refuses_another_key() {
    let f = certificate_vector();
    // key_id is derived from --public-key, so this exercises the signature check, not a
    // key_id mismatch (which the command cannot be given)
    let mut key = f.public_key.clone();
    key[40] ^= 1;
    assert_refused(&f, &f.cert.digest, &key, &f.cert.signature);
}

#[test]
fn assemble_certificate_refuses_short_signature() {
    let f = certificate_vector();
    assert_refused(&f, &f.cert.digest, &f.public_key, &f.cert.signature[..3308]);
}

#[test]
fn assemble_certificate_refuses_digest_not_signed() {
    let f = certificate_vector();
    let mut digest = f.cert.digest;
    digest[0] ^= 1;
    assert_refused(&f, &digest, &f.public_key, &f.cert.signature);
}

// --- Plan 2 Task 6 steps 1-2: dytallix-rotation-message, dytallix-assemble-rotation ---

struct Rotation {
    chain_id: String,
    signer_key: Vec<u8>,
    rotation: lattice_aggregation::dytallix::wire::CommitteeRotation,
    encoded: Vec<u8>,
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn rotation_vector() -> Rotation {
    use lattice_aggregation::dytallix::wire::CommitteeRotation;
    let text = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/dytallix/tower_vectors.json"),
    )
    .unwrap();
    let all: Value = serde_json::from_str(&text).unwrap();
    let v = all
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["name"] == "rotation_valid")
        .unwrap();
    let encoded = unhex(v["encoded_hex"].as_str().unwrap());
    Rotation {
        chain_id: v["chain_id"].as_str().unwrap().to_owned(),
        signer_key: unhex(v["public_key_hex"].as_str().unwrap()),
        rotation: CommitteeRotation::decode(&encoded).unwrap(),
        encoded,
    }
}

fn cli(args: &[&str]) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_latagg-checkpoint"))
        .args(args)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let v = serde_json::from_str(stdout.trim()).unwrap_or_else(|_| {
        panic!(
            "{}: not JSON: {stdout} / {}",
            args[0],
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code().unwrap(), v)
}

fn rotation_message_cli(chain_id: &str, epoch: Option<&str>, new_key: &[u8]) -> (i32, Value) {
    let key = hex(new_key);
    let mut args = vec!["dytallix-rotation-message", "--chain-id", chain_id];
    if let Some(e) = epoch {
        args.extend(["--effective-epoch", e]);
    }
    args.extend(["--new-key", &key]);
    cli(&args)
}

fn assert_json_refusal(code: i32, v: &Value) {
    assert_eq!(code, 1, "{v}");
    assert_eq!(v["valid"], false, "{v}");
    assert!(v["error"].is_string(), "{v}");
    assert!(
        v.get("message").is_none() && v.get("encoded_hex").is_none(),
        "{v}"
    );
}

#[test]
fn rotation_message_matches_vector() {
    use lattice_aggregation::dytallix::wire::key_id;
    let r = rotation_vector();
    let epoch = r.rotation.effective_epoch.to_string();
    let (code, v) = rotation_message_cli(&r.chain_id, Some(&epoch), &r.rotation.new_key);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["valid"], true);
    let message = unhex(v["message"].as_str().unwrap());
    assert_eq!(message, r.rotation.message(&r.chain_id).unwrap());
    // tied to the chain's bytes, not only to our own encoder: the vector's signature
    // verifies over this message under the vector's signer key, whose id it carries
    assert_eq!(key_id(&r.signer_key), r.rotation.signer_key_id);
    assert!(lattice_aggregation::dytallix::verify(
        &r.signer_key,
        &message,
        &r.rotation.signature
    ));
}

#[test]
fn rotation_message_refuses_bad_key_length() {
    let r = rotation_vector();
    let epoch = r.rotation.effective_epoch.to_string();
    for len in [1951, 1953] {
        let mut key = r.rotation.new_key.clone();
        key.resize(len, 7);
        let (code, v) = rotation_message_cli(&r.chain_id, Some(&epoch), &key);
        assert_json_refusal(code, &v);
    }
}

#[test]
fn rotation_message_refuses_long_chain_id() {
    let r = rotation_vector();
    let long = "c".repeat(65_536);
    let (code, v) = rotation_message_cli(&long, Some("9"), &r.rotation.new_key);
    assert_json_refusal(code, &v);
    // 65,535 B is the most a u16 length prefix carries, and is accepted
    let (code, v) = rotation_message_cli(&long[1..], Some("9"), &r.rotation.new_key);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn rotation_message_refuses_missing_or_non_integer_epoch() {
    let r = rotation_vector();
    for epoch in [
        None,
        Some("-1"),
        Some("18446744073709551616"),
        Some("1.0"),
        Some("x"),
    ] {
        let (code, v) = rotation_message_cli(&r.chain_id, epoch, &r.rotation.new_key);
        assert_json_refusal(code, &v);
    }
}

fn assemble_rotation_cli(
    r: &Rotation,
    epoch: u64,
    new_key: &[u8],
    signer: &[u8],
    signature: &[u8],
) -> (i32, Value) {
    let (epoch, new_key, signer, signature) =
        (epoch.to_string(), hex(new_key), hex(signer), hex(signature));
    cli(&[
        "dytallix-assemble-rotation",
        "--chain-id",
        &r.chain_id,
        "--effective-epoch",
        &epoch,
        "--new-key",
        &new_key,
        "--signer-key",
        &signer,
        "--signature",
        &signature,
    ])
}

#[test]
fn assemble_round_trips_vector() {
    let r = rotation_vector();
    let x = &r.rotation;
    let (code, v) = assemble_rotation_cli(
        &r,
        x.effective_epoch,
        &x.new_key,
        &r.signer_key,
        &x.signature,
    );
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["valid"], true);
    assert_eq!(v["encoded_hex"].as_str().unwrap(), hex(&r.encoded));
    assert_eq!(r.encoded.len(), 5302);
    assert_eq!(v["signer_key_id"].as_str().unwrap(), hex(&x.signer_key_id));
}

#[test]
fn assemble_rotation_refusals() {
    let r = rotation_vector();
    let x = &r.rotation;
    let mut flipped = x.signature.clone();
    flipped[100] ^= 1;
    let mut other = r.signer_key.clone();
    other[40] ^= 1;
    let mut short_key = x.new_key.clone();
    short_key.pop();
    let short_signer = &r.signer_key[..1951];
    // (what, epoch, new key, signer key, signature, the refusal's reason)
    type Case<'a> = (&'a str, u64, &'a [u8], &'a [u8], &'a [u8], &'a str);
    let cases: [Case; 6] = [
        (
            "flipped signature byte",
            x.effective_epoch,
            &x.new_key,
            &r.signer_key,
            &flipped,
            "does not verify",
        ),
        (
            "another committee's key",
            x.effective_epoch,
            &x.new_key,
            &other,
            &x.signature,
            "does not verify",
        ),
        (
            "3,308 B signature",
            x.effective_epoch,
            &x.new_key,
            &r.signer_key,
            &x.signature[..3308],
            "signature is 3308 bytes",
        ),
        (
            "1,951 B new key",
            x.effective_epoch,
            &short_key,
            &r.signer_key,
            &x.signature,
            "new key is 1951 bytes",
        ),
        (
            "1,951 B signer key",
            x.effective_epoch,
            &x.new_key,
            short_signer,
            &x.signature,
            "signer key is 1951 bytes",
        ),
        (
            "epoch not the signed one",
            x.effective_epoch + 1,
            &x.new_key,
            &r.signer_key,
            &x.signature,
            "does not verify",
        ),
    ];
    for (what, epoch, new_key, signer, sig, why) in cases {
        let (code, v) = assemble_rotation_cli(&r, epoch, new_key, signer, sig);
        assert_eq!(code, 1, "{what}: {v}");
        assert_eq!(v["valid"], false, "{what}: {v}");
        assert!(v.get("encoded_hex").is_none(), "{what}: {v}");
        assert!(v["error"].as_str().unwrap().contains(why), "{what}: {v}");
    }
}

/// Block h+2 and the set at h+1 (P2-R69): honest data gives the same message;
/// a block h+2 that is not the next block, or one flag alone, is refused.
#[test]
fn next_block_flags_authenticate_header_h1() {
    let ok = [
        path("h3", "header"),
        path("h3", "block"),
        path("h3", "validators"),
    ];
    let (next_block, next_vals) = (path("h4", "block"), path("h4", "validators"));
    let (code, plain) = message_cli(CHAIN_ID, 3, files(&ok));
    assert_eq!(code, 0, "{plain}");
    let next = ["--next-block", &next_block, "--next-validators", &next_vals];
    let (code, out) = message_cli_with(CHAIN_ID, 3, files(&ok), &next);
    assert_eq!((code, &out), (0, &plain));

    let stale = ok[1].as_str(); // block h+1 again in place of h+2
    let bad = ["--next-block", stale, "--next-validators", &next_vals];
    let (code, out) = message_cli_with(CHAIN_ID, 3, files(&ok), &bad);
    assert_eq!((code, &out["valid"]), (1, &Value::Bool(false)));
    assert!(
        out["error"].as_str().unwrap().contains("block h+2"),
        "{out}"
    );

    for one in [&next[..2], &next[2..]] {
        let (code, out) = message_cli_with(CHAIN_ID, 3, files(&ok), one);
        assert_eq!((code, &out["valid"]), (1, &Value::Bool(false)), "{one:?}");
    }
}
