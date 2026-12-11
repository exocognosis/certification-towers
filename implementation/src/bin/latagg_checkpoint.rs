//! `latagg-checkpoint`: build, assemble and verify post-quantum checkpoint certificates.
//!
//! Values are hex strings; `@PATH` reads a file (hex text, or raw bytes if it is not hex).
//! Exit status: 0 success / valid, 1 invalid certificate or rotation, 2 usage or input error.
//!
//! ```text
//! latagg-checkpoint key-id            --public-key PK
//! latagg-checkpoint message           --chain-id ID --epoch N --height N --block-hash H32
//!                                     --validator-set-hash H32 --public-key PK
//!                                     [--vote-root H32]   (version 2 with a vote root)
//! latagg-checkpoint assemble          (same as message) --signature SIG
//! latagg-checkpoint verify            --certificate CERT --public-key PK
//! latagg-checkpoint rotation-message  --chain-id ID --from-epoch N --old-public-key PK
//!                                     --new-public-key PK --new-validator-set-hash H32
//! latagg-checkpoint assemble-rotation (same as rotation-message) --signature SIG
//! latagg-checkpoint verify-chain      --chain-id ID --genesis-epoch N --genesis-key PK
//!                                     [--rotation R]... [--certificate CERT]
//! latagg-checkpoint verify-log        --chain-id ID --genesis-epoch N --genesis-key PK
//!                                     --item CERT_OR_ROTATION...   (in chain order)
//!     (both take [--certificate-version 1|2]: accept only that version; default 1)
//! latagg-checkpoint validator-set-hash --validator-set FILE
//! latagg-checkpoint member-check      --message M --validator-set FILE
//!                                     --validator-set-hash H32 --finality-proof FILE
//!     (a committee member's own check: prints M only if validators holding more than
//!      2/3 of the set's power signed exactly M; exit 1 otherwise)
//! latagg-checkpoint vote-message      --chain-id ID --epoch N --height N --block-hash H32
//!                                     --validator-set-hash H32     (what validators sign, v2)
//! latagg-checkpoint member-check-v2   (same as vote-message) --validator-set FILE
//!                                     --finality-proof FILE
//!     (a member's version-2 check: votes by more than 2/3 of the power on the vote message;
//!      prints {"vote_root": ...}; exit 1 otherwise)
//! latagg-checkpoint open              --validator-set FILE --finality-proof FILE --index I
//!     (deaggregation: the opening of validator I under the vote root of those votes)
//! latagg-checkpoint verify-opening    --certificate CERT --public-key PK --validator-set FILE
//!                                     --opening FILE
//! latagg-checkpoint accountability    --certificate-a CERT --votes-a FILE --certificate-b CERT
//!                                     --votes-b FILE --public-key PK --validator-set FILE
//!     (two conflicting version-2 certificates: every validator in both vote sets, with
//!      evidence)
//! latagg-checkpoint dytallix-message  --chain-id ID --epoch E --height H --header FILE
//!                                     --block FILE --validators FILE
//!                                     [--next-block FILE --next-validators FILE]
//!     (the tower certificate message a member derives from its own node's block?height=H,
//!      block?height=H+1 and validators?height=H: {"message", "vote_root", "block_hash",
//!      "certified_power", "total_power", ...}; every certificate_for refusal exits 1.
//!      block?height=H+2 and validators?height=H+1 also authenticate header H+1, P2-R69;
//!      members always pass them)
//! latagg-checkpoint dytallix-assemble-certificate --chain-id ID --epoch E --height H --block-hash X
//!      --digest R --public-key PK --signature S   (verified before it is printed)
//! latagg-checkpoint dytallix-rotation-message --chain-id ID --effective-epoch E --new-key PK
//!     (the committee-rotation/v1 message: {"message", "new_key_id", ...}; exit 1 on a key
//!      not 1,952 B, a chain id over 65,535 B, or a missing or non-u64 epoch)
//! latagg-checkpoint dytallix-assemble-rotation (same as dytallix-rotation-message)
//!      --signer-key PK --signature S   (the 5,302 B rotation; verified before it is printed)
//! latagg-checkpoint dytallix-open     --chain-id ID --certificate CERT --header FILE --block FILE
//!                                     --validators FILE --index I
//!     (the opening of position I of a Dytallix tower certificate's vote root R, after
//!      recomputing R from block?height=h, block?height=h+1 and validators?height=h)
//! latagg-checkpoint dytallix-verify-opening --chain-id ID --certificate CERT --public-key PK
//!                                     --header FILE --validators FILE --opening FILE
//! latagg-checkpoint dytallix-accountability --chain-id ID --public-key PK
//!                                     --certificate CERT --header FILE --block FILE
//!                                     --validators FILE --votes FILE
//!     (double-signers: certified precommits against the CometBFT vote JSON array in FILE)
//! latagg-checkpoint dytallix-accountability --chain-id ID --public-key PK
//!                                     (--conflict X | --certificate-a CERT --certificate-b CERT)
//!                                     --header-a F --block-a F --validators-a F
//!                                     --header-b F --block-b F --validators-b F
//!     (a conflict: "signers" signed both blocks at one height and round; "signed_both"
//!      also lists other-round signers, which accuses no one)
//!     (Dytallix CERT and X: hex, @FILE raw bytes, or @FILE holding /tower/certificate/{epoch}
//!      JSON {"encoded_hex": ...}; X is the 6,844-byte certificate_conflict payload; PK is
//!      the committee key; feature `dytallix`)
//! latagg-checkpoint dev-keygen        --seed S32           (centralized; development only)
//! latagg-checkpoint dev-sign          --seed S32 --message M (centralized; development only)
//!
//! Validator sets and finality proofs are JSON:
//!   {"validators": [{"public_key": HEX, "power": N}, ...]}
//!   {"votes": [{"index": I, "signature": HEX}, ...]}
//! ```

use std::{collections::HashMap, process::ExitCode};

use lattice_aggregation::checkpoint::{
    dev, find_equivocations, verify_finality, verify_finality_v2, Checkpoint,
    CheckpointCertificate, EpochPublicKey, EpochRotation, FinalityProof, LightClient, Validator,
    ValidatorSet, VoteOpening, VoteSet, CERTIFICATE_MAGIC, ROTATION_MAGIC, SIGNATURE_BYTES,
};

struct Args {
    single: HashMap<String, String>,
    rotations: Vec<String>,
}

impl Args {
    fn parse(raw: &[String]) -> Result<Self, String> {
        let mut single = HashMap::new();
        let mut rotations = Vec::new();
        let mut it = raw.iter();
        while let Some(flag) = it.next() {
            let name = flag
                .strip_prefix("--")
                .ok_or_else(|| format!("unexpected argument {flag}"))?;
            let value = it.next().ok_or_else(|| format!("--{name} needs a value"))?;
            if name == "rotation" || name == "item" {
                rotations.push(value.clone());
            } else if single.insert(name.to_string(), value.clone()).is_some() {
                return Err(format!("--{name} given twice"));
            }
        }
        Ok(Self { single, rotations })
    }

    fn get(&self, name: &str) -> Result<&str, String> {
        self.single
            .get(name)
            .map(String::as_str)
            .ok_or_else(|| format!("missing --{name}"))
    }

    fn bytes(&self, name: &str) -> Result<Vec<u8>, String> {
        load(self.get(name)?)
    }

    fn array<const N: usize>(&self, name: &str) -> Result<[u8; N], String> {
        let b = self.bytes(name)?;
        b.as_slice()
            .try_into()
            .map_err(|_| format!("--{name} must be {N} bytes, got {}", b.len()))
    }

    fn u64(&self, name: &str) -> Result<u64, String> {
        self.get(name)?
            .parse()
            .map_err(|_| format!("--{name} must be an unsigned integer"))
    }

    fn key(&self, name: &str) -> Result<EpochPublicKey, String> {
        EpochPublicKey::from_slice(&self.bytes(name)?).map_err(|e| format!("--{name}: {e}"))
    }

    fn chain_id(&self) -> Result<Vec<u8>, String> {
        Ok(self.get("chain-id")?.as_bytes().to_vec())
    }
}

fn load(value: &str) -> Result<Vec<u8>, String> {
    if let Some(path) = value.strip_prefix('@') {
        let raw = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let text = String::from_utf8_lossy(&raw);
        return Ok(from_hex(text.trim()).unwrap_or(raw));
    }
    from_hex(value).ok_or_else(|| "expected hex".to_string())
}

fn from_hex(s: &str) -> Option<Vec<u8>> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if !s.len().is_multiple_of(2) {
        return None;
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(s.get(i..i + 2)?, 16).ok())
        .collect()
}

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn read_json(value: &str) -> Result<serde_json::Value, String> {
    let path = value.strip_prefix('@').unwrap_or(value);
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))
}

fn hex_field(v: &serde_json::Value, key: &str) -> Result<Vec<u8>, String> {
    v.get(key)
        .and_then(|x| x.as_str())
        .and_then(from_hex)
        .ok_or_else(|| format!("missing or bad hex field {key}"))
}

fn validator_set(value: &str) -> Result<ValidatorSet, String> {
    let json = read_json(value)?;
    let list = json
        .get("validators")
        .and_then(|v| v.as_array())
        .ok_or("validator set needs a validators array")?;
    let validators = list
        .iter()
        .map(|v| {
            Ok(Validator {
                key: EpochPublicKey::from_slice(&hex_field(v, "public_key")?)
                    .map_err(|e| e.to_string())?,
                power: v
                    .get("power")
                    .and_then(|p| p.as_u64())
                    .ok_or("validator needs an integer power")?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(ValidatorSet { validators })
}

fn finality_proof(value: &str) -> Result<FinalityProof, String> {
    let json = read_json(value)?;
    let list = json
        .get("votes")
        .and_then(|v| v.as_array())
        .ok_or("finality proof needs a votes array")?;
    let votes = list
        .iter()
        .map(|v| {
            let index = v
                .get("index")
                .and_then(|i| i.as_u64())
                .and_then(|i| u32::try_from(i).ok())
                .ok_or("vote needs a u32 index")?;
            let sig: [u8; SIGNATURE_BYTES] = hex_field(v, "signature")?
                .as_slice()
                .try_into()
                .map_err(|_| "vote signature must be 3309 bytes")?;
            Ok((index, sig))
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(FinalityProof { votes })
}

fn checkpoint(a: &Args) -> Result<Checkpoint, String> {
    Ok(Checkpoint {
        chain_id: a.chain_id()?,
        epoch: a.u64("epoch")?,
        height: a.u64("height")?,
        block_hash: a.array("block-hash")?,
        validator_set_hash: a.array("validator-set-hash")?,
        vote_root: if a.single.contains_key("vote-root") {
            Some(a.array("vote-root")?)
        } else {
            None
        },
    })
}

/// `(chain_id, from_epoch, old_key, new_validator_set_hash, new_key)`.
type RotationParts = (Vec<u8>, u64, EpochPublicKey, [u8; 32], EpochPublicKey);

fn rotation_parts(a: &Args) -> Result<RotationParts, String> {
    Ok((
        a.chain_id()?,
        a.u64("from-epoch")?,
        a.key("old-public-key")?,
        a.array("new-validator-set-hash")?,
        a.key("new-public-key")?,
    ))
}

/// Ok(true) prints and exits 0; Ok(false) means "invalid" and exits 1.
fn run(cmd: &str, a: &Args) -> Result<bool, String> {
    match cmd {
        "key-id" => println!("{}", to_hex(&a.key("public-key")?.key_id())),
        "message" => {
            let pk = a.key("public-key")?;
            let m = checkpoint(a)?
                .signing_message(&pk.key_id())
                .map_err(|e| e.to_string())?;
            println!("{}", to_hex(&m));
        }
        "assemble" => {
            let pk = a.key("public-key")?;
            let cert = CheckpointCertificate {
                checkpoint: checkpoint(a)?,
                epoch_key_id: pk.key_id(),
                signature: a.array::<SIGNATURE_BYTES>("signature")?,
            };
            if let Err(e) = cert.verify(&pk) {
                eprintln!("refusing to assemble: {e}");
                return Ok(false);
            }
            println!("{}", to_hex(&cert.to_bytes().map_err(|e| e.to_string())?));
        }
        "verify" => {
            let pk = a.key("public-key")?;
            let cert = CheckpointCertificate::from_bytes(&a.bytes("certificate")?)
                .map_err(|e| format!("--certificate: {e}"))?;
            let result = cert.verify(&pk);
            report(&cert, &result);
            return Ok(result.is_ok());
        }
        "rotation-message" => {
            let (chain, from, old, vset, new) = rotation_parts(a)?;
            let m = EpochRotation::signing_message(&chain, from, &old.key_id(), &vset, &new)
                .map_err(|e| e.to_string())?;
            println!("{}", to_hex(&m));
        }
        "assemble-rotation" => {
            let (chain_id, from_epoch, old, new_validator_set_hash, new_key) = rotation_parts(a)?;
            let rot = EpochRotation {
                chain_id,
                from_epoch,
                new_validator_set_hash,
                new_key,
                signature: a.array::<SIGNATURE_BYTES>("signature")?,
            };
            if let Err(e) = rot.verify(&old) {
                eprintln!("refusing to assemble: {e}");
                return Ok(false);
            }
            println!("{}", to_hex(&rot.to_bytes().map_err(|e| e.to_string())?));
        }
        "verify-log" => {
            // Certificates and rotations in chain order; each item is told apart by its magic.
            let mut lc = light_client(a)?;
            let (mut certificates, mut rotations) = (0u64, 0u64);
            for (i, item) in a.rotations.iter().enumerate() {
                let bytes = load(item)?;
                let result = if bytes.starts_with(CERTIFICATE_MAGIC) {
                    let cert = CheckpointCertificate::from_bytes(&bytes)
                        .map_err(|e| format!("--item #{i}: {e}"))?;
                    certificates += 1;
                    lc.verify_checkpoint(&cert)
                } else if bytes.starts_with(ROTATION_MAGIC) {
                    let rot = EpochRotation::from_bytes(&bytes)
                        .map_err(|e| format!("--item #{i}: {e}"))?;
                    rotations += 1;
                    lc.apply_rotation(&rot)
                } else {
                    return Err(format!("--item #{i}: neither a certificate nor a rotation"));
                };
                if let Err(e) = result {
                    println!("{{\"valid\":false,\"index\":{i},\"error\":\"{e}\"}}");
                    return Ok(false);
                }
            }
            println!(
                "{{\"valid\":true,\"certificates\":{certificates},\"rotations\":{rotations},\"epoch\":{},\"epoch_key_id\":\"{}\"}}",
                lc.epoch(),
                to_hex(&lc.key().key_id())
            );
        }
        "verify-chain" => {
            let mut lc = light_client(a)?;
            for (i, r) in a.rotations.iter().enumerate() {
                let rot = EpochRotation::from_bytes(&load(r)?)
                    .map_err(|e| format!("--rotation #{i}: {e}"))?;
                if let Err(e) = lc.apply_rotation(&rot) {
                    println!(
                        "{{\"valid\":false,\"stage\":\"rotation\",\"index\":{i},\"error\":\"{e}\"}}"
                    );
                    return Ok(false);
                }
            }
            if a.single.contains_key("certificate") {
                let cert = CheckpointCertificate::from_bytes(&a.bytes("certificate")?)
                    .map_err(|e| format!("--certificate: {e}"))?;
                let result = lc.verify_checkpoint(&cert);
                report(&cert, &result);
                return Ok(result.is_ok());
            }
            println!(
                "{{\"valid\":true,\"epoch\":{},\"epoch_key_id\":\"{}\"}}",
                lc.epoch(),
                to_hex(&lc.key().key_id())
            );
        }
        "validator-set-hash" => {
            println!(
                "{}",
                to_hex(&validator_set(a.get("validator-set")?)?.hash())
            );
        }
        "member-check" => {
            let message = a.bytes("message")?;
            let set = validator_set(a.get("validator-set")?)?;
            let proof = finality_proof(a.get("finality-proof")?)?;
            match verify_finality(&message, &set, &a.array("validator-set-hash")?, &proof) {
                Ok(power) => {
                    eprintln!(
                        "finality verified: {power} of {} voting power",
                        set.total_power()
                    );
                    println!("{}", to_hex(&message));
                }
                Err(e) => {
                    eprintln!("refusing to sign: {e}");
                    return Ok(false);
                }
            }
        }
        "vote-message" => {
            println!(
                "{}",
                to_hex(&checkpoint(a)?.vote_message().map_err(|e| e.to_string())?)
            );
        }
        "member-check-v2" => {
            let cp = checkpoint(a)?;
            let set = validator_set(a.get("validator-set")?)?;
            let proof = finality_proof(a.get("finality-proof")?)?;
            match verify_finality_v2(&cp, &set, &proof) {
                Ok((root, power)) => {
                    eprintln!(
                        "finality verified: {power} of {} voting power",
                        set.total_power()
                    );
                    println!(
                        "{{\"vote_root\":\"{}\",\"power\":{power},\"total_power\":{}}}",
                        to_hex(&root),
                        set.total_power()
                    );
                }
                Err(e) => {
                    eprintln!("refusing to sign: {e}");
                    return Ok(false);
                }
            }
        }
        "open" => {
            let set = validator_set(a.get("validator-set")?)?;
            let proof = finality_proof(a.get("finality-proof")?)?;
            let votes = VoteSet::from_proof(set.validators.len() as u32, &proof)
                .map_err(|e| e.to_string())?;
            let index = u32::try_from(a.u64("index")?).map_err(|_| "--index too large")?;
            let opening = votes.open(index).map_err(|e| e.to_string())?;
            println!("{}", opening_json(&opening));
        }
        "verify-opening" => {
            let pk = a.key("public-key")?;
            let cert = CheckpointCertificate::from_bytes(&a.bytes("certificate")?)
                .map_err(|e| format!("--certificate: {e}"))?;
            let set = validator_set(a.get("validator-set")?)?;
            let opening = parse_opening(&read_json(a.get("opening")?)?)?;
            match cert.verify(&pk).and_then(|()| opening.verify(&cert, &set)) {
                Ok(vote) => println!(
                    "{{\"valid\":true,\"index\":{},\"voted\":{}}}",
                    opening.index,
                    vote.is_some()
                ),
                Err(e) => {
                    println!("{{\"valid\":false,\"error\":\"{e}\"}}");
                    return Ok(false);
                }
            }
        }
        "accountability" => {
            let pk = a.key("public-key")?;
            let set = validator_set(a.get("validator-set")?)?;
            let n = set.validators.len() as u32;
            let cert_a = CheckpointCertificate::from_bytes(&a.bytes("certificate-a")?)
                .map_err(|e| format!("--certificate-a: {e}"))?;
            let cert_b = CheckpointCertificate::from_bytes(&a.bytes("certificate-b")?)
                .map_err(|e| format!("--certificate-b: {e}"))?;
            let votes_a = VoteSet::from_proof(n, &finality_proof(a.get("votes-a")?)?)
                .map_err(|e| e.to_string())?;
            let votes_b = VoteSet::from_proof(n, &finality_proof(a.get("votes-b")?)?)
                .map_err(|e| e.to_string())?;
            match find_equivocations(&cert_a, &votes_a, &cert_b, &votes_b, &pk, &set) {
                Ok(found) => {
                    let power: u128 = found
                        .iter()
                        .map(|e| u128::from(set.validators[e.index as usize].power))
                        .sum();
                    let evidence: Vec<String> = found
                        .iter()
                        .map(|e| {
                            format!(
                                "{{\"index\":{},\"first\":{},\"second\":{}}}",
                                e.index,
                                opening_json(&e.first),
                                opening_json(&e.second)
                            )
                        })
                        .collect();
                    println!(
                        "{{\"equivocators\":[{}],\"power\":{power},\"total_power\":{},\"more_than_a_third\":{},\"evidence\":[{}]}}",
                        found.iter().map(|e| e.index.to_string()).collect::<Vec<_>>().join(","),
                        set.total_power(),
                        3 * power > set.total_power(),
                        evidence.join(",")
                    );
                }
                Err(e) => {
                    println!("{{\"error\":\"{e}\"}}");
                    return Ok(false);
                }
            }
        }
        "dev-keygen" => {
            eprintln!("warning: centralized development key; not a threshold key");
            let (_, pk) = dev::keypair(&a.array("seed")?);
            println!("{}", to_hex(&pk.0));
        }
        "dev-sign" => {
            eprintln!("warning: centralized development signer; not threshold signing");
            let (sk, _) = dev::keypair(&a.array("seed")?);
            println!("{}", to_hex(&dev::sign(&sk, &a.bytes("message")?)));
        }
        #[cfg(feature = "dytallix")]
        other if other.starts_with("dytallix-") => return dytallix_cli::run(other, a),
        other => return Err(format!("unknown command {other}")),
    }
    Ok(true)
}

/// The `dytallix-*` subcommands (Dytallix tower certificates; JSON in and out).
#[cfg(feature = "dytallix")]
mod dytallix_cli {
    use lattice_aggregation::dytallix::opening::{
        conflict_signers, double_signers, verify_certificate, ChainData, Opening, SignedVote,
    };
    use lattice_aggregation::dytallix::vote_root::{
        certificate_for, parse_block, parse_header, parse_validators, BlockIdFlag, Commit, Header,
        ValidatorSet,
    };
    use lattice_aggregation::dytallix::wire::{
        key_id, CertificateConflict, CheckpointCertificate as TowerCertificate, CommitteeRotation,
        PUBLIC_KEY_BYTES, SIGNATURE_BYTES, VERSION,
    };
    use serde_json::{json, Value};

    use super::{from_hex, load, read_json, to_hex, Args};

    struct Chain {
        header: Header,
        commit: Commit,
        validators: ValidatorSet,
    }

    impl Chain {
        fn data(&self) -> ChainData<'_> {
            ChainData {
                header: &self.header,
                commit: &self.commit,
                validators: &self.validators,
            }
        }
    }

    fn text(value: &str) -> Result<String, String> {
        let path = value.strip_prefix('@').unwrap_or(value);
        std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
    }

    fn header(a: &Args, suffix: &str) -> Result<Header, String> {
        let name = format!("header{suffix}");
        parse_header(&text(a.get(&name)?)?).map_err(|e| format!("--{name}: {e}"))
    }

    fn validators(a: &Args, suffix: &str) -> Result<ValidatorSet, String> {
        let name = format!("validators{suffix}");
        parse_validators(&text(a.get(&name)?)?).map_err(|e| format!("--{name}: {e}"))
    }

    fn chain(a: &Args, suffix: &str) -> Result<Chain, String> {
        let name = format!("block{suffix}");
        Ok(Chain {
            header: header(a, suffix)?,
            commit: parse_block(&text(a.get(&name)?)?).map_err(|e| format!("--{name}: {e}"))?,
            validators: validators(a, suffix)?,
        })
    }

    /// Bytes from hex, @FILE (raw or hex), or @FILE holding `{"encoded_hex": ...}`.
    fn encoded(a: &Args, name: &str) -> Result<Vec<u8>, String> {
        let value = a.get(name)?;
        if let Some(path) = value.strip_prefix('@') {
            let raw = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            if let Ok(Value::Object(o)) = serde_json::from_slice::<Value>(&raw) {
                return o
                    .get("encoded_hex")
                    .and_then(Value::as_str)
                    .and_then(from_hex)
                    .ok_or_else(|| format!("--{name}: JSON without a hex encoded_hex"));
            }
        }
        load(value).map_err(|e| format!("--{name}: {e}"))
    }

    fn certificate(a: &Args, name: &str) -> Result<TowerCertificate, String> {
        TowerCertificate::decode(&encoded(a, name)?).map_err(|e| format!("--{name}: {e}"))
    }

    fn index(a: &Args) -> Result<u32, String> {
        u32::try_from(a.u64("index")?).map_err(|_| "--index too large".to_string())
    }

    fn print(v: Value) {
        println!("{v}");
    }

    fn fail(e: impl std::fmt::Display) -> Result<bool, String> {
        print(json!({"valid": false, "error": e.to_string()}));
        Ok(false)
    }

    /// The certificate message a member derives from its own node's data.
    /// Any refusal (unparseable node data or a `certificate_for` refusal)
    /// prints `{"valid": false, "error"}` and exits 1.
    fn message(a: &Args, chain_id: &str) -> Result<bool, String> {
        let (epoch, height) = (a.u64("epoch")?, a.u64("height")?);
        let c = match chain(a, "") {
            Ok(c) => c,
            Err(e) => return fail(e),
        };
        let next = match (a.get("next-block"), a.get("next-validators")) {
            (Err(_), Err(_)) => None,
            (Ok(b), Ok(v)) => {
                let commit =
                    text(b).and_then(|t| parse_block(&t).map_err(|e| format!("--next-block: {e}")));
                let set = text(v).and_then(|t| {
                    parse_validators(&t).map_err(|e| format!("--next-validators: {e}"))
                });
                match (commit, set) {
                    (Ok(commit), Ok(set)) => Some((commit, set)),
                    (Err(e), _) | (_, Err(e)) => return fail(e),
                }
            }
            _ => return fail("--next-block and --next-validators go together"),
        };
        let block_hash = c.header.hash();
        let (message, r, _) = match certificate_for(
            chain_id,
            epoch,
            height,
            &block_hash,
            &c.header,
            &c.commit,
            &c.validators,
            next.as_ref().map(|(b, v)| (b, v)),
        ) {
            Ok(x) => x,
            Err(e) => return fail(e),
        };
        // certificate_for has checked one validator per entry, powers > 0
        let (mut total, mut certified) = (0u128, 0u128);
        for (sig, v) in c.commit.signatures.iter().zip(&c.validators.validators) {
            total += v.voting_power as u128;
            if sig.flag == BlockIdFlag::Commit {
                certified += v.voting_power as u128;
            }
        }
        print(json!({
            "valid": true,
            "chain_id": chain_id,
            "epoch": epoch,
            "height": height,
            "block_hash": to_hex(&block_hash),
            "vote_root": to_hex(&r),
            "message": to_hex(&message),
            "certified_power": certified.to_string(),
            "total_power": total.to_string(),
        }));
        Ok(true)
    }

    /// The 3,422 B certificate a member submits (Task 5 step 4): encoded from the fields it
    /// derived and the sigma it assembled, and printed only after it verifies under the key.
    fn assemble(a: &Args, chain_id: &str) -> Result<bool, String> {
        let (epoch, height) = (a.u64("epoch")?, a.u64("height")?);
        let block_hash: [u8; 32] = a.array("block-hash")?;
        let digest: [u8; 32] = a.array("digest")?;
        let key = a.bytes("public-key")?;
        let signature = a.bytes("signature")?;
        if signature.len() != SIGNATURE_BYTES {
            return fail(format!(
                "signature is {} bytes, not {SIGNATURE_BYTES}",
                signature.len()
            ));
        }
        let cert = TowerCertificate {
            version: VERSION,
            epoch,
            height,
            block_hash,
            digest,
            key_id: key_id(&key),
            signature,
        };
        if let Err(e) = verify_certificate(chain_id, &cert, &key) {
            return fail(e);
        }
        let encoded = cert.encode();
        print(json!({
            "valid": true,
            "key_id": to_hex(&cert.key_id),
            "encoded_hex": to_hex(&encoded),
        }));
        Ok(true)
    }

    /// The rotation `effective_epoch || new_key` names (Task 6), unsigned, and its message.
    fn rotation_fields(a: &Args, chain_id: &str) -> Result<(CommitteeRotation, Vec<u8>), String> {
        let effective_epoch = a.u64("effective-epoch")?;
        let new_key = a.bytes("new-key").map_err(|e| format!("--new-key: {e}"))?;
        if new_key.len() != PUBLIC_KEY_BYTES {
            return Err(format!(
                "new key is {} bytes, not {PUBLIC_KEY_BYTES}",
                new_key.len()
            ));
        }
        let rotation = CommitteeRotation {
            version: VERSION,
            effective_epoch,
            new_key,
            signer_key_id: [0; 32],
            signature: Vec::new(),
        };
        let message = rotation.message(chain_id).map_err(|e| e.to_string())?;
        Ok((rotation, message))
    }

    /// `committee-rotation/v1` message for `--effective-epoch` and `--new-key`, built only
    /// by `CommitteeRotation::message`. Any refusal (missing or non-u64 epoch, a key not
    /// 1,952 B, a chain id over u16) prints `{"valid": false, "error"}` and exits 1.
    fn rotation_message(a: &Args, chain_id: &str) -> Result<bool, String> {
        let (rotation, message) = match rotation_fields(a, chain_id) {
            Ok(x) => x,
            Err(e) => return fail(e),
        };
        print(json!({
            "valid": true,
            "effective_epoch": rotation.effective_epoch,
            "new_key_id": to_hex(&key_id(&rotation.new_key)),
            "message": to_hex(&message),
        }));
        Ok(true)
    }

    /// The 5,302 B rotation a member submits (Task 6 step 2), printed only after the
    /// signature verifies under `--signer-key` over the message for these fields.
    fn assemble_rotation(a: &Args, chain_id: &str) -> Result<bool, String> {
        let (mut rotation, message) = match rotation_fields(a, chain_id) {
            Ok(x) => x,
            Err(e) => return fail(e),
        };
        let (signer, signature) = match (a.bytes("signer-key"), a.bytes("signature")) {
            (Ok(k), Ok(s)) => (k, s),
            (Err(e), _) => return fail(format!("--signer-key: {e}")),
            (_, Err(e)) => return fail(format!("--signature: {e}")),
        };
        if signer.len() != PUBLIC_KEY_BYTES {
            return fail(format!(
                "signer key is {} bytes, not {PUBLIC_KEY_BYTES}",
                signer.len()
            ));
        }
        if signature.len() != SIGNATURE_BYTES {
            return fail(format!(
                "signature is {} bytes, not {SIGNATURE_BYTES}",
                signature.len()
            ));
        }
        if !lattice_aggregation::dytallix::verify(&signer, &message, &signature) {
            return fail("the signature does not verify under the signer key");
        }
        rotation.signer_key_id = key_id(&signer);
        rotation.signature = signature;
        print(json!({
            "valid": true,
            "signer_key_id": to_hex(&rotation.signer_key_id),
            "encoded_hex": to_hex(&rotation.encode()),
        }));
        Ok(true)
    }

    pub(super) fn run(cmd: &str, a: &Args) -> Result<bool, String> {
        let chain_id = a.get("chain-id")?;
        match cmd {
            "dytallix-message" => message(a, chain_id),
            "dytallix-assemble-certificate" => assemble(a, chain_id),
            "dytallix-rotation-message" => rotation_message(a, chain_id),
            "dytallix-assemble-rotation" => assemble_rotation(a, chain_id),
            "dytallix-open" => {
                let cert = certificate(a, "certificate")?;
                let c = chain(a, "")?;
                let opening = Opening::open(chain_id, &cert, c.data(), index(a)?)
                    .map_err(|e| e.to_string())?;
                print(opening.to_json());
                Ok(true)
            }
            "dytallix-verify-opening" => {
                let cert = certificate(a, "certificate")?;
                let key = a.bytes("public-key")?;
                let (h, v) = (header(a, "")?, validators(a, "")?);
                let opening = Opening::from_json(&read_json(a.get("opening")?)?)
                    .map_err(|e| e.to_string())?;
                let result = verify_certificate(chain_id, &cert, &key)
                    .and_then(|()| opening.verify(chain_id, &cert, &h, &v));
                match result {
                    Ok(vote) => {
                        print(json!({
                            "valid": true,
                            "index": opening.index,
                            "voted": vote.is_some(),
                            "vote": vote.as_ref().map(SignedVote::to_json),
                        }));
                        Ok(true)
                    }
                    Err(e) => fail(e),
                }
            }
            "dytallix-accountability" => {
                let key = a.bytes("public-key")?;
                if a.single.contains_key("conflict") || a.single.contains_key("certificate-a") {
                    conflict(a, chain_id, &key)
                } else {
                    double_sign(a, chain_id, &key)
                }
            }
            other => Err(format!("unknown command {other}")),
        }
    }

    fn double_sign(a: &Args, chain_id: &str, key: &[u8]) -> Result<bool, String> {
        let cert = certificate(a, "certificate")?;
        let c = chain(a, "")?;
        let votes = read_json(a.get("votes")?)?;
        let list = match &votes {
            Value::Array(l) => l,
            v => v
                .get("votes")
                .and_then(Value::as_array)
                .ok_or("--votes: a JSON array of votes, or {\"votes\": [...]}")?,
        };
        let evidence = list
            .iter()
            .map(SignedVote::from_json)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("--votes: {e}"))?;
        let found = match double_signers(chain_id, &cert, key, c.data(), &evidence) {
            Ok(f) => f,
            Err(e) => {
                print(json!({"error": e.to_string()}));
                return Ok(false);
            }
        };
        let total: u128 = c
            .validators
            .validators
            .iter()
            .map(|v| v.voting_power as u128)
            .sum();
        let power: u128 = found.iter().map(|d| d.voting_power as u128).sum();
        print(json!({
            "double_signers": found.iter().map(|d| d.index).collect::<Vec<_>>(),
            "addresses": found.iter().map(|d| to_hex(&d.validator_address)).collect::<Vec<_>>(),
            "power": power.to_string(),
            "total_power": total.to_string(),
            "more_than_a_third": 3 * power > total,
            "evidence": found.iter().map(|d| json!({
                "index": d.index,
                "address": to_hex(&d.validator_address),
                "certified": d.certified.to_json(),
                "conflicting": d.conflicting.to_json(),
            })).collect::<Vec<_>>(),
        }));
        Ok(true)
    }

    fn conflict(a: &Args, chain_id: &str, key: &[u8]) -> Result<bool, String> {
        let (first, second) = if a.single.contains_key("conflict") {
            let x = CertificateConflict::decode(&encoded(a, "conflict")?)
                .map_err(|e| format!("--conflict: {e}"))?;
            (x.first, x.second)
        } else {
            (
                certificate(a, "certificate-a")?,
                certificate(a, "certificate-b")?,
            )
        };
        let (ca, cb) = (chain(a, "-a")?, chain(a, "-b")?);
        let report = match conflict_signers(chain_id, &first, &second, key, ca.data(), cb.data()) {
            Ok(r) => r,
            Err(e) => {
                print(json!({"error": e.to_string()}));
                return Ok(false);
            }
        };
        let power: u128 = report.signers.iter().map(|s| s.voting_power as u128).sum();
        print(json!({
            "epoch": first.epoch,
            "heights": [report.heights.0, report.heights.1],
            "same_height": report.heights.0 == report.heights.1,
            "rounds": [report.rounds.0, report.rounds.1],
            "same_round": report.rounds.0 == report.rounds.1,
            "signers": report.signers.iter().map(|s| to_hex(&s.validator_address)).collect::<Vec<_>>(),
            "signed_both": report.signed_both.iter().map(|s| to_hex(&s.validator_address)).collect::<Vec<_>>(),
            "power": power.to_string(),
            "total_power": report.total_power.to_string(),
            "more_than_a_third": 3 * power > report.total_power,
            "evidence": report.signed_both.iter().map(|s| json!({
                "address": to_hex(&s.validator_address),
                "first": s.first.to_json(),
                "second": s.second.to_json(),
            })).collect::<Vec<_>>(),
        }));
        Ok(true)
    }
}

fn opening_json(o: &VoteOpening) -> String {
    let vote = o
        .vote
        .as_ref()
        .map_or("null".to_string(), |v| format!("\"{}\"", to_hex(v)));
    let path: Vec<String> = o
        .path
        .iter()
        .map(|d| format!("\"{}\"", to_hex(d)))
        .collect();
    format!(
        "{{\"index\":{},\"vote\":{vote},\"path\":[{}]}}",
        o.index,
        path.join(",")
    )
}

fn parse_opening(v: &serde_json::Value) -> Result<VoteOpening, String> {
    let index = v
        .get("index")
        .and_then(|i| i.as_u64())
        .and_then(|i| u32::try_from(i).ok())
        .ok_or("opening needs a u32 index")?;
    let vote = match v.get("vote") {
        Some(serde_json::Value::Null) | None => None,
        Some(_) => Some(hex_field(v, "vote")?),
    };
    let path = v
        .get("path")
        .and_then(|p| p.as_array())
        .ok_or("opening needs a path array")?
        .iter()
        .map(|d| {
            d.as_str()
                .and_then(from_hex)
                .and_then(|b| <[u8; 32]>::try_from(b.as_slice()).ok())
                .ok_or("path entries are 32-byte hex digests")
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(VoteOpening { index, vote, path })
}

fn light_client(a: &Args) -> Result<LightClient, String> {
    let lc = LightClient::new(
        a.chain_id()?,
        a.u64("genesis-epoch")?,
        a.key("genesis-key")?,
    )
    .map_err(|e| e.to_string())?;
    if !a.single.contains_key("certificate-version") {
        return Ok(lc);
    }
    let version = u8::try_from(a.u64("certificate-version")?)
        .map_err(|_| "--certificate-version must be 1 or 2")?;
    lc.with_certificate_version(version)
        .map_err(|e| e.to_string())
}

fn report(
    cert: &CheckpointCertificate,
    result: &Result<(), lattice_aggregation::checkpoint::CheckpointError>,
) {
    let c = &cert.checkpoint;
    let error = match result {
        Ok(()) => String::new(),
        Err(e) => format!(",\"error\":\"{e}\""),
    };
    println!(
        "{{\"valid\":{},\"chain_id\":\"{}\",\"epoch\":{},\"height\":{},\"block_hash\":\"{}\",\"epoch_key_id\":\"{}\"{error}}}",
        result.is_ok(),
        String::from_utf8_lossy(&c.chain_id).escape_default(),
        c.epoch,
        c.height,
        to_hex(&c.block_hash),
        to_hex(&cert.epoch_key_id),
    );
}

fn main() -> ExitCode {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let Some((cmd, rest)) = raw.split_first() else {
        eprintln!("usage: latagg-checkpoint <command> [--flag value]...  (see source header)");
        return ExitCode::from(2);
    };
    match Args::parse(rest).and_then(|a| run(cmd, &a)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}
