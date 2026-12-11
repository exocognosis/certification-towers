//! Reference and verifier CLI for the committee-signing prototype.
//!
//! The prototype runs a whole ML-DSA-65 signing attempt inside an honest-majority
//! MP-SPDZ committee (`mpc/Programs/Source/mldsa65_sign_attempt.mpc`). This
//! binary gives its orchestrator three things, all from existing library code:
//!
//!   * `keygen --seed <hex32>`: the trusted-dealer key (`keygen_from_seed`) as
//!     JSON. The orchestrator splits `s1` and `s2` into per-party additive
//!     shares; nothing else in the prototype sees them whole.
//!   * `sign --seed <hex32> --message <hex> --rnd <hex32>`: the reference
//!     FIPS 204 hedged signature (`sign_internal_empty_ctx`), used only by
//!     audit-mode tests that compare the MPC byte for byte.
//!   * `verify --public-key <hex> --message <hex> --signature <hex>`: the
//!     independent RustCrypto `ml-dsa` verifier (`verify_standard`).
//!
//! The trusted dealer makes this a research prototype: it is not a dealerless
//! or no-single-secret path.

#[cfg(not(feature = "raw-real-mldsa"))]
fn main() {
    eprintln!(
        "committee_signing_reference requires the raw-real-mldsa feature; \
         re-run with `cargo run --features raw-real-mldsa --bin committee_signing_reference`"
    );
    std::process::exit(2);
}

#[cfg(feature = "raw-real-mldsa")]
fn main() {
    if let Err(error) = cli::run(std::env::args().skip(1).collect()) {
        eprintln!("committee_signing_reference: {error}");
        std::process::exit(1);
    }
}

#[cfg(feature = "raw-real-mldsa")]
mod cli {
    use std::collections::HashMap;

    use lattice_aggregation::{
        backend::Mldsa65Backend, keygen_from_seed, sign_internal_empty_ctx, Poly,
        RealMldsa65Backend, ThresholdPublicKey, ThresholdSignature,
    };

    type CliResult<T> = Result<T, String>;

    pub fn run(args: Vec<String>) -> CliResult<()> {
        let (command, rest) = args
            .split_first()
            .ok_or("usage: committee_signing_reference <keygen|sign|verify> [flags]")?;
        let flags = parse_flags(rest)?;
        match command.as_str() {
            "keygen" => keygen(&flags),
            "sign" => sign(&flags),
            "verify" => verify(&flags),
            other => Err(format!("unknown command {other}")),
        }
    }

    fn parse_flags(rest: &[String]) -> CliResult<HashMap<String, String>> {
        let mut flags = HashMap::new();
        let mut iter = rest.iter();
        while let Some(flag) = iter.next() {
            let name = flag
                .strip_prefix("--")
                .ok_or_else(|| format!("expected a --flag, got {flag}"))?;
            let value = iter
                .next()
                .ok_or_else(|| format!("missing value for --{name}"))?;
            flags.insert(name.to_string(), value.clone());
        }
        Ok(flags)
    }

    fn hex_flag(flags: &HashMap<String, String>, name: &str) -> CliResult<Vec<u8>> {
        let value = flags.get(name).ok_or_else(|| format!("missing --{name}"))?;
        hex_decode(value).ok_or_else(|| format!("--{name}: not valid hex"))
    }

    fn hex_encode(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn hex_decode(text: &str) -> Option<Vec<u8>> {
        if !text.len().is_multiple_of(2) {
            return None;
        }
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(text.get(i..i + 2)?, 16).ok())
            .collect()
    }

    fn seed32(flags: &HashMap<String, String>, name: &str) -> CliResult<[u8; 32]> {
        hex_flag(flags, name)?
            .try_into()
            .map_err(|_| format!("--{name} must be 32 bytes"))
    }

    fn polys_json(polys: &[Poly]) -> String {
        let rows: Vec<String> = polys
            .iter()
            .map(|p| {
                let coeffs: Vec<String> = p.coeffs.iter().map(|c| c.to_string()).collect();
                format!("[{}]", coeffs.join(","))
            })
            .collect();
        format!("[{}]", rows.join(","))
    }

    fn keygen(flags: &HashMap<String, String>) -> CliResult<()> {
        let secret = keygen_from_seed(&seed32(flags, "seed")?)
            .map_err(|error| format!("keygen: {error:?}"))?;
        println!(
            "{{\"public_key\":\"{}\",\"rho\":\"{}\",\"tr\":\"{}\",\"s1\":{},\"s2\":{},\"t0\":{}}}",
            hex_encode(&secret.public_key.0),
            hex_encode(&secret.rho),
            hex_encode(&secret.tr),
            polys_json(&secret.s1),
            polys_json(&secret.s2),
            polys_json(&secret.t0),
        );
        Ok(())
    }

    fn sign(flags: &HashMap<String, String>) -> CliResult<()> {
        let secret = keygen_from_seed(&seed32(flags, "seed")?)
            .map_err(|error| format!("keygen: {error:?}"))?;
        let message = hex_flag(flags, "message")?;
        let rnd = seed32(flags, "rnd")?;
        let (signature, _z, attempts) = sign_internal_empty_ctx(&secret, &message, &rnd)
            .map_err(|error| format!("sign: {error:?}"))?;
        println!(
            "{{\"signature\":\"{}\",\"attempt_counter\":{}}}",
            hex_encode(&signature.0),
            attempts
        );
        Ok(())
    }

    fn verify(flags: &HashMap<String, String>) -> CliResult<()> {
        let public_key = ThresholdPublicKey(
            hex_flag(flags, "public-key")?
                .try_into()
                .map_err(|_| "--public-key has the wrong length".to_string())?,
        );
        let signature = ThresholdSignature(
            hex_flag(flags, "signature")?
                .try_into()
                .map_err(|_| "--signature has the wrong length".to_string())?,
        );
        let message = hex_flag(flags, "message")?;
        let accepted = RealMldsa65Backend::verify_standard(&public_key, &message, &signature)
            .map_err(|error| format!("verify: {error:?}"))?;
        println!("{{\"verified\":{accepted}}}");
        if accepted {
            Ok(())
        } else {
            Err("signature rejected by the standard verifier".to_string())
        }
    }
}
