//! Churn demo: validators replaced between signing epochs, in a custody tree that
//! holds a real ML-DSA-65 key.
//!
//! The key's secret vectors (s1, s2: 2,816 coefficients) are dealt coefficient by
//! coefficient down a custody tree (default (45,45,5), 10,125 validators). Each epoch
//! replaces validators with `replace_leaf`, then checks, for every replacement:
//!
//! - which validators' shares changed, measured by comparing every share before and
//!   after (the claim: only the k_L = 5 holders of the replaced leaf's bottom gadget);
//! - that the departed validator's old share no longer interpolates its gadget
//!   (on the first 16 coefficients).
//!
//! At the end of each epoch an audit reconstructs (s1, s2) from an authorized set that
//! includes every new holder, recomputes the public key (it must be byte-identical to
//! the original), signs "checkpoint epoch <e>" and verifies the signature with the
//! RustCrypto verifier against the original public key.
//!
//! Scope (internal, unreviewed): one process, no network. The audit reconstruction is a
//! test of the custodied key only; in the design the key is never reconstructed, and the
//! handover from the custody tree to the signing committee (roadmap M4) is not built.
//! The flat-Shamir figure is structural (resharing gives every holder a new share), not
//! a run. K (the signing seed) is not custodied; the audit signs hedged with a fresh rnd.
//!
//! ```text
//! custody_churn_demo [--seed HEX32] [--shape 45,45,5] [--epochs 10] [--per-epoch 10]
//!                    [--out churn.json]
//! ```

#[cfg(not(feature = "raw-real-mldsa"))]
fn main() {
    eprintln!("custody_churn_demo needs --features raw-real-mldsa");
    std::process::exit(2);
}

#[cfg(feature = "raw-real-mldsa")]
fn main() {
    if let Err(error) = demo::run(std::env::args().skip(1).collect()) {
        eprintln!("custody_churn_demo: {error}");
        std::process::exit(1);
    }
}

#[cfg(feature = "raw-real-mldsa")]
mod demo {
    use std::collections::{BTreeSet, HashMap};
    use std::time::Instant;

    use lattice_aggregation::backend::Mldsa65Backend;
    use lattice_aggregation::custody_tree::{
        composition_coefficients, deal, gadget_value, reconstruct, replace_leaf, CoefficientSource,
        PrimeField, ShakeSource, TreeShape,
    };
    use lattice_aggregation::{
        expanded_secret_from_parts, keygen_from_seed, sign_internal_empty_ctx, Poly,
        RealMldsa65Backend,
    };

    const L: usize = 5;
    const K: usize = 6;
    const N: usize = 256;
    /// Coefficients per replacement on which the departed share is tried.
    const REVOCATION_SAMPLE: usize = 16;

    type DemoResult<T> = Result<T, String>;

    struct Args {
        seed: [u8; 32],
        shape: Vec<usize>,
        epochs: usize,
        per_epoch: usize,
        out: Option<String>,
    }

    fn parse(args: Vec<String>) -> DemoResult<Args> {
        let mut flags = HashMap::new();
        let mut it = args.into_iter();
        while let Some(flag) = it.next() {
            let name = flag
                .strip_prefix("--")
                .ok_or(format!("unexpected argument {flag}"))?;
            let value = it.next().ok_or(format!("--{name} needs a value"))?;
            flags.insert(name.to_string(), value);
        }
        let seed_hex = flags.remove("seed").unwrap_or_else(|| "11".repeat(32));
        let bytes: Vec<u8> = (0..seed_hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(seed_hex.get(i..i + 2).unwrap_or("x"), 16))
            .collect::<Result<_, _>>()
            .map_err(|_| "--seed is not hex".to_string())?;
        let seed: [u8; 32] = bytes
            .try_into()
            .map_err(|_| "--seed must be 32 bytes".to_string())?;
        let shape = flags
            .remove("shape")
            .unwrap_or_else(|| "45,45,5".into())
            .split(',')
            .map(|a| {
                a.trim()
                    .parse::<usize>()
                    .map_err(|_| "--shape: comma-separated arities".to_string())
            })
            .collect::<DemoResult<Vec<_>>>()?;
        let num = |flags: &mut HashMap<String, String>,
                   name: &str,
                   default: usize|
         -> DemoResult<usize> {
            flags.remove(name).map_or(Ok(default), |v| {
                v.parse().map_err(|_| format!("--{name}: a number"))
            })
        };
        let epochs = num(&mut flags, "epochs", 10)?;
        let per_epoch = num(&mut flags, "per-epoch", 10)?;
        let out = flags.remove("out");
        if let Some(extra) = flags.keys().next() {
            return Err(format!("unknown flag --{extra}"));
        }
        Ok(Args {
            seed,
            shape,
            epochs,
            per_epoch,
            out,
        })
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn sha256_hex(bytes: &[u8]) -> String {
        use sha2::{Digest, Sha256};
        hex(&Sha256::digest(bytes))
    }

    pub fn run(args: Vec<String>) -> DemoResult<()> {
        let args = parse(args)?;
        let shape = TreeShape::new(&args.shape).map_err(|e| format!("shape: {e}"))?;
        let field = PrimeField::mldsa();
        let validators = shape.leaf_count();
        let k_leaf = shape.leaf_arity();
        let mut src = ShakeSource::new(&[b"churn-demo".as_slice(), &args.seed].concat());

        let secret = keygen_from_seed(&args.seed).map_err(|e| format!("keygen: {e:?}"))?;
        let public_key = secret.public_key.0.to_vec();
        let coefficients: Vec<u32> = secret
            .s1
            .iter()
            .chain(secret.s2.iter())
            .flat_map(|p| p.coeffs.iter().map(|&c| c as u32))
            .collect();
        println!(
            "Custody tree {:?}: {} validators, bottom gadgets of {} (churn claim: {} shares per replaced validator)",
            args.shape, validators, k_leaf, k_leaf
        );
        println!(
            "ML-DSA-65 key from seed {}...: public key sha256 {}",
            &hex(&args.seed)[..8],
            &sha256_hex(&public_key)[..16]
        );

        let t0 = Instant::now();
        // shares[c][v]: validator v's share of coefficient c
        let mut shares: Vec<Vec<u32>> = coefficients
            .iter()
            .map(|&c| deal(&shape, field, c, &mut src))
            .collect::<Result<_, _>>()
            .map_err(|e| format!("deal: {e}"))?;
        let deal_s = t0.elapsed().as_secs_f64();
        println!(
            "Dealt {} coefficients to {} validators in {:.1} s",
            coefficients.len(),
            validators,
            deal_s
        );
        println!();
        println!("| epoch | replaced | shares changed per replacement (min-max) | flat Shamir (structural, not run) | old shares revoked | public key unchanged | signature verified |");
        println!("|---|---|---|---|---|---|---|");

        let mut epochs_json = Vec::new();
        let mut all_ok = true;
        let mut total_replacements = 0usize;
        let mut max_changed = 0usize;
        for epoch in 1..=args.epochs {
            let te = Instant::now();
            let mut replaced = BTreeSet::new();
            while replaced.len() < args.per_epoch.min(validators) {
                replaced.insert(src.next_coefficient(field) as usize % validators);
            }
            let mut changed_counts = Vec::new();
            let mut revoked_all = true;
            let mut contained_all = true;
            for &leaf in &replaced {
                let before: Vec<u32> = shares.iter().flat_map(|c| c.iter().copied()).collect();
                let block: Vec<usize> = shape
                    .sibling_block(leaf)
                    .map_err(|e| e.to_string())?
                    .collect();
                let old_share: Vec<u32> = shares.iter().map(|c| c[leaf]).collect();
                let mut touched = Vec::new();
                for c in shares.iter_mut() {
                    let report = replace_leaf(&shape, field, c, leaf, &mut src)
                        .map_err(|e| e.to_string())?;
                    touched = report.touched;
                }
                // measured: every validator whose share of any coefficient changed
                let mut changed = BTreeSet::new();
                for (i, (&b, &a)) in before
                    .iter()
                    .zip(shares.iter().flat_map(|c| c.iter()))
                    .enumerate()
                {
                    if b != a {
                        changed.insert(i % validators);
                    }
                }
                contained_all &=
                    changed.iter().all(|v| touched.contains(v)) && changed.contains(&leaf);
                changed_counts.push(changed.len());
                // the departed holder's old share with two new sibling shares
                let others: Vec<usize> = block.iter().copied().filter(|&b| b != leaf).collect();
                let set = [leaf, others[0], others[1]];
                // (a stale share interpolates correctly with probability 1/q per coefficient)
                for (c, coeff_shares) in shares.iter().enumerate().take(REVOCATION_SAMPLE) {
                    let good = gadget_value(&shape, field, coeff_shares, &set)
                        .map_err(|e| e.to_string())?;
                    let mut stale = coeff_shares.clone();
                    stale[leaf] = old_share[c];
                    let bad =
                        gadget_value(&shape, field, &stale, &set).map_err(|e| e.to_string())?;
                    if bad == good {
                        revoked_all = false;
                    }
                }
            }
            total_replacements += replaced.len();

            // audit: an authorized set holding every new share, about 2/3 of the validators
            let mut members: Vec<bool> = (0..validators)
                .map(|_| !src.next_coefficient(field).is_multiple_of(3))
                .collect();
            for &leaf in &replaced {
                members[leaf] = true;
            }
            let coeffs = composition_coefficients(&shape, field, &members)
                .map_err(|e| e.to_string())?
                .ok_or("the audit set is not authorized")?;
            let recovered: Vec<u32> = shares
                .iter()
                .map(|c| reconstruct(field, c, &coeffs))
                .collect();
            let key_recovered = recovered == coefficients;
            let mut polys = [Poly::zero(); L + K];
            for (i, p) in polys.iter_mut().enumerate() {
                for j in 0..N {
                    p.coeffs[j] = recovered[i * N + j] as i32;
                }
            }
            let s1: [Poly; L] = polys[..L].try_into().expect("L polynomials");
            let s2: [Poly; K] = polys[L..].try_into().expect("K polynomials");
            // K is not custodied: sign hedged, with K = 0 and a fresh rnd
            let audit = expanded_secret_from_parts(secret.rho, [0u8; 32], s1, s2)
                .map_err(|e| format!("public key: {e:?}"))?;
            let pk_unchanged = audit.public_key.0.as_slice() == public_key.as_slice();
            let message = format!("checkpoint epoch {epoch}");
            let mut rnd = [0u8; 32];
            for chunk in rnd.chunks_mut(4) {
                chunk.copy_from_slice(&src.next_coefficient(field).to_le_bytes());
            }
            let (signature, _, _) = sign_internal_empty_ctx(&audit, message.as_bytes(), &rnd)
                .map_err(|e| format!("sign: {e:?}"))?;
            let verified = RealMldsa65Backend::verify_standard(
                &secret.public_key,
                message.as_bytes(),
                &signature,
            )
            .map_err(|e| format!("verify: {e:?}"))?;

            let (lo, hi) = (
                *changed_counts.iter().min().unwrap_or(&0),
                *changed_counts.iter().max().unwrap_or(&0),
            );
            max_changed = max_changed.max(hi);
            let ok = contained_all
                && hi <= k_leaf
                && revoked_all
                && key_recovered
                && pk_unchanged
                && verified;
            all_ok &= ok;
            println!(
                "| {epoch} | {} | {lo}-{hi} of {validators} | {validators} of {validators} | {} | {} | {} |",
                replaced.len(),
                if revoked_all { "yes" } else { "NO" },
                if pk_unchanged && key_recovered { "yes" } else { "NO" },
                if verified { "yes" } else { "NO" },
            );
            epochs_json.push(format!(
                "{{\"epoch\":{epoch},\"replaced\":{:?},\"shares_changed\":{:?},\"changed_within_gadget\":{contained_all},\
\"old_shares_revoked\":{revoked_all},\"key_recovered\":{key_recovered},\"public_key_unchanged\":{pk_unchanged},\
\"message\":\"{message}\",\"signature_sha256\":\"{}\",\"rustcrypto_verified\":{verified},\"audit_set_size\":{},\
\"wall_s\":{:.2}}}",
                replaced.iter().collect::<Vec<_>>(),
                changed_counts,
                sha256_hex(&signature.0),
                members.iter().filter(|&&m| m).count(),
                te.elapsed().as_secs_f64()
            ));
        }
        println!();
        println!(
            "{} validators replaced over {} epochs; at most {} of {} validators' shares changed per replacement \
(flat Shamir resharing, structural: all {}). {}",
            total_replacements,
            args.epochs,
            max_changed,
            validators,
            validators,
            if all_ok { "All checks passed." } else { "SOME CHECKS FAILED." }
        );
        let report = format!(
            "{{\"demo\":\"custody-churn\",\"label\":\"internal, unreviewed; single process; audit reconstruction only\",\
\"shape\":{:?},\"validators\":{validators},\"leaf_arity\":{k_leaf},\"coefficients\":{},\"public_key_sha256\":\"{}\",\
\"deal_s\":{deal_s:.2},\"epochs\":[{}],\"replacements\":{total_replacements},\"max_shares_changed\":{max_changed},\
\"flat_shamir_shares_changed_structural\":{validators},\"all_checks_passed\":{all_ok},\"wall_s\":{:.2}}}",
            args.shape,
            coefficients.len(),
            sha256_hex(&public_key),
            epochs_json.join(","),
            t0.elapsed().as_secs_f64()
        );
        if let Some(path) = args.out {
            std::fs::write(&path, report + "\n").map_err(|e| format!("{path}: {e}"))?;
            println!("Report: {path}");
        }
        if all_ok {
            Ok(())
        } else {
            Err("a churn check failed".into())
        }
    }
}
