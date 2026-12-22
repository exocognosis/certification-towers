# Certification Towers

**Threshold ML-DSA (FIPS 204) checkpoints for proof-of-stake chains: one standard post-quantum signature per checkpoint, with per-validator accountability kept.**

## See Certification Towers in action

A live devnet is running. From any terminal, with no account or key:

```bash
curl http://46.62.244.174/devnet
```

```bash
curl http://2.30.133.80/committee
```

To follow it live, add `watch -n 30`, for example `watch -n 30 curl -s http://46.62.244.174/devnet`. For machine-readable output, use `/devnet.json` or `/committee.json`.

**`/devnet`: the blockchain.** A Dytallix proof-of-stake chain with four validators.
- **`height`:** each validator's latest block. All four should agree and grow by about one block every 1.3 s (`block rate`).
- **`tower: certified height`:** the last checkpoint covered by a Certification Towers certificate. A certificate is one standard ML-DSA-65 signature, about 3.5 KB, that stands in for the validators' individual post-quantum signatures, while committing to every vote under a 32-byte root. It moves up once per epoch of 5,500 blocks, about every two hours. It stays at 0 until the committee's first certificate.
- **`key`:** the fingerprint of the committee's public key, which the chain checks every certificate against.
- **`resources`:** the server's load, memory and disk.

**`/committee`: the signing committee.** Fifteen seats that jointly hold one ML-DSA key: each member holds a share, and no member holds the private key. In this demo all fifteen run on one server, so that server holds every share. It does not show the separation a real deployment needs.
- **`bootstrap`:** whether the committee has finished generating its key together. There is no trusted dealer.
- **`checkpoints`, `certified height` and `lag`:** how many certificates have been signed and how far certification trails the chain.
- **`attempts`:** the signing attempts inside the multi-party computation. ML-DSA rejects most attempts by design (rejection sampling), so a certificate usually takes several.

**What this is, and isn't.**
- It is a demonstration: one data centre in Helsinki, with all 15 seats on one machine.
- It is not a decentralised deployment, and not the configuration of the measured runs in the papers (60 seats across two data centres).
- The chain resets to block 0 at block 25,000, and the committee restarts on the fresh chain by itself.
- These addresses work until the servers are deleted on 29 December 2026.

Details: [docs/live-devnet.md](docs/live-devnet.md).

This repository holds the [papers](#papers), the Lean proofs, the analysis scripts and the measured run data behind them. Every derived number in the papers regenerates from here. Measured numbers regenerate from the run summaries in `data/`. What is not included is listed under *Measured data*. The implementation that produced the measured runs is in [`implementation/`](implementation/).

<p align="center"><img src="docs/protocol.svg" alt="Certification Towers protocol: validators vote; votes are committed under a Merkle root R; a committee signs one standard ML-DSA-65 signature inside an MPC; the certificate is verified, deaggregated and used to prune; blocks, checkpoints, epochs and keys form a tower." width="100%"></p>

Status: research preview. **No external cryptographic review yet.** Claims carry a status label: *proved*, *derived*, *measured*, *projected* or *open*.

## Papers

| Paper | Pages | What it is |
|---|---|---|
| **[Certification Towers: Pruning and Accountable Threshold Certificates for Post-Quantum Proof of Stake](papers/certification-towers-short.pdf)** | 13 | **Start here.** The revised paper, with every assumption stated inside the main theorem |
| [Certification Towers: Self-Similar Aggregation, Deaggregation and Pruning of Post-Quantum Lattice Signatures in Proof of Stake](papers/certification-towers-full.pdf) (full version) | 93 | All proofs and appendices, custody trees, two-speed finality and key setup |
| [Cascade Domination: Depth-Uniform Norm Bounds for Multi-Hop Aggregation of Lattice Multi-Signatures](papers/cascade-domination.pdf) | 11 | The cascade-domination result on its own, with Lemur+ parameters and latency |
| [Executive briefing](papers/executive-briefing.pdf) | 2 | Non-technical: the problem, what was built, what was shown, what is open |
| [Research briefing](papers/research-briefing.pdf) | 5 | Non-technical, for prospective partners: what Certification Towers is, how it works, where the research stands, and how to work with us |

LaTeX sources: [`papers/short/paper-short.tex`](papers/short/paper-short.tex), [`papers/full/paper.tex`](papers/full/paper.tex), [`papers/cascade/cascade.tex`](papers/cascade/cascade.tex) and [`papers/briefing/executive-briefing.tex`](papers/briefing/executive-briefing.tex). The research briefing has no LaTeX source; it is exported from an editable document. Build each with `tectonic -X compile <file>` in its folder. `numbers.tex` is generated by `./reproduce.sh`, so don't edit it by hand.

## Implementation

[`implementation/`](implementation/) is the committee-signing system the papers measure. It has four main parts:
- **Member daemon and coordinator** (Python).
- **ML-DSA-65 signing circuit** for MP-SPDZ, with dealerless key generation inside the MPC.
- **Certificate formats and the `latagg-checkpoint` CLI** (Rust).
- **Harnesses** for the one-host and multi-host runs, plus the CometBFT and Dytallix integrations.

Where to start:
- **Map:** [CLAIMS.md](implementation/CLAIMS.md) maps every measured claim and dataset to code path, entry point, commit and rerun command, and lists the known gaps as checked in the code.
- **Architecture:** one page in [ARCHITECTURE.md](implementation/ARCHITECTURE.md).
- **Build and demo:** in [implementation/README.md](implementation/README.md). `MP_SPDZ_ROOT=... ./implementation/demo/run_committee_demo.sh` runs a 3-seat committee on one machine. It does dealerless key generation, then signs one checkpoint in the MPC. An unmodified verifier accepts the result, and tampered copies are rejected.

Limits, stated plainly:
- **Commits differ from the snapshot.** `implementation/` is a snapshot of the development branch `core/v1` at `e573a79` (2026-12-10). The measured runs used earlier commits, named per run in CLAIMS.md (the rehearsals' commit is unknown).
- **Newer than the measurements.** Member-side κ_max and the re-key path (the verifier, the block producer and the members' re-key authorizations) are in this code, but no measured run used them. The live-chain runs (gate4, gate48) signed version-1 certificates, without the vote root R. The runs with supplied vote sets (gate24, gate63) used the version-2 path with R (`finality: mldsa-votes` in their `report.json`), but `data/` does not include their certificates. All networked runs used MP-SPDZ's default TLS 1.2 channels and AES-128-seeded PRNG; the post-quantum TLS and 256-bit-seed patches in this code are tested on one host only.
- **Chain code is public; the fleet is not.** The live-chain runs (gate4, gate48) ran on a Dytallix devnet built from [`DytallixHQ/dytallix@6886eb8`](https://github.com/DytallixHQ/dytallix/tree/towers/public-hooks) (branch `towers/public-hooks`), on cloud hosts. Their published summaries can be checked, but repeating the runs needs those hosts. The gate4 and gate48 verdicts recompute from the status trails in `data/` (see CLAIMS.md).

**Earlier system.** [exocognosis/cairn](https://github.com/exocognosis/cairn), archived, is the earlier system. It had two engines:
- **Committee:** flat, 2 to 6 equal-weight members, joint key generation, randomized signatures.
- **Tower:** 16 signers in 4 leaves, with a trusted dealer and a semi-honest or stand-in MPC.

cairn showed one standard ML-DSA-65 signature from a small committee across two hosts. This implementation superseded it: stake-weighted seat committees of 63 to 255 seats inside one honest-majority MPC, dealerless key setup, checkpoint certificates and live-chain certification. None of the measured runs in `data/` used cairn code.

---

## The problem

When proof-of-stake chains move to post-quantum signatures, they lose BLS aggregation.

- ML-DSA-65 signatures are 3,309 bytes, against 64 to 96 today, and they do not merge.
- A CometBFT-style chain with 180 validators stores about **603 KB of commit signatures per block**. At 6 s blocks that is **3.17 TB a year**, and it grows linearly with the validator count.
- A threshold signature can shrink this, but it names no signer. That breaks slashing and accountable safety.
- An MPC that signs ML-DSA runs rejection sampling. What it opens about the rejected attempts has to be shown harmless.

## What this work does

A committee signs **one standard FIPS 204 signature per finalized checkpoint** inside an honest-majority MPC. The signed message commits to every validator's individual vote under a 32-byte root.

- **Compatible.** Unmodified ML-DSA verifiers accept the signature.
- **Accountable.** Individual votes can be recovered and checked against the root, so equivocators can still be identified.
- **Smaller.** At K = 100, permanent storage is 43.7 bytes per block, against unaggregated commits:

  | Validators | Ratio against commits |
  |---:|---:|
  | 100 | 7,667× |
  | 180 | 13,801× |
  | 10,000 | 766,712× (unaggregated baseline) |

  Retention costs 182 GB at 180 validators. The saving is ≥10× from 11 validators upward. *[derived, Lean]*
- **Fails safe.** If the committee misses a checkpoint, the chain keeps running. Only pruning is delayed.

## Results

| # | Result | Status |
|---|---|---|
| 1 | **Opened rejections are simulatable.** The challenge seeds of rejected attempts can be simulated from the public key, classically and in the QROM. This rests on a per-key min-entropy bound of **1281.8 − 20d bits**, where d is computable from the public seed. d = 0 held for every key sampled. At d = 0 the simulation errors are below 2^-1150 (classical) and 2^-542 (QROM). | proved (classical ROM and QROM step); Lean |
| 2 | **Certified checkpoints.** Accountable safety, deaggregation, light-client soundness and the storage saving above. Unforgeability holds in a hybrid model, classical ROM, static corruption. | proved in hybrid model; Lean on VCV-io |
| 3 | **Cascade domination.** An honest-completeness bound for multi-hop lattice multi-signatures, dominated in even moments by a Gaussian with Mandelbrot-cascade variance. It admits depth-2 trees at 10^4 signers, where the triangle-inequality bound admits none. | proved; Lean (`ring_tree_bound`, `cascade_exists_rRec`) |
| 4 | **Live chain.** On a four-validator chain, a 60-seat committee on two hosts (Germany and US East, 49.7 ms one-way) certified **36 of 36** consecutive epochs of 2.0 to 2.8 h under one key. The 95% upper bound on the miss rate is 9.6%. | measured |

Lean: `lean/` (library `CertTowers`) has **375** theorems and `lean-games/` (game-based reductions on VCV-io) has **1,130**, as counted by the axiom audits `lean/AxiomAudit.lean` and `lean-games/Audit.lean`, which check every one uses only `propext`, `Classical.choice` and `Quot.sound`. Of these, 347 and 824 are written `theorem`/`lemma` declarations; the rest are equation lemmas Lean generates. `lean/CertTowers/GaussMoments.lean` adds 7 more, which the library root does not import, compiled and audited on their own. Neither tree contains `sorry` or `native_decide` outside comments. `scripts/lean_counts.py` recounts the written declarations and checks for `sorry`; the papers take all of these counts from `numbers.tex`, and the briefing's 1,512 is 375 + 7 + 1,130.

## What is not established

Read this before citing anything.

- **No external review** of the proofs or of the MPC protocol notes.
- **Idealized functionalities.** F_Key and F_Sign^leak are assumed, not proved realized beyond internal notes. Security is static, not adaptive. The composition is in the classical ROM except the rejected-attempt step.
- **One-hour epochs are not shown.** On-chain p95 exceeds an hour, because latency is set by 875 s scheduling windows. In gate4, 15 of 22 boundaries lost their first window to an absent member.
- **Scale.** No networked committee beyond 63 seats has been run. Sampled committees of 1,447 seats, and custody trees beyond one MPC, are untested.
- **Safeguards not in the tested system.** κ_max was enforced by the coordinator, not by the members. The re-key path is built and unit-tested but has never run on a chain; nothing yet decides that a key is lost or submits the re-key block, and the consensus node does not yet prune under the paper's rules, including never dropping re-key commits.
- `AUDIT.md` is the running inconsistency audit across papers and code. Every finding is tagged LIVE, FIXED or RESOLVED.

---

## Reproduce

```bash
./reproduce.sh          # Python 3.10+, numpy; a few minutes
```

This rewrites `papers/*/numbers.tex`, every file in `results/` and the gate4 and gate48 verdict files in `data/`. A clean `git status` afterwards means the published numbers reproduce. This was verified on the committed tree. `cascade_mc.py` is seeded, and `per_key_entropy.py` derives its 200 seeds deterministically from `--seed 0` (`--random` draws fresh ones).

Lean (elan; Mathlib v4.34.1 is fetched by Lake):

```bash
cd lean && lake exe cache get && lake build && lake env lean AxiomAudit.lean   # AUDIT theorems=375 nonstandard=0
lake env lean CertTowers/GaussMoments.lean                                    # the 7 separately checked theorems
cd ../lean-games && lake exe cache get && lake build && lake env lean Audit.lean   # VCV-io, pinned; AUDIT theorems=1130 nonstandard=0
```

## Where every number comes from

| Claim / table | Script | Input | Output |
|---|---|---|---|
| Every macro in the papers (sizes, ratios, bounds, probabilities) | `paper_numbers.py` | none: exact `Fraction` arithmetic | `papers/full/numbers.tex`, `results/paper_numbers.txt` |
| Three new results: cascade moments, min-entropy table, hint operator, ROM vs QROM simulation error | `new_results.py` | none | `results/new_results.txt` |
| Cascade moments, independent check | `cascade_mc.py` | Monte Carlo, numpy | `results/cascade_mc.txt` |
| Cascade vs hypercontractive (Bonami–Beckner) bound | `hypercontractive_compare.py`, `h1_bound.py` | none | `results/hypercontractive_compare.txt` |
| Per-key kernel dimension d over 200 seeds | `per_key_entropy.py 200 --seed 0` | deterministic ρ (SHAKE256 of the seed and index), ExpandA in pure Python | `results/per_key_entropy.txt` |
| Lean declaration counts; no `sorry` or `native_decide` | `lean_counts.py` | `lean/`, `lean-games/` | `results/lean_counts.txt`, `papers/*/numbers.tex` |
| Pooled per-attempt acceptance AccMeas = 66/390 | `pooled_acceptance.py` | `data/acceptance-pooled/attempts.csv` | `results/pooled_acceptance.txt` |
| Abort-adjusted signing deadline / κ_max (prop:deadline) | `deadline_abort.py` | measured acceptance | `results/deadline_abort.txt` |
| On-chain latency under 875 s windows; one-hour counterfactual | `cadence_model.py` | gate4 window counts | `results/cadence_model.txt` |
| Two-level prover tree cost per vote | `prover_profile.py` | none | `results/prover_profile.txt` |
| One-host committee runs, n = 63 to 255 | `desktop_night.py` | `data/desktop-2026-10-20/` | `results/desktop_night.txt` |
| Networked scaling model and out-of-sample check | `scale_model.py` | `data/desktop-2026-10-20/`, `data/gate-fleet/` | `results/scale_model.txt` |
| Acceptance rate, delay cost, p50/p95 per run | `rehearsal_numbers.py` | `data/gate-rehearsal/`, `data/gate-fleet/` | `results/rehearsal_numbers.txt` |
| Live-chain run gate4: 21/21 epochs, p50 1,591 s, p95 4,263 s, max 5,074 s | `implementation/scripts/gate/gate_verdict.py --epoch 8200 --need 24 --json` | `data/gate-fleet/gate4/devnet-status.jsonl` | `data/gate-fleet/gate4/verdict-need24.json` (recomputes identically) |
| Live-chain run gate48: 15/15 epochs, p50 1,622 s, p95 5,317 s | `implementation/scripts/gate/gate_verdict.py --epoch 5500 --need 15 --json` | `data/gate-fleet/gate48/devnet-status.jsonl` | `data/gate-fleet/gate48/verdict-need15.json` |
| Cascade: simulated aggregates, Lemur+ parameter port, latency estimate | `cascade/compare_lemma_vs_mc.py`, `cascade/lemur_multihop_params.py` (needs `LEMUR_PLUS_DIR`, Lemur+ at `8b9b1be`), `cascade/latency_measured.py` | the JSON files next to them | stdout; the port rewrites its JSON |
| LaBRADOR proof-size re-estimate | `labrador/reestimate.py` | none | see the script header |

### Statistical treatment

The scripts apply these transformations, listed here so none is hidden:

- **Repeats.** Medians over 3 runs per (n, mode). The spread is reported as the min–max range and as % of the median. Change against the no-binding baseline is reported in rounds, MB and wall-time %. *(desktop_night §1)*
- **Per-phase fits.** Ordinary least squares in n for rounds and MB per party, with the maximum absolute residual reported. Phase a grows 5 rounds per member (MA) and 3 (SH); phases b and key are flat. Extrapolations to n = 1,447 and 1,701 are labeled with their distance beyond the largest measured n (5.7× and 6.7×). *(desktop_night §2)*
- **Random vs audit mode.** Real rejection sampling is compared with forced acceptance at n = 63. *(desktop_night §3)*
- **Delay cost.** Extra seconds per attempt against a zero-delay base with the same S, divided by the fitted round count, give a per-round cost against the injected one-way delay. *(desktop_night §4, rehearsal_numbers)*
- **Acceptance rate.** p = certificates / attempts, which is the geometric MLE because each certificate ends at its first accept. It is reported with a **Wilson 95% interval**, per run and pooled. The fleet runs in `data/` pool to 48/215 = 0.223 [0.173, 0.284]. The paper's AccMeas = 0.169 pools the 390 logged attempts (66 runs, one accept each, deduplicated by c̃) in `data/acceptance-pooled/attempts.csv`; `pooled_acceptance.py` checks the count.
- **Latency.** p50, p95 and max per run. Pass/fail is evaluated on p95 ≤ epoch/2.
- **Networked model.** Two equations and two unknowns per phase (compute and per-round cost), calibrated on gate24 and gate63, then **checked out of sample** on gate4, which the fit did not use. Projections and a prediction band are labeled *projected*. *(scale_model)*
- **Cadence.** Window-scheduling latency is modeled as a geometric number of 875 s windows, k ~ Geom(q). q is estimated as 21/36 or 21/51 and also run at its Wilson lower bound. The model is compared against measured p50/p95/max. *(cadence_model)*
- **Live miss rate.** 0 misses in 36 epochs gives a 95% upper bound of 9.6%.
- **Cascade.** The exact moment recursion r_h(p) = E[Z_h^p] is checked for p ≤ 8 against a Monte Carlo resampling of the normalized χ² cascade. The Kahane–Peyrière depth-uniformity thresholds are listed per p.
- **Min-entropy.** The tail Pr[d ≥ k] is exact. The sampled d histogram (all 200 deterministic seeds: d = 0) is reported, not extrapolated.

### Measured data in `data/`

| Directory | Run | Contents |
|---|---|---|
| `desktop-2026-10-20/` | One 64-thread host, loopback, n = 63 to 255, semi-honest and malicious-with-abort, audit and random modes | per-run JSON, `results.jsonl`, `round_cost.jsonl`, logs |
| `gate-rehearsal/` | One host, n = 15, 0 and 50 ms injected delay, S = 1 and S = 4, 24 certificates each | `summary.json` per run |
| `gate-fleet/{gate24,gate63,step6}` | Two hosts (fsn1 ↔ ash), dealerless key, malicious-with-abort | `fleet.json` (host IPs removed), `report.json`, `summary.json`, `acceptance.json` |
| `gate-fleet/gate4/` | Live four-validator chain, 60 seats, 21 consecutive epochs certified | verdict JSON, chain status trail (heights and certified height over time), `fleet.json` |
| `gate-fleet/gate48/` | Live four-validator chain, 60 seats, 15 consecutive epochs certified (run 2) | verdict JSON, chain status trail (heights, certified height and key id over time; no host addresses) |
| `acceptance-pooled/` | Every committee attempt with a logged accept bit, 2026-10-01 to 11-03, one host, n = 3 to 63 | `attempts.csv`: run label, n, protocol, attempt index, accept bit, c̃ prefix |

**Not included:**
- The raw multi-GB host archives. The scripts read only the summaries above.
- The Dytallix chain itself. It is public at [`DytallixHQ/dytallix@6886eb8`](https://github.com/DytallixHQ/dytallix/tree/towers/public-hooks); `implementation/` holds the committee side.

## Layout

```
papers/        PDFs at top level; LaTeX sources in full/ short/ cascade/ briefing/
lean/          CertTowers Lake library (algebra, cascade, min-entropy, storage, quorum, certificates)
lean-games/    Game-based security reductions on VCV-io (rejection, QROM, composition, epochs)
scripts/       Every computation behind every number (cascade/: the cascade paper's Lemur+ port and checks)
data/          Measured run summaries the scripts read
results/       Script outputs, committed so a reader can diff a rerun
AUDIT.md       Inconsistency audit: LIVE / FIXED / RESOLVED
reproduce.sh   Regenerate results/ and numbers.tex
implementation/  The committee-signing system: code, harnesses, demo, claims map (CLAIMS.md)
```

## Citation

Rick Glenn. *Certification Towers: Self-Similar Aggregation, Deaggregation and Pruning of Post-Quantum Lattice Signatures in Proof of Stake.* Preprint, December 2026. https://github.com/exocognosis/certification-towers. See `CITATION.cff`.

## License

Code (`scripts/`, `lean/`, `lean-games/`, `implementation/`): MIT. MP-SPDZ-derived code in `implementation/mpc/` keeps MP-SPDZ's BSD 3-Clause license ([NOTICE](implementation/mpc/NOTICE.md)). Papers, data, results and documentation: CC BY 4.0. See `LICENSE`. Security reports: [SECURITY.md](SECURITY.md).
