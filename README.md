# Certification Towers

**Threshold ML-DSA (FIPS 204) checkpoints for proof-of-stake chains: one standard post-quantum signature per checkpoint, with per-validator accountability kept.**

This repository holds the papers, the Lean proofs, the analysis scripts and the measured run data behind them. Every derived number in the papers regenerates from here. Measured numbers regenerate from the run summaries in `data/`. What is not included is listed under *Measured data*. The implementation that produced the measured runs is in [`implementation/`](implementation/).

<p align="center"><img src="docs/protocol.svg" alt="Certification Towers protocol: validators vote; votes are committed under a Merkle root R; a committee signs one standard ML-DSA-65 signature inside an MPC; the certificate is verified, deaggregated and used to prune; blocks, checkpoints, epochs and keys form a tower." width="100%"></p>

Status: research preview. **No external cryptographic review yet.** Claims carry a status label: *proved*, *derived*, *measured*, *projected* or *open*.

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
- **Newer than the measurements.** Member-side κ_max, version 2 certificates with the vote root, and the re-key producer are in this code, but no measured run used them.
- **Chain code is public; the fleet is not.** The live-chain runs (gate4, gate48) ran on a Dytallix devnet built from [`DytallixHQ/dytallix@6886eb8`](https://github.com/DytallixHQ/dytallix/tree/towers/public-hooks) (branch `towers/public-hooks`), on cloud hosts. Their published summaries can be checked, but repeating the runs needs those hosts. The gate4 verdict recomputes from `data/` (see CLAIMS.md).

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
| 3 | **Cascade domination.** An honest-completeness bound for multi-hop lattice multi-signatures, dominated in even moments by a Gaussian with Mandelbrot-cascade variance. It admits depth-2 trees at 10^4 signers, where the triangle-inequality bound admits none. | proved; Lean (`tree_bound`) |
| 4 | **Live chain.** On a four-validator chain, a 60-seat committee on two hosts (Germany and US East, 49.7 ms one-way) certified **36 of 36** consecutive epochs of 2.0 to 2.8 h under one key. The 95% upper bound on the miss rate is 9.6%. | measured |

Lean: `lean/` (library `CertTowers`, 347 `theorem`/`lemma` declarations) and `lean-games/` (game-based reductions on VCV-io, 824). Neither tree contains `sorry` or `native_decide` in source. `lean/Axioms.lean` and `lean-games/Audit.lean` print each main result's axioms. The executive briefing's "about 1,500 theorems" is a broader count, and the figures here are the grep counts of the committed sources.

## What is not established

Read this before citing anything.

- **No external review** of the proofs or of the MPC protocol notes.
- **Idealized functionalities.** F_Key and F_Sign^leak are assumed, not proved realized beyond internal notes. Security is static, not adaptive. The composition is in the classical ROM except the rejected-attempt step.
- **One-hour epochs are not shown.** On-chain p95 exceeds an hour, because latency is set by 875 s scheduling windows. In gate4, 15 of 22 boundaries lost their first window to an absent member.
- **Scale.** No networked committee beyond 63 seats has been run. Sampled committees of 1,447 seats, and custody trees beyond one MPC, are untested.
- **Safeguards not in the tested system.** κ_max was enforced by the coordinator, not by the members. The re-key producer and the members' signing of re-key authorizations have no code yet.
- `AUDIT.md` is the running inconsistency audit across papers and code. Every finding is tagged LIVE, FIXED or RESOLVED.

---

## Read

| File | What it is |
|---|---|
| [`papers/executive-briefing.pdf`](papers/executive-briefing.pdf) | 2 pages, non-technical: the problem, what was built, what was shown, what is open |
| [`papers/certification-towers-short.pdf`](papers/certification-towers-short.pdf) | 13 pages. **Start here.** The revised paper, with every assumption stated inside the main theorem |
| [`papers/certification-towers-full.pdf`](papers/certification-towers-full.pdf) | 92 pages. Full version, with all proofs, appendices, custody trees, two-speed finality and key setup |
| [`papers/cascade-domination.pdf`](papers/cascade-domination.pdf) | 11 pages. The cascade-domination result on its own, with Lemur+ parameters and latency |

The LaTeX sources are in `papers/{full,short,cascade,briefing}/`. Build them with `tectonic -X compile paper.tex`. `numbers.tex` is generated, so don't edit it by hand.

## Reproduce

```bash
./reproduce.sh          # Python 3.10+, numpy; a few minutes
```

This rewrites `papers/*/numbers.tex` and every file in `results/`. A clean `git status` afterwards means the published numbers reproduce. This was verified on the committed tree. `cascade_mc.py` is seeded. `per_key_entropy.py` draws fresh random seeds, so its histogram can differ if a d > 0 key is ever drawn.

Lean (elan; Mathlib v4.34.1 is fetched by Lake):

```bash
cd lean && lake exe cache get && lake build && lake env lean Axioms.lean
cd lean-games && lake exe cache get && lake build      # VCV-io, pinned in lakefile.toml
```

## Where every number comes from

| Claim / table | Script | Input | Output |
|---|---|---|---|
| Every macro in the papers (sizes, ratios, bounds, probabilities) | `paper_numbers.py` | none: exact `Fraction` arithmetic | `papers/full/numbers.tex`, `results/paper_numbers.txt` |
| Three new results: cascade moments, min-entropy table, hint operator, ROM vs QROM simulation error | `new_results.py` | none | `results/new_results.txt` |
| Cascade moments, independent check | `cascade_mc.py` | Monte Carlo, numpy | `results/cascade_mc.txt` |
| Cascade vs hypercontractive (Bonami–Beckner) bound | `hypercontractive_compare.py`, `h1_bound.py` | none | `results/hypercontractive_compare.txt` |
| Per-key kernel dimension d over random seeds | `per_key_entropy.py 50` | random ρ, ExpandA in pure Python | `results/per_key_entropy.txt` |
| Abort-adjusted signing deadline / κ_max (prop:deadline) | `deadline_abort.py` | measured acceptance | `results/deadline_abort.txt` |
| On-chain latency under 875 s windows; one-hour counterfactual | `cadence_model.py` | gate4 window counts | `results/cadence_model.txt` |
| Two-level prover tree cost per vote | `prover_profile.py` | none | `results/prover_profile.txt` |
| One-host committee runs, n = 63 to 255 | `desktop_night.py` | `data/desktop-2026-10-20/` | `results/desktop_night.txt` |
| Networked scaling model and out-of-sample check | `scale_model.py` | `data/desktop-2026-10-20/`, `data/gate-fleet/` | `results/scale_model.txt` |
| Acceptance rate, delay cost, p50/p95 per run | `rehearsal_numbers.py` | `data/gate-rehearsal/`, `data/gate-fleet/` | `results/rehearsal_numbers.txt` |
| Live-chain run gate4: 21/21 epochs, p50 1,591 s, p95 4,263 s, max 5,074 s | `implementation/scripts/gate/gate_verdict.py --epoch 8200 --need 24 --json` | `data/gate-fleet/gate4/devnet-status.jsonl` | `data/gate-fleet/gate4/verdict-need24.json` (recomputes identically) |
| LaBRADOR proof-size re-estimate | `labrador/reestimate.py` | none | see the script header |

### Statistical treatment

The scripts apply these transformations, listed here so none is hidden:

- **Repeats.** Medians over 3 runs per (n, mode). The spread is reported as the min–max range and as % of the median. Change against the no-binding baseline is reported in rounds, MB and wall-time %. *(desktop_night §1)*
- **Per-phase fits.** Ordinary least squares in n for rounds and MB per party, with the maximum absolute residual reported. Phase a grows 5 rounds per member (MA) and 3 (SH); phases b and key are flat. Extrapolations to n = 1,447 and 1,701 are labeled with their distance beyond the largest measured n (5.7× and 6.7×). *(desktop_night §2)*
- **Random vs audit mode.** Real rejection sampling is compared with forced acceptance at n = 63. *(desktop_night §3)*
- **Delay cost.** Extra seconds per attempt against a zero-delay base with the same S, divided by the fitted round count, give a per-round cost against the injected one-way delay. *(desktop_night §4, rehearsal_numbers)*
- **Acceptance rate.** p = certificates / attempts, which is the geometric MLE because each certificate ends at its first accept. It is reported with a **Wilson 95% interval**, per run and pooled. The fleet runs in `data/` pool to 48/215 = 0.223 [0.173, 0.284]. The paper's AccMeas = 0.169 pools 390 logged attempts, including runs whose raw logs are not in this repo.
- **Latency.** p50, p95 and max per run. Pass/fail is evaluated on p95 ≤ epoch/2.
- **Networked model.** Two equations and two unknowns per phase (compute and per-round cost), calibrated on gate24 and gate63, then **checked out of sample** on gate4, which the fit did not use. Projections and a prediction band are labeled *projected*. *(scale_model)*
- **Cadence.** Window-scheduling latency is modeled as a geometric number of 875 s windows, k ~ Geom(q). q is estimated as 21/36 or 21/51 and also run at its Wilson lower bound. The model is compared against measured p50/p95/max. *(cadence_model)*
- **Live miss rate.** 0 misses in 36 epochs gives a 95% upper bound of 9.6%.
- **Cascade.** The exact moment recursion r_h(p) = E[Z_h^p] is checked for p ≤ 8 against a Monte Carlo resampling of the normalized χ² cascade. The Kahane–Peyrière depth-uniformity thresholds are listed per p.
- **Min-entropy.** The tail Pr[d ≥ k] is exact. The sampled d histogram (all 50 seeds: d = 0) is reported, not extrapolated.

### Measured data in `data/`

| Directory | Run | Contents |
|---|---|---|
| `desktop-2026-10-20/` | One 64-thread host, loopback, n = 63 to 255, semi-honest and malicious-with-abort, audit and random modes | per-run JSON, `results.jsonl`, `round_cost.jsonl`, logs |
| `gate-rehearsal/` | One host, n = 15, 0 and 50 ms injected delay, S = 1 and S = 4, 24 certificates each | `summary.json` per run |
| `gate-fleet/{gate24,gate63,step6}` | Two hosts (fsn1 ↔ ash), dealerless key, malicious-with-abort | `fleet.json` (host IPs removed), `report.json`, `summary.json`, `acceptance.json` |
| `gate-fleet/gate4/` | Live four-validator chain, 60 seats, 21 consecutive epochs certified | verdict JSON, chain status trail (heights and certified height over time), `fleet.json` |

**Not included:**
- The raw multi-GB host archives. The scripts read only the summaries above.
- The Dytallix chain itself. It is public at [`DytallixHQ/dytallix@6886eb8`](https://github.com/DytallixHQ/dytallix/tree/towers/public-hooks); `implementation/` holds the committee side.
- The gate48 run (15/15 epochs). Its per-certificate results exist only inside those archives, so the other 15 of the 36 live epochs are reported from the paper, not from `data/`.
- The extra logged attempts behind the paper's pooled AccMeas = 0.169 (390 attempts).

## Layout

```
papers/        PDFs at top level; LaTeX sources in full/ short/ cascade/ briefing/
lean/          CertTowers Lake library (algebra, cascade, min-entropy, storage, quorum, certificates)
lean-games/    Game-based security reductions on VCV-io (rejection, QROM, composition, epochs)
scripts/       Every computation behind every number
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
