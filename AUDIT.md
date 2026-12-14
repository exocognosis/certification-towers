# Consistency audit: aggregator paper × custody-trees paper × code

Date: 2026-10-20, with later passes below. Written as a private working file and published with this repository. Inputs:

- **A3**: the attached aggregator paper, `~/Desktop/ML-DSA_Lattice_Aggregator_Paper_LNCS.pdf` (revision 3, 29 pp.).
- **A4**: the repo's revision 4, `docs/whitepaper/paper-lncs/paper.tex` at `f9fb0fb` (2026-10-18).
- **C0**: the attached custody draft, `critique-2026-10-01/paper/custody-trees-draft-2026-09-30-0a70858.pdf`.
- **CL**: the latest custody source, the custody-trees paper source at `c2e3fd7` (2026-10-16).
- **Code**: this checkout (`src/`, `mpc/`) at `f9fb0fb`.

Each finding carries a status:

- **LIVE**: still present in the latest source.
- **FIXED-A4** or **FIXED-CL**: present in the attached version, fixed later.
- **RESOLVED-P3**: resolved by the new paper (`paper/paper.tex`, "P3").

## 1. Theoretical and logical contradictions

| # | Finding | Where | Status |
|---|---|---|---|
| T1 | **Reduction boundary.** A3's Target 1 and assumption A1 reduce threshold forgery to black-box FIPS 204 EUF-CMA. But the committee route opens all of `t` (so `t0` is public), and C0 Remark 1 proves that simulating rejected attempts needs `t0`. A black-box reduction to the standard public key `(ρ, t1)` is therefore not available. | A3 §6.3, Table 6; C0 §7 | FIXED-A4 (A4 restates the route under EUF-CMA^{+t0}, eq. crledger). P3 states its theorem under EUF-CMA^{+t0} / ML-DSA's own proof. |
| T2 | **ε_rej means two different things.** A3: "aggregate rejection matches centralized rejection"; it "vanishes by construction" on the committee route. C0: the cost of simulating opened rejected attempts, 5·A(q_H+A)·2^-H∞, which is nonzero. A3's ledger therefore omitted the rejected-attempt leakage. | A3 §8 "Ledger"; C0 Thm 2 | FIXED-A4 (ε_sim, distinct from ε_rej). Still LIVE as a **constant mismatch**: A4 has ε_sim = 10·A_all(…), CL has 5·A_tot(…), with different attempt accounting. P3 uses A4's 10·A_all. |
| T3 | **Withholding is accounted two ways.** A3 charges ε_withhold = log2 R bits to unforgeability. C0/CL Theorem 3 treats aborts as costing liveness only. | A3 §8; C0 §8 | FIXED-A4 (log2 R concerns the released-signature distribution, not unforgeability). P3 adopts this. |
| T4 | **A4's abstract contradicts its own §8.** The abstract says security with abort "is proved in an internal note"; §8 says "The theorem as a whole is therefore argued, not proved." | A4 l.126 vs l.1159 | **LIVE** |
| T5 | **"Byte-identical to FIPS 204" lacks its qualifier.** A3 and A4 abstracts state it without qualification. The body limits it to audit runs that feed the reference mask, and says audit mode "lies outside the configuration that the security arguments cover". C0/CL say production output is distribution-exact, not byte-identical. | A3/A4 abstract; A4 l.1226; C0 §6.1 | **LIVE** (A4 abstract) |
| T6 | **Two incompatible key lifecycles, never reconciled.** A3/A4 generate a fresh dealerless key per epoch committee; the key of epoch e signs the key of e+1; light clients follow a rotation chain; a committee that crashes before rotating loses the key and the chain stalls. C0/CL keep one long-term key in a custody tree, reshared each epoch; the public key is fixed and recovery is built in. Neither paper mentions the other's lifecycle or its trade-off. | A3 §9; C0 §6 | **LIVE**; RESOLVED-P3 (section "Key Lifecycle": rotation chain per epoch, custody tree as the recovery path; each fixes the other's open problem). |
| T7 | **Committee size and sampling are missing from the aggregator paper.** A3/A4's security game corrupts ≤ t of n = 2t+1 committee members, but never says how the committee is drawn from the validator set or what f < 1/3 implies. If the 63-member measured committee is *sampled* at f = 1/3, honest majority fails with probability 2^-8.3 per committee (2^-25.5 at 255); custody needs 1,447 members for 2^-128. | A3/A4 Def. 2, §8; C0 Table 6 | **LIVE** in A4; RESOLVED-P3 (Lemma committee, Lean `committee63`, `committee255`). |
| T8 | **Stake versus count.** CometBFT bounds corrupt *voting power* below 1/3. Honest-majority MPC needs a corrupt *seat* minority. With committee = validator set and one seat per validator, f < 1/3 of stake does **not** imply an honest seat majority. Example: many small corrupt validators. A3/A4 are silent; C0 treats stake as counts (CL adds weighted placement for the tree only). | A3 §9; C0 §2 | **LIVE**; RESOLVED-P3 (stake-apportioned seats: Lean `corrupt_seats_lt_half` needs a corrupt-count bound; `corrupt_seats_floor` needs S > 3N, so 255 seats cover N ≤ 84). |
| T9 | **Per-block framing versus per-checkpoint conclusions.** A3/A4 Fig. 1–2 and §11.3 ("Each block signature costs…") frame signing per block. A3/A4 §9 and C0 §6.5 conclude per-block signing does not fit and sign checkpoints. | A4 l.646, 691, 1483 | **LIVE** |
| T10 | **Scope inconsistency inside the custody paper.** The motivating example is 100 validators and ML-DSA-87 (467 KB/block). The design regime is N ≈ 10^4 with committees of 1,447+. At N = 100 the tree and sortition are pointless: the committee is the whole set. That regime is exactly the aggregator paper's construction. | C0/CL abstract, §1 | **LIVE**; RESOLVED-P3 (depth-0 specialization, Corollary 1 of P3). |
| T11 | **Different baselines.** A3: 10,000 validators × ML-DSA-65 = 33.1 MB/block. C0: 100 × ML-DSA-87 = 467 KB/block. Both are arithmetically right but not comparable. | A3 Table 1; C0 §1 | LIVE; P3 uses one parameterized table (scripts/paper_numbers.py). |
| T12 | **Accountability is lost and neither paper says so.** A threshold ML-DSA certificate identifies no signer (the verifier cannot tell it came from a threshold execution, which is A3's design goal). Replacing per-validator commits with it removes the evidence that slashing and forensics need. Neither paper discusses this. | A3 §5.1, §9; C0 §6.2 | **LIVE**; RESOLVED-P3 (vote root in the certificate, P3 Theorem 2 claims C4–C5). |

## 2. Mathematical and numerical inconsistencies

| # | Finding | Status |
|---|---|---|
| M1 | **The latency model is about 8–10× optimistic.** C0/CL assume about 365 rounds per iteration (18 s at 50 ms) and 22 s per signature. Measured rounds per attempt are 3,464–3,514 (A3, laptop), and 2,802–3,760 malicious-with-abort (A4, desktop, n = 63–255). At 50 ms one-way, S = 8 parallel attempts: about 172 s (n = 63) to about 230 s (n = 255) per signature, as a lower bound. | **LIVE** in CL l.688; RESOLVED-P3 (Table speed, paper_numbers.py) |
| M2 | **The full-attempt extrapolation is too low.** C0 extrapolates about 31 MB per attempt at n = 31 [heuristic]; A3 measured 49.2 MB (SH, n = 31). Desktop MA: 72–81 MB. The cadence figure "4 Mbit/s at 10-min checkpoints" becomes about 5 (S = 1) to 10.6 (S = 8) Mbit/s at n = 255. | LIVE in CL; RESOLVED-P3 |
| M3 | **The malicious overhead was over-predicted.** C0 Prop. 8 predicted ≤ 2× (about 100 MB, 3,600 rounds). Measured: +0.4–3.3% traffic (A3), +3.7–12.9% traffic and +11.7–22.0% rounds (A4 desktop, n = 63–255). The prediction was consistent but loose. | superseded by measurement |
| M4 | **Rounding.** The low-bits heuristic is 0.3168: A3 says 0.317, C0 0.316. The exact z-acceptance 0.618891 is shown as 0.6189 (A3) and 0.619 (C0). Measured acceptance is 0.191 (225 attempts). | cosmetic, LIVE |
| M5 | **Committee-size union bound.** C0 Table 6 gives 2^-128 per committee (binomial); over E = 2^20 epochs that is 2^-108. C0 §8 notes this, but Table 6 and the abstract present 1,447 as the 2^-128 size. The hypergeometric value at N = 10,125 is 150.4 bits (paper_numbers.py), so the binomial is conservative by about 22 bits. | LIVE (presentation) |
| M6 | **Ramp depth.** C0 §3.6, depth 16 / 4,300 shares per validator, is unaffected by the newer reference tree; no inconsistency. | consistent |
| M7 | **The reference tree changed.** C0 uses (9,9,5,5,5) at 2^-206.8 with 675 dealers. CL uses (45,45,5) at 2^-549.9 with 1,587 dealers and handover 13.4 MB/member. Table 3 entries for (45,45,5) are still pending (†). | FIXED-CL; P3 cites CL values and keeps the † |

## 3. Notation clashes (same symbol, different object)

| Symbol | Aggregator (A3/A4) | Custody (C0/CL) | P3 |
|---|---|---|---|
| t | quorum threshold of n (Def. 2); also n = 2t+1 corruption bound in §8 (two meanings inside A4) | gadget threshold of a t-of-k node; also `t = As1+s2` | `t` = public key vector only; gadget threshold `θ`; corruption bound `τ_c` |
| T | target label | number of local-rejection signers; number of tree lifetimes | `L_T` tree lifetimes; local signers not used |
| κ | the leak (σ, κ) in the Lean envelope | attempt counter; flooding constant; Toeplitz MAC key (three meanings) | attempt counter only |
| K | – | parallel instances | checkpoint interval (blocks); parallel attempts `S` |
| n, N, c | n validators/committee | N validators, c committee | N validators, c committee seats |
| ε_rej | see T2 | see T2 | ε_sim |

## 4. Code versus papers

| # | Finding | Status |
|---|---|---|
| K1 | **No vote root in the certificate.** `src/checkpoint.rs` signs `CHECKPOINT_DOMAIN ‖ u8|chain| ‖ chain ‖ epoch ‖ height ‖ block_hash ‖ vset_hash ‖ key_id`. It has no vote-root field, and accountability (P3 Thm 2–3) needs one. Certificate v2 (+32 B, 3,475 B) is **not implemented**. | LIVE, labelled unimplemented in P3 |
| K2 | **Truncating length casts.** `src/transcript.rs:112,119` still write counts with truncating `as u16` casts. Lemma 1's width side condition holds only because collection validation rejects 2^16 validators upstream, which is indirect. | LIVE (A4 states it) |
| K3 | **ValidatorId 65535.** It mapped to evaluation point 0, so that validator was dealt the secret. | FIXED (#139); C0/CL cite the artifact at 39fe75a, before the fix |
| K4 | **Stale description of the companion artifact in C0.** C0 describes the companion as a MASCOT dishonest-majority MPC whose orchestrator sees rejected candidates and which uses a trusted dealer. A3 describes the committee route as ATLAS honest-majority, rejection in-MPC, dealerless. CL adds a sentence saying so, but the abstract still says "The architecture is analysed, not built". | partly FIXED-CL; abstract LIVE |
| K5 | **Classical finality behind the PQ certificate.** The CometBFT integration checks classical ed25519 finality at signing time. A PQ certificate over a classically finalized block is only as sound as ed25519 *at signing time*. A3/A4 state this. P3's theorem assumes ML-DSA votes and says so. | stated; P3 hypothesis H-vote |
| K6 | **Members simulated on one host.** The orchestrator writes every member's μ, so the agreement check (A3 §9) does not yet remove operator trust. Holds in A3/A4/disclosure. | stated; P3 hypothesis H-agree is "modulo MPC + separate machines" |

## 5. Gaps that neither paper covers (P3 addresses or names them)

1. **Deaggregation.** You cannot extract individual signatures from a threshold signature. P3 defines deaggregation as an opening against a committed vote root and proves binding (Lean `open_binding`, `certificate_deaggregation`).
2. **Accountable safety for certificates.** Conflicting certificates imply more than 1/3 of the power equivocated. Lean `released_accountable_safety`, modulo MPC agreement soundness and ML-DSA vote unforgeability.
3. **Light-client soundness over rotations.** Lean `run_tracks_keys`, modulo per-epoch unforgeability and domain separation (`hrot_of_domain_sep`).
4. **Storage claim with a workload model.** Permanent certificate bytes against commit bytes (Lean `tenfold_*`, `ratio_*`). The retention window W is costed. Witness pruning holds only for small payloads (Lean `witness_tenfold_iff`: ≥10× iff payload ≤ 367 B).
5. **Trust change from pruning.** After W, historical validity is accepted on the certificate rather than re-verified. This is the light-client trust model, not full-node re-execution, and P3 states it in the theorem.

## 6. Not checked here

- Every citation's bibliographic details (both bibs were verified earlier per memory; not re-verified).
- The internal committee-route note (`docs/cryptography/committee-route-unforgeability.md`) itself.
- Whether rev 4's Lean (78 theorems) still builds on this checkout. It was not rebuilt. The new library reuses formal/lean's Mathlib build through `packagesDir`, and its tracked files were not edited.

## 7. Additions from the second pass (2026-10-20)

- **Custody R2 (QROM).** The rejected-attempt step is now proved in the QROM (P3 Theorem thm:qrej, 2026-10-21; internal, unreviewed). The proof uses GHHM21 Thm 1 to program every attempt, then the fixed-permutation O2H (JST21; Jaeger 2025 Thm 1) to unprogram rejected ones. It measures in the unprogrammed world, where a rejected mask affects only its accept bit. The bound is 2^-542.7 at A=q=2^64 with H=1281.8, but only 2^-30 with the one-row 256.4. Still open: the rest of the composition in the QROM. Prior art checked 2026-10-22 (barbosa23-mapping.md, devevey23-mapping.md):
  - Barbosa23 never reveals rejected attempts.
  - Devevey23's Thm 10 proof would tolerate revealing aborted transcripts, but its aborted-commitment simulator is for uncompressed Lyubashevsky, not ML-DSA.
  - The 1/p0 conditioning step is Devevey L11-12, now cited.
  - Fixes applied to the paper 2026-10-22:
    - per-signature attempt cap kappa_max (A_all <= kappa_max Q_S), with the GHHM21 hop cited via Devevey Thm 10;
    - comparison reframed against Barbosa's best operating point (2^-867 / 2^-455.8);
    - Barbosa Lemma 1/6/7 citations;
    - masking refs bbe18, mgtf19;
    - the par:prior paragraph.
  - Second pass 2026-10-22, after advisor review:
    - Barbosa's ε/δ trade-off optimized over corank I (exact rank law, their eq. 21) gives 2^-971.4 classical (I=50) and 2^-483.7 QROM (I=26). These replace 2^-867 / 2^-455.8 as the comparison (abstract, sec-minent, App. Numbers).
    - Novelty scoped to FIPS 204's own signing distribution. Quorus reveals w1 of every attempt, proved safe (QROM, MLWE) via a noised commitment w = Ay + e_w.
    - Celi, Trilithium and THED were not compared (limitations).
    - Member-side enforcement of κ_max added to the coordinator-binding paragraph. It is not built (the latagg-coordinator script caps at --max-attempts 24, coordinator-side only) and is listed in the 'Not built' box.
    - new_results.py §4 runs ~2.5 min (exact 256-slot convolution).
- **Custody Lemma 7.** Its 256.4-bit bound (now Lemma 7(a)) is superseded by P3's strong min-entropy lemma, ported into the custody paper as Lemma 7(b) on 2026-10-21: 1281.8 − 20d bits, with d checked per key. Classical ε_sim falls below 2^-1149. The binding term of custody's 2^-256 extension goes away.
- **Custody Conjecture 2.** Proved for additive trees in spectral form (P3 Theorem 3): ρ > √k is depth-uniform, and ρ = √k costs a factor of L+1. This is modulo a general-linear Hint-MLWE reduction. The threshold case stays open.
- **Multi-hop aggregation.** P3 Theorem 2 (cascade domination) replaces Lemur+'s per-hop triangle bound. Lemur+ §6.4 was re-read on 2026-10-20 (`lit/`). It confirms the per-hop triangle bound, eqs. (105)–(109), and that it publishes no multi-hop parameters. Its eq. (110) exceeds (109) by a factor M_1·α_w and contradicts eq. (104) at ℓ = 1; P3 uses the (109) reading, which favours Lemur+.

## 8. Recount against the paper of 2026-11-21 (P3, branch `paper/revision-2026-11-06`)

Status of each finding *for P3*. Findings about A3/A4/C0/CL that P3 does not inherit are counted as "other documents only"; they were not re-checked in those documents. K2 was not re-checked in the code.

| Item | Status for P3 on 2026-11-21 |
|---|---|
| T1, T2, T3, T6, T7, T8, T10, T11, T12 | Resolved in P3 (as recorded above; unchanged). |
| T4, T5, T9 | Other documents only (A4). |
| M1, M2 | Resolved in P3. |
| M3 | Superseded by measurement. |
| M4 | Resolved in P3: acceptance is the macro `\AccMeas` = 0.169 over 390 attempts (`paper_numbers.py`, rerun 2026-11-21, `numbers.tex` reproduced byte for byte). |
| M5, M7 | Other documents only (custody paper). M6 consistent. |
| K1 | **Resolved.** Certificate v2 is built and has run at up to 63 seats on two member hosts, and on a live four-validator chain (15 and 21 consecutive epochs). |
| K2 | Re-checked 2026-11-21: still live (a set of all 65,536 IDs passed `SigningTranscript::new` and its count was written as 0). Fixed: `SigningTranscript::new` refuses ID `u16::MAX`, which bounds a set at 65,535, and the two casts are now checked `u16::try_from`; tests `transcript::k2_tests` (crate repo, branch `paper/v4`, commit `fdabd21`). |
| K3 | Fixed (#139). K4: other documents only. K5: stated in P3 as hypothesis H-vote. |
| K1 (correction, 2026-12-13) | The K1 entry above is wrong about the live chain: the live-chain runs (gate4, gate48) signed **version-1** certificates without R (members at `ed61b71` and `8bc8970` had no vote-root code; see `implementation/CLAIMS.md`). Version 2 ran in the two-host runs with supplied vote sets (gate24, gate63) and in one-host runs. |
| K6 | **Narrowed.** In the on-chain runs each of four members derives μ from its own validator's node, two members on each of two hosts. One member per machine has not been run. H-agree in P3 now says so (edited 2026-11-21). |
| §5 gaps 1–5 | Addressed in P3 (unchanged). |
| §7 "Celi, Trilithium and THED were not compared" | **Resolved.** P3 now compares them in `par:prior` (`sec-minent.tex`) and in related work, from `opened-rejections-comparison.md`. Trilithium is the closest work: it opens rejected attempts of unmodified ML-DSA, but argues safety under an MLWR-type assumption. The "open to our knowledge" sentence in Limitations is qualified accordingly. |
| §7 "Member-side enforcement of κ_max … not built" | **Built, unit-tested only.** 17 tests, on an unmerged branch, never run live. P3's box and Limitations say so. |
| Dealt-key matching check (paper: "built, not wired in") | **Called on every dealt path, unit-tested only.** `deal_key` runs the members' d(ρ) check before any program is compiled or share input, on the prototype's key and handover, the custody run and the injection harness; the member daemon reaches `keyed` only through coin then keygen. Code: branch `towers/paper-gaps` (from `towers/member-caps` 929df89), commits `1917e20`, `5adc1cd`; 6 tests (`DealtKeyWiredTest`), red then green. Defect stubbed; not run live. |
| Coordinator-binding tampering only at S=1 | **Resolved.** Tampering of c̃, challenge, t0, c·t0 and binary c̃, phase-b replay and μ equivocation all abort at n=3 and S=4 (first and last attempt) on MP-SPDZ/ATLAS: 19/19 and 18/18 scenarios as expected. Code: `towers/paper-gaps` `e0b1fc6`, `d2c8272`. Logs: `scripts/adversarial-S4-2026-11-21/`. |

**Count for P3.**
- **Resolved or addressed:** 23.
  - T: 9.
  - M: 3.
  - K: 4 (K1, K2, K3, K5 stated).
  - §5: 5.
  - §7: 2.
- **Superseded:** 1 (M3).
- **Consistent:** 1 (M6).
- **Narrowed, still open:** 1 (K6).
- **Other documents only:** 6 (T4, T5, T9, M5, M7, K4).
- **Open against P3:** none of the T or M findings.

## 9. Gap-closure pass of 2026-11-22 (P3, branch `paper/revision-2026-11-06`)

Item-level record: `GAP-CLOSURE-2026-11-22.md` (private, untracked).

- **Lean.** 239 theorems, every one audited by `lean/AxiomAudit.lean`, standard axioms only (was 99 listed). Added results (lean/CertTowers/, commits ca95aa4..b2604f3, 77de52a, fb09806, 77beca2): lem:shift, the lem:minent numbers, the thm:rej/cor:batch/thm:qrej arithmetic, lem:otheropen, lem:keydist, the rem:badseeds/prop:keybias probability steps, prop:deadline, prop:keycheck (full), prop:churn (algebra), prop:leak (counting), thm:minority(a) for every s ≤ t, C4 (both conjuncts), C5 (through C3), thm:hidden(a) from verification, every storage row, lem:sampled to ±0.05 bits, prop:kp thresholds, cor:tail, prop:laws(1),(3). Every label states what is checked and what stays on paper.
- **Statement check (Lean against paper).** Fixed: thm:minority(a) was false as worded for s < t (the count is |Z_q|^{t−s} per coefficient); the slot (height, round) claim; "Thresholds renormalize" mislabelled Lean; `open_unique` vacuous; the storage and DAS figures only lower-bounded.
- **Proof reviews (two rounds, blind, plus a focused check).** Errors fixed:
  - F^leak capped attempts per call, not per μ;
  - the R_key cap was counted per MPC epoch in code. Code fixed on `towers/paper-gaps` (56d24df, 6de5880): a ledger per tower epoch. The factor W_adm·(1+n_rec) is now carried in every statement.
  
  Gaps closed: G1 overwrite semantics, p₀ > 1/3, Sim_batch and its abort policy, cor:qbatch, the thm:hidden premises and bad event, the committee count with recoveries (n_rec, an assumption, not built), the composition framework, ε_MPC indexed, symbol clashes. No final bound was found numerically wrong.
- **Numbers.** 158 traced (`scripts/number-trace-2026-11-22.md`, `scripts/number-locate-2026-11-22.md`). Fixed:
  - the 24 deviation scenarios are 20 aborts and 4 key-check refusals;
  - failure times are "into phase a";
  - ~30 GB per host, not 27;
  - the c_a sensitivity is now printed by scale_model.py.
  
  `numbers.tex` regenerates unchanged.
- **Code.** `towers/paper-gaps`: dealt-key check on every dealt path (1917e20, 5adc1cd); tampering at S=4, 19/19 and 18/18 (e0b1fc6, d2c8272); R_key ledger (56d24df, 6de5880). Full suite 718 passed, 18 skipped.
- **Still open.**
  - The QROM citations (GHHM21 Thm 1, JST21, Jaeger25, Devevey Lemmas 11–12) are not checked against the papers, which are not in lit/.
  - The ROM, QROM and MPC game proofs are not Lean-checked; there is no framework for them on this toolchain.
  - lem:priv, thm:hints beyond the scalar steps, and "recursion = moments" are on paper.

### 9a. Later rounds of 2026-11-22 (after 048c8b8)
- Focused review (one error: the committee-per-index premise was missing from prop:keybias), then a final narrow review (no error; F's cap placement and H_4 restricted to ℰ). Fixed in bfb4f67..7ccaae0 and d843192. Paper: 82 pages, 0 undefined references, numbers.tex unchanged, all 140 cited Lean names present in the AxiomAudit output.
- New premises, all stated where they are used and marked not built: only epoch e's committee and at most n_rec recovery committees for each epoch index run key setup for e; n_rec itself; one key per index (the W_adm-free variant).
- `scripts/deadline_abort.py` prints the abort-adjusted j and κ_max (160/248/344).
- Code: towers/paper-gaps a0951f5 (the handover driver reuses the adopted key after a restart), 1e43efb (live committee test). Full suite 723 passed, 18 skipped. Four live Dytallix tests pass on a local MP-SPDZ clone.
- QROM citations checked against the sources (lit/qrom-check-2026-11-22, fc126b1): every theorem number, formula and constant is right; Devevey et al.'s QROM theorems assume HVZK for aborted transcripts, so they are no longer cited as ML-DSA's QROM proof.
- Still open:
  - the q_H·2^-256 term is loose, and dropping it would strengthen a claim;
  - thm:hidden(b) with shared H needs domain separation or a count of the challenger's verification calls;
  - the restart of the `--members` scheduler for an adopted T, and a driver restart between rotate and landing (liveness only, not paper claims).

### 9b. Closing the last two items (2026-11-22)
- The q_H·2^-256 term is dropped: the reduction draws the guessed run's ρ and programs ExpandA before the adversary's first query (cfae61c).
- Classical random-oracle games are Lean-checked in `lean-games/` (VCV-io f8d7f8ef, Lean v4.36.0; 142 theorems, `Audit.lean`, standard axioms only, no sorry):
  - thm:rej: `Rej.thm_rej_five`; the proof also gives constant 4 (`Rej.thm_rej_four`);
  - cor:batch: `Batch.cor_batch_six`; the proof gives A(4q+2A)ε;
  - thm:hidden(b): the collision event (birthday form, `Hidden.collision_birthday_le`) and the guess event (`Hidden.guess_le`), each in its own game.
  - Modelling: an abstract attempt, with lem:shift (as a distributional identity) and the min-entropy bound as hypotheses; sequential signing in thm:rej.
- Closed by review, with no Lean framework available:
  - the QROM games (thm:qrej, cor:qbatch);
  - MPC simulation and composition.
- Remaining on paper:
  - thm:hidden(b)'s game chain G₀→G₁→G₂ and its EUF-CMA reduction;
  - the hybrid reductions behind C2, prop:keybias and thm:minority(c).

### 9c. Lean games extended (2026-11-22)
- thm:hidden(b) fully in Lean on VCV-io: `HChain.thm_hidden_b` covers the chain G₀→G₁→G₂, G₂'s independence of β, and the EUF-CMA reductions B_v. `HChain.thm_hidden_b_prod` discharges the key-independence hypothesis for the independent per-validator sampler (`KGprod_hKG`). The model has Q₀ and Q₁ fixed in advance, one certificate, and the tree hash domain-separated.
- prop:keybias: time-0 planting is exact (`KeyBias.plant_core`, `plant_view`). The guess over M runs in an abstract key setup, with selective completion and installation and bad-seed discards, is in `KeyBias.keybias_msis` and `keybias_euf`.
- lean-games now has 333 theorems: `Audit.lean` ends `nonstandard=0`, and there is no sorry.
- Still on paper:
  - in prop:keybias, the step showing that a forgery under the guessed run wins the challenge (H₁–H₆ of thm:comp), and the SelfTargetMSIS and MLWE steps;
  - the hybrid reductions behind C2 and thm:minority(c).
- QROM and MPC composition are closed by review, because no Lean framework exists for them.

### 9d. thm:comp in Lean (2026-11-22)
- `Comp.comp_bound` (lean-games, commits b599d02..ef21df6) proves eq:comp's bound with every hop H₁–H₆ in an abstract model:
  - H₃: perfect sharing, with Shamir at ≤ t seats proved perfect;
  - H₄: MSIS key-check reduction with the key guess;
  - H₅: per-key Sim_batch from `Batch.cor_batch_six`;
  - H₆: EUF reduction (`forge_wins`).
- Named hypotheses: `hleak` (prop:leak), `hcomm` (p_comm), and the premises of cor:batch.
- Discharged in this model: "a forgery under the guessed run wins the challenge" (MSIS: `bad4_le_msis`; EUF: `forge_wins`).
- Model limits:
  - no epochs, recovery committees, W_adm, ℰ or ε_MPC;
  - one oracle and one attempt counter per key, so H₅ gives ε_sim when per-key budgets are fixed in advance, and Q_K·ε_sim otherwise;
  - the shared-oracle form, and the MLWE and SelfTargetMSIS steps, stay on paper.
- lean-games: 449 theorems, `Audit.lean` reports nonstandard=0, no sorry.

### 9e. Shared oracle across keys (2026-11-22)
- `MultiBatch.cor_batch_multi_six`: one random oracle is shared by all keys, counters are kept per (key, μ), and launches can be split across keys adaptively. The bound is 6A(q+A)ε in the total A.
- `Comp.comp_bound_shared` uses it for H₅, so thm:comp's Lean bound is ε_sim for the total A_all (the Q_K·ε_sim gap is closed). The key binding of μ is idealized as domain separation.
- lean-games: 529 theorems, nonstandard=0, no sorry.
- Still on paper: the MLWE and SelfTargetMSIS steps of H₆ and prop:keybias, and epochs, recovery committees, W_adm and ℰ in the model.

### 9f. Second Lean extension round (2026-11-22)
- lean/: 360 theorems. New proofs:
  - lem:priv, static and adaptive;
  - thm:minority(a) for the key vector;
  - prop:churn's view and independence claims;
  - prop:leak's uniform-σ step;
  - threshold renormalization, as a finite-sum identity;
  - FIPS 204 HighBits/UseHint correctness;
  - the NTT block structure and box embedding;
  - the hint path-weight induction;
  - the cascade moments, modulo the Gaussian moments and the existence of independent copies;
  - the κ_max=512, cap-miss, Wilson, j=43 and retention figures.
- lean-games/: 556 theorems. New proofs:
  - `Epoch.comp_bound_epochs` (epochs, recovery committees, W_adm and ℰ explicit);
  - `Red.cor_depth0`, `Red.minority_c`, `Red.keydist`, `Red.perfPriv_shamirV`.
- Code (towers/paper-gaps de5530a): scheduler resume for an adopted T, and driver resubmission after a restart. Full suite 732 passed, 18 skipped; four live Dytallix tests passed.
- The attempt to formalize the MLWE and SelfTargetMSIS steps of H₆ was stopped by API safeguards and left nothing in the repo; those steps stay on paper.
- Still on paper:
  - `hsel`, the step from selective abort to the slot model;
  - ε_MPC;
  - the QROM games and MPC composition (no Lean framework exists; closed by review);
  - the items each status label lists.
- Paper: 86 pages, 0 undefined references.

### 9g. Closing the last open items (2026-11-23)
- **H₆, MLWE and SelfTargetMSIS** (lean-games 4f93520..81f2cc6): `Comp.comp_bound_full` and `comp_bound_full_epochs` now carry the MLWE hop (`hop_mlwe`; the game reads only (A,t)) and the SelfTargetMSIS step in verification form (`hop_stmsis`), together with the d=0 factor. The link to textbook SelfTargetMSIS is the named hypothesis `hlink`, citing KLS18 and Barbosa et al.
- **hsel**: derived (`Hsel.hsel_le`; `cor_depth0_nohsel`, `minority_c_nohsel`) through a selective-abort hybrid in the composition model. It is not linked to KeyBias's game.
- **ε_MPC**: `MPC.Realizes` and `StaticRealizes` define realization; sequential composition is proved in `MPC.compose`, `compose_many` and `compose_rep`; the real-protocol bounds are `cor_depth0_real`, `minority_c_real` and `comp_bound_epochs_real`. ATLAS's realization stays cited. The Lean notion is stronger than the paper needs, admissibility is assumed, and corruption is static only.
- **QROM**: a finite-dimensional quantum query model with the hybrid lemma, O2H, and fixed-permutation O2H (`QROM.o2h_jst` = JST21 Thm 1). GHHM21's adaptive reprogramming and the composition into thm:qrej's games stay on paper.
- **Counts**: lean-games 719 theorems, lean 360, all on standard axioms, no sorry. The paper is 88 pages with 0 undefined references.
- **Earlier failure**: the agent brief that safeguards stopped asked for reasoning in <thinking> tags. Briefs no longer include that.

### 9h. QROM games, SelfTargetMSIS, shared-key MPC (2026-11-23)

lean-games: 1118 theorems, standard axioms only, no sorry (lean/: 360, unchanged).

- GHHM21 Thm 1 (`QROM.ReproAlg.ghhm_adaptive`, `ghhm_uniform`, `accProb_purify`): superposition oracle, exact constant sqrt(eps)+eps/2 per reprogramming, adaptive distributions with side information. Pure states, finite registers, fixed step schedule, deterministic pmax.
- thm:qrej / cor:qbatch (`QROM.qrej_bound_full`, `qbatch_bound_full`): the paper's bound with no GHHM hypothesis. G0->G1 by GHHM (`qrej_G01`), G1->G2 by O2H with the conditioning step proved (`QRej.g1_g2_le`, `guess_le_p0`), G2=G3 (`g2_eq_g3`, shift as hypothesis as in the classical games). Restriction: fixed attempt schedule (the paper launches adaptively under the cap); mu classical.
- Finding, not applied: the Lean proof shows the 1/p0 factor in thm:qrej's second term is unnecessary (on a rejected attempt the state does not depend on its mask), so the term can be 2 q_H sqrt(A_all 2^-Hinf). The paper's bound stands; tightening is the author's decision. The classical thm:rej may have the same slack.
- Textbook SelfTargetMSIS link (`Comp.stmsis_link_ml`, `stVf_le_textbook`, `comp_bound_full_tb`, `comp_bound_full_epochs_tb`): general FIPS 204 d, no loss; `hlink` no longer needed. Modelling: SampleInBall, t1, w1Encode abstract; ||c||_inf not tested; whole t given (t0 public, conservative).
- MPC: found that the cited `MPC.compose` composes independent worlds, which cannot share a key, so it did not support the depth-0 sum. Fixed by premise (a), now explicit in the paper (signing and sharing realized in the F_Key-hybrid model, simulators keep query budgets), and `MPC.compose_shared`, `Hsel.ideal_eq_gameH`, `Hsel.cor_depth0_full'`, `Hsel.minority_c_full'` (hsel and eps_MPC both derived). No bound changed. KeyBias's guessing step applied to the hybrid game (`Hsel.keybias_gameH`); the two games are not proved equal (interfaces differ).
- Still open: adaptive attempt launches in the QROM games; adaptive corruption; ATLAS's realization (cited); KeyBias game = hsel hybrid; the seven-slot composition with shared key.

### 9i. External read, corrections (2026-11-28)

Per-item verdicts in the private REVIEW-RESPONSE-2026-11-28.md (git-excluded). Every item was checked against the paper and, where it exists, the Lean proof; only errors and imprecisions were edited. No bound changed except a negligible distinct-tr term (≤ M²·2⁻²⁵⁶).

- Statement or scope changes: C4 with recorded commits only for same-round forks; C6 gains premise H-rot (Lean already had it as `hrel`); distinct-tr premise in thm:comp; H-enc also for per-block roots once safety may fail; Lemur+ limited to first-attempt completeness; hints corollary inherits KLSS23's conditions (source not re-checked); projection rows on unmeasured 32-thread hosts flagged.
- Reasoning fixes, bounds unchanged: thm:rej G₂ pair cost; thm:qrej padding to A_all reprogramming instructions; Devevey wording; Prop 1(2) small-p range; custody placement held by the functionalities.
- Lean: `H6Normed.lean`, with Power2Round (`Comp.p2r_rq`, `p2rT0_bound`) and the norm-tested textbook SelfTargetMSIS (`stmsis_link_ml_normed`, `stmsis_link_ml_fips`). lean-games: 1130 theorems, standard axioms only, no sorry.
- Reviewer wrong or already handled: Theorem 2's mathematics, Theorem 7(a), the DAS arithmetic, GHHM21 adaptivity, corruptions after the partition leak.

## 10. Status in this repository (2026-12-13)

The LIVE tags in sections 1 to 4 refer to the source each row names (A3, A4, C0, CL). None of those is in this repository; its papers descend from P3. This pass rechecks every item still tagged LIVE there against `papers/` and `implementation/` as committed here.

| # | Status here | Evidence |
|---|---|---|
| T2 | **Resolved here.** One constant: ε_sim ≤ 6·A_all(q_H + A_all)·2^-H∞ in both papers | full `sec-minent.tex` l.289; short Theorem 3 |
| T4 | **Resolved here.** Both papers call security with abort "proved per phase in an internal, unreviewed note" and keep the functionalities as hypotheses; neither abstract claims more | full `paper.tex` l.609; short §6 *Not covered*, §10 *Realizations* |
| T5 | **Resolved here.** Every byte-identity claim is qualified as audit runs | full l.741, l.1057; short C1 and §8; briefing reworded 2026-12-13 ("in the 34 audit runs") |
| T6, T7, T8, T10, T12 | Resolved here, as RESOLVED-P3 says | full §§ Key Lifecycle, Committees drawn from stake, Deaggregation |
| T9 | **Resolved here.** Checkpoints, not blocks, are signed; per-block signing is stated to be out of reach | full §Speed |
| T11 | Resolved here: one parameterized storage table (`paper_numbers.py`) | full §Storage; short C7 |
| M1, M2 | Resolved here, as RESOLVED-P3 says | full Table speed |
| M4 | Resolved (section 8): `\AccMeas` = 66/390, now regenerated from `data/acceptance-pooled/attempts.csv` by `scripts/pooled_acceptance.py` | `results/pooled_acceptance.txt` |
| M5 | **Fixed 2026-12-13.** Both papers now say the sampled-committee bounds are per committee and that a union bound over 2^20 epochs subtracts 20 bits | full Lemma sampled; short §6 |
| K1 | Resolved in code (v2 with R is implemented). Section 8's claim that v2 ran on the live chain was wrong and is corrected there: the live-chain runs signed version 1, and both papers, the README and CLAIMS.md now say so | short §8; full §Deaggregation and §Networked evidence |
| K2 | **Fixed 2026-12-13.** `SigningTranscript::new` refuses `ValidatorId(u16::MAX)`, so a set has at most 65,535 IDs, and both length prefixes in `derive_challenge` use `u16::try_from` (port of the aggregator repository's `fdabd21`) | `implementation/src/transcript.rs`, tests `transcript::k2_tests` |
| K4 | Other documents only; nothing in this repository | — |

Also reconciled in this pass, outside the numbered items:
- **Re-key status.** The short paper's Open Problems said the re-key producer and members' authorizations had no code; the code has both (`rekey_block.py`, `member.py authorise-rekey`, `src/pos/reanchor.rs`). The paper, README and CLAIMS.md now agree: built and unit-tested, never run on a chain.
- **Lean counts.** Papers said 360, README 347/824, briefing "about 1,500". All now take 375 / 1,130 (axiom audits) and 347 / 824 (written declarations) from `scripts/lean_counts.py` via `numbers.tex`, plus 7 in `GaussMoments.lean`.
- **κ_max default.** "Default 40" held only for the one-shot path; the live-chain path defaults to 64 and the value gate4 and gate48 used is not recorded. Both papers now say so.
- **Notation.** FIPS 204's Power2Round `d` is written 2^13, so `d` means only the kernel dimension of the min-entropy lemma.
- **Missing scripts.** The cascade paper and full §Cascade cited three scripts that were not in this repository; they are now in `scripts/cascade/`. `lemur_multihop_params.py --validate`, run here on 2026-12-13 against Lemur+ at `8b9b1be`, rewrote `lemur_multihop_params.validate.json` byte for byte.
- **gate48 and the pooled attempts** are now in `data/`, and their numbers recompute.

