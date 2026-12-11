# Lean 4 formalization: the lattice aggregator preprint (algebraic and combinatorial core)

This project machine-checks the three foundational lemmas and the rejection count of the LNCS preprint *Aggregating a Post-Quantum Validator Quorum into a Single Standard ML-DSA-65 Signature* (`docs/whitepaper/paper-lncs/paper.tex`).

**Theorem FST-T4.** It also mechanizes Theorem FST-T4 of `docs/cryptography/design-space-boundary-theorems.md` (DSB-3, existence of exact threshold ML-DSA-65), modulo the external MPC theorem FST-A10 as a named hypothesis. This is not the "FST-T4, implementation conformance target" of `formal-security-theorem.md`, which reuses the label.

**Committee MPC checks.** It also mechanizes the algebraic and counting cores of Lemma 2 (product check soundness, `ε_prod`) and Lemma 8 (inconsistent sharings are caught, items 1–3, `ε_8`) of `docs/cryptography/malicious-committee-security.md`, with no named hypothesis.

**What it does not cover.** The threshold-unforgeability statement (`thm:main`, which the paper itself labels a *target*), the Epsilon Residual Ledger and the hybrid reduction are **not** formalized. Neither are the low-bits heuristic `eq:rej2`, SHAKE256, or FIPS 204 single-signer correctness, which appears as a named hypothesis.

- **Paper version.** Statement labels refer to `paper.tex` with SHA-256 `67c89e069fe9cd8b00d703ef8e52bfe64f31eae9feb9b779b99223b5708d4439`, the July 2026 draft committed alongside this project.
- **Toolchain.** Lean `v4.34.1` and Mathlib `v4.34.1`, pinned in `lake-manifest.json`. These are the same pins as the custody-trees formalization, so the two projects share a Mathlib cache.
- **Soundness.** No file contains `sorry`, `admit` or `native_decide`.
- **Axioms.** Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, or a subset of them. The full output is reproduced below.

## Build

```sh
# install elan once; the toolchain comes from lean-toolchain
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
cd formal/lean
lake exe cache get        # prebuilt Mathlib oleans (~7.6 GB in .lake/); never build Mathlib from source
lake build                # builds LatticeAggregator (7 files)
lake env lean Axioms.lean # prints the axioms of every main theorem
```

With the Mathlib cache present, building the first four files took 135 s wall-clock on an 8-core laptop; `ExactMPC.lean` adds about 12 s and `CommitteeChecks.lean` about 40 s. Keep `.lake/` out of cloud-synced folders. It is ignored by `.gitignore`.

## Statements and status

"Checked" means the Lean statement compiles with no `sorry`. "Modulo X" means that X appears as an explicit hypothesis of the theorem, named by a `def … : Prop` stated in the file.

| Paper (label) | Lean theorem(s) | File | Status |
|---|---|---|---|
| **Lemma `lem:injective`**: the transcript encoding (`eq:transcript`) is injective on well-typed inputs | `Transcript.encode_injective` | `Transcript.lean` | checked, for **every** fixed label; the encoder is modelled byte for byte on `src/transcript.rs::derive_challenge`. Well-typedness needs `t, \|V\|, \|Com\|`, ids `< 2^16` and `\|m\| < 2^64` (Finding 2) |
| Fixed-width big-endian fields are injective; the `u16` count wraps | `Transcript.be_inj`, `Transcript.be16_wrap` | `Transcript.lean` | checked |
| **Lemma `lem:privacy`**: `≤ t−1` Shamir shares are uniform and independent of `s` | `Shamir.fiber_card`, `Shamir.privacy` | `Shamir.lean` | checked: every view has exactly `\|F\|^{t−1−k}` preimages, for any `k ≤ t−1` distinct **nonzero** points, over any finite field |
| Lemma `lem:privacy`, "coefficient-wise for `R_q`" | `Shamir.fiber_card_vec` | `Shamir.lean` | checked, for secrets in `F^m` with independent per-coordinate polynomials |
| Nonzero points are necessary | `Shamir.share_zero` | `Shamir.lean` | checked |
| The code's points: `ValidatorId ↦ id.wrapping_add(1)` | `Shamir.xcoord_wrap`, `xcoord_ne_zero`, `xcoord_inj`, `privacy_mldsa`, `q_prime` | `Shamir.lean` | checked; `privacy_mldsa` holds over `Z_8380417` for any corrupt set **avoiding id 65535** (Finding 1) |
| **Lemma `lem:correct`**, `eq:aggform`: `∑ z_i = y + c s₁` | `Aggregation.aggregate_eq` | `Aggregation.lean` | checked, in any module over a field, with `c` acting linearly |
| Lemma `lem:correct`, Lagrange terms `a_i = L_i s_{1,i}` reconstruct `s₁` | `Aggregation.lagrange_monomial`, `lagrange_recon`, `aggregate_lagrange` | `Aggregation.lean` | checked, with module-valued coefficients (`R_q^ℓ` over `Z_q`); needs a **nonempty** quorum |
| Lemma `lem:correct`, second claim: the predicates imply that `Verify` accepts | `Aggregation.verify_of_aggregate` | `Aggregation.lean` | checked **modulo `FIPS204SignerCorrect`** |
| **(O1)** `eq:normgrowth`: `‖∑ z_i‖∞ ≤ t(γ₁−β)` | `Aggregation.normgrowth`, `normgrowth_attained` | `Aggregation.lean` | checked; the bound is attained, so the aggregate of `t ≥ 2` valid responses can fail the verifier |
| **(O2)**: Lagrange coefficients are not short | `Aggregation.lagrange_not_short` | `Aggregation.lean` | one instance checked: quorum `{1,3}`, `L_1 = 4190210 ∈ Z_q`, centred magnitude `4190207 > 2^19`. "Essentially uniform" is not formalized |
| **`eq:rej1`**: of `2γ₁` masks, exactly `2(γ₁−β)−1` pass, per coefficient | `Rejection.coord_count` | `Rejection.lean` | checked; no hypothesis `β < γ₁` is needed |
| `eq:rej1`, all `256ℓ` coefficients | `Rejection.box_count`, `card_B` | `Rejection.lean` | checked, for **every** shift `c s₁` with `‖c s₁‖∞ ≤ β` |
| `eq:rej1` at ML-DSA-65 | `Rejection.mldsa65_z_accept`, `mldsa65_z_accept_bounds`, `mldsa65_no_wrap` | `Rejection.lean` | checked: exactly `(1048183/1048576)^1280 ∈ (0.6188, 0.6189)` (Finding 3) |
| **FST-A11**: joint coins are uniform | `ExactMPC.joint_coin`, `joint_coin_bind` | `ExactMPC.lean` | checked: an honest uniform contribution plus any adversarial contribution drawn **independently** of it is uniform, in any finite group. A rushing adversary is excluded, which is why FST-A11 stays an assumption |
| The prototype's mask sampler: 20 bits minus `γ₁ − 1` | `ExactMPC.centre_bijective`, `mask_coeff_uniform` | `ExactMPC.lean` | checked: uniform on `(−γ₁, γ₁]` whenever the 20 bits are uniform, however produced (`centre_bijective`); `mask_coeff_uniform` covers bits from a joint coin in `ZMod 2^20`. The prototype makes its bits with MP-SPDZ's square-root generation, not a summed coin |
| **FST-T4 (i)**, exactness: `Π_MPC` output is distributed identically to `Sign` | `ExactMPC.mpcLoop_eq`, `fst_t4_exact` | `ExactMPC.lean` | checked, for every attempt budget `R`, every quorum of `t` distinct points, every degree-`< t` sharing and every adversarial seed strategy independent of the honest contributions and across attempts. The output is `(σ, κ)`, or `none` when the budget runs out. `Sign` is the **idealized** signer: an abstract attempt with a fresh mask per attempt. It equals FIPS 204 hedged signing (one `ρ''`, `ExpandMask` at successive counters) only in the random-oracle view. Assumes true inputs from the quorum and guaranteed delivery (FST-A12(a)). The protocol is defined from shares and is never `sign` by definition |
| **FST-T4 (ii)**, security: the corrupt view depends on `sk` only through `(σ, κ)` | `ExactMPC.keyShare_coeffs`, `corruptView_uniform`, `fst_t4_secure` | `ExactMPC.lean` | checked **modulo `EnvelopeSimulatable`** (FST-A10), for any `k ≤ t − 1` corrupt parties with distinct nonzero points: their key shares, envelope view and output equal a simulator's output from `Sign_R(sk, m)`. Static corruption; a simulation equality, not a UC statement |
| **`ε_withhold`** under FST-A12(b) | `ExactMPC.withhold_bound` | `ExactMPC.lean` | checked: with `R` candidates and any adaptive, randomized selection, `Pr[out = x] ≤ R · Pr_Sign[x]`, so at most `log₂ R` bits of min-entropy are lost. Stated for a finite output space, so it applies to the released signature, not to the unbounded `(σ, κ)` |
| **Hyper-invertibility** of the Lagrange extraction matrix (`malicious-committee-security.md`, Lemmas 1 and 5) | `HyperInvertible.extract_apply`, `submatrix_mulVec_eq_zero`, `submatrix_det_ne_zero`, `mpspdz_hyper_invertible` | `HyperInvertible.lean` | checked: every square submatrix of `L_j(b_i)` is invertible, for distinct nodes and points with no point equal to a node, over any field. The entries are MP-SPDZ's `∏_{k≠j} (b_i − a_k)/(a_j − a_k)`. The `Z_q` instance with nodes `0, …, n − 1` and points `n, …, n + m − 1` holds whenever `n + m ≤ q`, covering both `get_randoms(G, 0)` (Lemma 1) and the coins (Lemma 5) |
| **Committee Lemma 2**, combination step: if the padding or some recorded product is wrong, `e₀ + Σ θ_j e_j = 0` for at most `\|E\|^{N−1}` of `θ ∈ E^N` | `CommitteeChecks.combine_true_iff`, `theta_step` | `CommitteeChecks.lean` | checked, over any finite field, stated as `#{θ} · \|E\| ≤ \|E\|^N`; the claim is `dzk_model.verify`'s `X = (r, θ_j x_j)`, `Y = (s, y_j)`, `Z = c₀ + Σ θ_j z_j` with `θ₀ = 1` |
| **Committee Lemma 2**, one level: a false claim survives for at most `2(m−1)` values `ρ ∉ {nodes}` | `CommitteeChecks.one_round`, `sum_parts`, `interp_natDegree`, `interp_eval` | `CommitteeChecks.lean` | checked, for any fan-in `m` and any node set (no distinctness needed for the bound itself); `sum_parts` shows `_compress`'s zero-padded split into parts of size `⌈n/m⌉` preserves `⟨X, Y⟩` |
| **Committee Lemma 2**, union bound: `Pr[pass] ≤ (1 + 2(m−1)L)/(\|E\| − m) = ε_prod` | `CommitteeChecks.union_bound`, `claim_congr`, `claim_step`, `product_check_sound`, `product_check_eps`, `lagrange_ell` | `CommitteeChecks.lean` | checked: the whole check is defined level by level (`claim`), against any adversary whose level-`ℓ` inner products depend on `θ` and `ρ_{<ℓ}` only; `h(m) = Z − Σ_{i<m} h(i)` is built in (`fixSum`). Coins are uniform (`θ` on `E^N`, `ρ` on `E ∖ nodes`): the PRG expansion of `θ` (A3) is not modelled. Distinct nodes, `0 < m < \|E\|`. The bound holds for every `L`; the pass predicate `ClaimTrue (claim … L)` is the protocol's final check `X·Y = Z` once the vectors have length 1, i.e. at the protocol's `L = ⌈log_m(N+1)⌉` |
| **Committee Lemma 8**: `v ∈ F_q^H` off `W` ⇒ `v ∉ W ⊗ E`; then at most one `θ ∈ E` puts `θ v + c` in `W ⊗ E` | `CommitteeChecks.mem_of_lift_mem_spanE`, `inconsistent_caught`, `inconsistent_caught_card`, `inconsistent_sharing_caught`, `mem_shareCode` | `CommitteeChecks.lean` | checked, for any field extension `E/F` and any `F`-subspace `W`, specialised to the degree-`≤ t` share code at the honest points. The descent step `W ⊗ E ∩ F^H = W`, which the note uses without stating, is proved |
| **Committee Lemma 8**, item 2 (opening check): some `u_k ∉ W` ⇒ `Σ θ_i u_i ∈ W ⊗ E` for at most a `1/\|E\|` fraction of `θ` | `CommitteeChecks.opening_check_caught`, `slice_count` | `CommitteeChecks.lean` | checked |
| **Committee Lemma 8**, item 3, `X`: `r` or some `x_j` off `W ⊗ E` ⇒ the final `X` share vector is consistent for at most a `1/\|E\|` fraction of `(θ, ρ)` | `CommitteeChecks.item3_X`, `iterC_single`, `lag_ne_zero`, `compress_fst_eq` | `CommitteeChecks.lean` | checked. The final `X` is `iterC` of `(r, θ_j x_j)`, with the same local linear maps as `compress` on values (`compress_fst_eq`); `iterC_single` gives the nonzero coefficients `a_j(ρ)` |
| **Committee Lemma 8**, item 3, `Y`: `s` or some `y_j` off ⇒ the final `Y` is consistent for at most `L(m−1)/(\|E\| − m)` of the coins | `CommitteeChecks.item3_Y`, `compressVec_count`, `level_count`, `cover_chain`, `step_count` | `CommitteeChecks.lean` | checked, over the zero-padded mixed-radix split of `_compress`. Proved one level at a time: a nonzero off-code part survives a level for at most `m − 1` values of `ρ_ℓ` (a functional vanishing on `W ⊗ E` gives a nonzero scalar polynomial of degree `≤ m−1`). This replaces the note's tensor-basis independence plus Schwartz–Zippel and gives the same bound |
| **Committee Lemma 8**, item 3, `Z`: `c₀` or some `z_j` off, or the adversary makes some `h(i)` (`i ≠ m`) off at some level ⇒ the final `Z` is consistent for at most `1/\|E\| + 2(m−1)L/(\|E\| − m)` | `CommitteeChecks.item3_Z`, `affine_count`, `wfix_notMem`, `zchain_congr` | `CommitteeChecks.lean` | checked, for any `K` distinct interpolation points (bound `(K−1)` per level). The adversary's `h` share vectors may depend on `θ` and the earlier coins. `h(m) = Z − Σ_{i<m} h(i)` is built in (`wfix`) |
| **Committee Lemma 8**, item 3, total: `ε_8 ≤ (2 + 3(m−1)L)/(\|E\| − m)`; with Lemma 2, `ε_prod + ε_8 ≤ (3 + 5(m−1)L)/(\|E\| − m)` | `CommitteeChecks.item3_total`, `check_total`, `check_total_eps` | `CommitteeChecks.lean` | checked; the constants match the note. "Passes" means the last value claim is true **and** all final `X, Y, Z` share vectors lie in `W ⊗ E` (item 1). `W ⊗ E` is any submodule `S` of any `E`-module of share vectors |

### Not formalized

- `thm:main` / `eq:ledger`. The paper states these as a design target with open residual terms.
- The hybrid chain `H_0 → H_5` and the classifier (`ε_classify`).
- `eq:rej2` (≈ 0.317) and the "nearly independent" product (≈ 0.196, ≈ 5.1 attempts). These are heuristics in the paper.
- SHAKE256 itself. The model treats sequential `update` calls as absorbing their concatenation, which is the sponge API's contract.
- FIPS 204 single-signer correctness (`FIPS204SignerCorrect`), including `HighBits` / `UseHint` correctness.
- The MPC-level facts behind committee Lemmas 2 and 8 (that values are defined by `H₀`, Lemma 1's additive errors, Lemma 4's openings).
- Theorem FST-T5 of `docs/cryptography/design-space-boundary-theorems.md`, which is a heuristic model.
- For FST-T4: the MPC itself (FST-A10 is the named hypothesis `EnvelopeSimulatable`), substituted inputs from corrupt quorum members, aborts inside exactness (handled separately by `withhold_bound`), byte-level `ExpandMask` (see `exact-mpc-mask-equivalence.md`), the unbounded rejection loop (proved for every budget `R`, not for the limit), UC composition, adaptive corruption, rushing coin contributions, and the cost statements of DSB-3.5.

## Named hypotheses

- **`FIPS204SignerCorrect`** (`Aggregation.lean`).
  - Fix a key, a message and a challenge. If the mask `y` and the response `z = y + c s₁` pass the signer-side acceptance predicates, the produced candidate verifies.
  - This is the single-signer correctness argument of FIPS 204, which the paper cites for the second claim of `lem:correct`.
  - The Lean statement shows that the aggregated candidate is literally a centralized candidate for mask `∑ y_i`, so this hypothesis is all the second claim needs.

- **`EnvelopeSimulatable`** (`ExactMPC.lean`).
  - In the real execution, what the corrupt parties see inside the MPC envelope can be simulated from their own inputs and the envelope's output.
  - This is the static-corruption simulation property of secure computation (GMW, BGW) that FST-A10 cites.
  - `fst_t4_secure` composes it with exactness and with `lem:privacy` in distribution form (`corruptView_uniform`).

## Findings: where the formalization needed more than the paper states

1. **The code violates `lem:privacy`'s nonzero-point condition for one validator id.**
   - **The defect.** Both dealers map `ValidatorId(id) ↦ id.wrapping_add(1)` as a `u16`:
     - `src/crypto/feldman_vss.rs::x_coordinate_for`;
     - `src/backend/real.rs::x_coordinate_for`.
   - **What it does.** `ValidatorId(65535)` therefore gets the evaluation point `0` (`xcoord_wrap`), and its share is the secret itself (`share_zero`).
   - **Not caught.**
     - Neither `deal_secret` nor `split_seed_shares` rejects id 65535.
     - `verify_share` rejects `x = 0`, but only after the share has been dealt.
   - **Confirmed against the code.** A scratch test (not committed) ran `deal_secret` with receivers `{0, 65535}`. It returned a share with `x = 0` whose elements equal the secret bytes.
   - **Scope of the proof.** The paper's lemma, with party `i` at point `i ∈ {1..n}`, is correct. `privacy_mldsa` proves the code's version for every corrupt set avoiding id 65535.
   - **Fix.** `x_coordinate_for` now uses `checked_add(1)` and fails with `ThresholdError::ValidatorIdOutOfRange` for id 65535. Both dealers reject that id before computing any share. `xcoord` and `xcoord_wrap` above still model the pre-fix map. With the fix, the "avoiding id 65535" hypothesis of `privacy_mldsa` is enforced by the dealers.
2. **`lem:injective` needs explicit width bounds; the code enforces one of them only by accident.**
   - **The bounds.** The encoder writes `validator_set.len() as u16` and `commitments.len() as u16`, and `be16_wrap` shows `|V| = 2^16` and `|V| = 0` encode identically. Injectivity therefore needs `|V|, |Com| < 2^16`.
   - **How the code enforces `|V| < 2^16`.** A set of all 65,536 ids cannot reach the encoder. `CommitmentSet::new` calls `validate_threshold(t, validators.len() as u16)`, that length wraps to `0`, and `t ≥ 1` then fails the check. The bound thus holds in every reachable state, but only through a second truncating cast.
   - **No hypothesis on the label.** The proof holds for every fixed label, so the specific label value is not needed for injectivity.
3. **`eq:rej1`: the exact value is 0.6189; the paper says "≈ 0.620".**
   - **The paper's value.** It uses `e^{-256ℓβ/γ₁} = e^{-0.47852} = 0.61970`.
   - **The exact value.** The exact acceptance probability is `(1048183/1048576)^1280 = 0.618891…`, which rounds to `0.619`. The machine-checked enclosure is `(0.6188, 0.6189)`.
   - **Effect downstream.** The downstream figure of ≈ 5.1 attempts is unaffected at that precision: it is 5.09 with the approximation and 5.10 with the exact value, both using the heuristic `eq:rej2`.
   - **A stronger statement.** The count is exact for every key and challenge, not only on average (`box_count`). The paper's argument already implies this, but the paper does not say it.
   - **No-wrap condition.** `γ₁ + β < q/2` holds (`mldsa65_no_wrap`), so the integer box agrees with FIPS 204's centred check.
4. **`lem:privacy` holds for any `|C| ≤ t − 1`.**
   - The paper's proof treats `|C| = t − 1`. The general case is proved (`fiber_card`).
   - It needs distinct **nonzero** points. That condition is implicit in the paper's choice of points `i ∈ {1..n}`, and it is exactly what Finding 1 breaks in the code.
5. **`lem:correct` needs a nonempty quorum for Lagrange reconstruction.** This is harmless (`t ≥ 1`), but it is a side condition the paper leaves unstated.
6. **Committee Lemma 8, item 3 (`malicious-committee-security.md`): the original argument covered `X` only.** Found while modelling `dzk_model.py`. The note was repaired in `b583c27`, and the repaired item 3 is now checked (`item3_X`, `item3_Y`, `item3_Z`, `item3_total`, `check_total`). The constants `ε_8 ≤ (2 + 3(m−1)L)/(|E| − m)` and `ε_prod + ε_8 ≤ (3 + 5(m−1)L)/(|E| − m)` match the note.
   - **`Y` carries no `θ`.** The claim is `Y = (s, y_1, …)`, so off-code `y_j`'s can cancel at particular `ρ`. The checked bound is `L(m−1)/(|E| − m)`. It is proved level by level, not through the tensor basis `b_j(ρ)`: a nonzero off-code vector survives one compression level for at most `m − 1` values of `ρ_ℓ`.
   - **`Z`.** The old `Z` enters each level only through `h(m)`, and the check's own `h` values may be inconsistent and chosen after `θ`. The checked bound is `1/|E| + 2(m−1)L/(|E| − m)`, via `w_m = π(Z_{ℓ−1}) − Σ_{i<m} π(h(i))` as in the repaired note.
   - **Numerics (minor).** The note gives `≈ 2^-129.9` at `L = 8` and `2^-130.1` at `L = 7` for `(3 + 5·7·L)/(q^6 − 8)`. The exact values are `2^-129.85` and `2^-130.04`. Rounded like the note's Lemma 2 figures, these are `2^-129.8` and `2^-130.0`. The binary-circuit figure `≈ 2^-120` (`2^-120.05`) is right.
   - **Lemma 8, item 2, has an unstated step.** Going from `(θ − θ′) u_k ∈ W ⊗ E` to `u_k ∈ W` needs `W ⊗ E ∩ F_q^H = W`. That fact is true, and it is proved here as `mem_of_lift_mem_spanE`.
   - **Minor (Lemma 2).** `h'` is "fixed by the parties' values `h(1) … h(2m−1)`", but `h(m)` is not a value any party sends. The parties derive it as `Z − Σ_{i<m} h(i)`, and that is why `Σ_{i≤m} h'(i) = Z`. `dzk_model.verify` defaults to `m = 2`, while the note's figures use `m = 8`. The Lean statements cover every `m`.

## Relation to the custody-trees formalization

- **Shared argument.** `Shamir.gmap_bijective` is the custody-trees leaf-replacement argument (`diag(x) · Vandermonde`), restated for any number of points. `Rejection.coord_count` is the one-dimensional case of the custody-trees shift lemma.
- **Separate projects.** Neither project imports the other.
- **Shared pins.** They use the same Lean and Mathlib pins.

## `#print axioms` output

Produced by `lake env lean Axioms.lean`:

```
'LatticeAggregator.Transcript.be_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Transcript.be16_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Transcript.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.gmap_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.fiber_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.privacy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.fiber_card_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.share_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.xcoord_wrap' depends on axioms: [propext]
'LatticeAggregator.Shamir.q_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.xcoord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.xcoord_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Shamir.privacy_mldsa' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Aggregation.aggregate_eq' depends on axioms: [propext, Quot.sound]
'LatticeAggregator.Aggregation.lagrange_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Aggregation.lagrange_recon' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Aggregation.aggregate_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Aggregation.verify_of_aggregate' depends on axioms: [propext, Quot.sound]
'LatticeAggregator.Aggregation.normgrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Aggregation.normgrowth_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Aggregation.lagrange_not_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Rejection.coord_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Rejection.card_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Rejection.box_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Rejection.mldsa65_z_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Rejection.mldsa65_z_accept_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.Rejection.mldsa65_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.map_uniform_of_fiber_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.map_uniform_of_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.joint_coin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.joint_coin_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.centre_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.mask_coeff_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.withhold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.mpcLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.fst_t4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.keyShare_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.corruptView_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.ExactMPC.fst_t4_secure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.HyperInvertible.extract_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.HyperInvertible.submatrix_mulVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.HyperInvertible.submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.HyperInvertible.mpspdz_hyper_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.slice_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.combine_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.theta_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.one_round' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.sum_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.interp_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.interp_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.union_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.claim_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.claim_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.product_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.product_check_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.lagrange_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.mem_of_lift_mem_spanE' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.inconsistent_caught' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.inconsistent_caught_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.opening_check_caught' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.mem_shareCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.inconsistent_sharing_caught' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LatticeAggregator.CommitteeChecks.compress_fst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.lag_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.iterC_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.level_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.compressVec_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.cover_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.step_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.item3_X' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.item3_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.affine_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.wfix_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.zchain_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.item3_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.item3_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.check_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatticeAggregator.CommitteeChecks.check_total_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files

| File | Contents |
|---|---|
| `LatticeAggregator/Transcript.lean` | `lem:injective`: byte-level model of `derive_challenge` |
| `LatticeAggregator/Shamir.lean` | `lem:privacy`, vector form, the code's evaluation points |
| `LatticeAggregator/Aggregation.lean` | `lem:correct`, Lagrange reconstruction, (O1), (O2) |
| `LatticeAggregator/Rejection.lean` | `eq:rej1`, exact at ML-DSA-65 |
| `LatticeAggregator/HyperInvertible.lean` | Hyper-invertibility of MP-SPDZ's Lagrange extraction matrix (committee security Lemmas 1 and 5) |
| `LatticeAggregator/CommitteeChecks.lean` | Committee MPC security Lemma 2 (product check, `ε_prod`) and Lemma 8 (inconsistent sharings, items 1–3, `ε_8`) |
| `LatticeAggregator/ExactMPC.lean` | FST-T4 of `design-space-boundary-theorems.md`: joint coins, exactness, security modulo FST-A10, `ε_withhold` |
| `Axioms.lean` | `#print axioms` for the main theorems; not part of the build target |
