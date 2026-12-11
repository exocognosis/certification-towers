/-
Lemma `lem:correct` (conditional correctness of aggregation), obstruction (O1) `eq:normgrowth`,
and the Lagrange reconstruction behind (O2), LNCS preprint `paper.tex`.

Modelling. `M` is any module over a field `F`; for ML-DSA-65 take `F = Z_q` and `M = R_q^ℓ`.
The challenge acts through an `F`-linear map `c : M →ₗ[F] M` (multiplication by `c ∈ R_q` is
`Z_q`-linear). Lagrange coefficients are scalars in `F`.

* `aggregate_eq`: **`eq:aggform`.** `∑_{i∈S} (y_i + c a_i) = ∑ y_i + c (∑ a_i)`.
* `lagrange_monomial`, `lagrange_recon`: for a nonempty quorum `S` of `t = |S|` distinct points
  and module-valued coefficients `a_0..a_{t-1}`, `∑_{i∈S} L_i • f(x_i) = a_0 = f(0)`, with `L_i`
  the Lagrange basis at `0` (Mathlib `Lagrange.basis`). This is the decomposition
  `s₁ = ∑ L_i s_{1,i}` ("backend-internal masked Lagrange terms") used in `lem:correct`.
* `aggregate_lagrange`: both together: `∑ (y_i + c (L_i • s_{1,i})) = ∑ y_i + c s₁`.
* `verify_of_aggregate`: the second claim of `lem:correct`, **modulo `FIPS204SignerCorrect`**,
  the single-signer correctness of FIPS 204, which is a hypothesis here and not formalized.
* `normgrowth`, `normgrowth_attained`: **(O1).** If every `‖z_i‖∞ ≤ B` then
  `‖∑ z_i‖∞ ≤ T·B`; the bound is attained, so for `T ≥ 2`, `B ≥ 1` the sum exceeds `B`.
* `lagrange_not_short`: an instance of (O2). For the quorum `{1, 3}` the coefficient
  `L_1 = 3·(3−1)⁻¹` is `4190210` in `Z_q`; its centred representative has absolute value
  `4190207 > γ₁ = 2^19`. The paper's "essentially uniform" is not a precise statement and is not
  formalized.
-/
import Mathlib

open Finset Polynomial

namespace LatticeAggregator.Aggregation

/-- **`eq:aggform`.** Summing partial responses `z_i = y_i + c a_i`. -/
theorem aggregate_eq {F M ι : Type*} [Field F] [AddCommGroup M] [Module F M]
    (c : M →ₗ[F] M) (S : Finset ι) (y a : ι → M) :
    ∑ i ∈ S, (y i + c (a i)) = ∑ i ∈ S, y i + c (∑ i ∈ S, a i) := by
  rw [sum_add_distrib, map_sum]

section Lagrange

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- `∑_{i∈S} L_i x_i^j = 0^j` (that is, `[j = 0]`) for `j < |S|`. -/
theorem lagrange_monomial (S : Finset ι) (x : ι → F) (hinj : Set.InjOn x S) {j : ℕ}
    (hj : j < S.card) :
    ∑ i ∈ S, (Lagrange.basis S x i).eval 0 * x i ^ j = (0 : F) ^ j := by
  have hdeg : ((X : F[X]) ^ j).degree < S.card := by
    rw [degree_X_pow]; exact_mod_cast hj
  have h := Lagrange.eq_interpolate_of_eval_eq (fun i => ((X : F[X]) ^ j).eval (x i)) hinj hdeg
    (fun _ _ => rfl)
  have h0 := congrArg (eval 0) h
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h0
  simp only [eval_pow, eval_X, eval_mul, eval_C] at h0
  rw [h0]
  apply sum_congr rfl; intro i _; ring

/-- **Lagrange reconstruction at zero, module-valued.** For a nonempty quorum `S` of distinct
points and a sharing polynomial `f(X) = ∑_{j<|S|} X^j • a_j` with coefficients in any
`F`-module, `∑_{i∈S} L_i • f(x_i) = a_0`. -/
theorem lagrange_recon {M : Type*} [AddCommGroup M] [Module F M] (S : Finset ι) (x : ι → F)
    (hinj : Set.InjOn x S) (hS : S.Nonempty) (a : ℕ → M) :
    ∑ i ∈ S, (Lagrange.basis S x i).eval 0 • ∑ j ∈ range S.card, x i ^ j • a j = a 0 := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul]
  rw [sum_congr rfl fun j hj => by rw [lagrange_monomial S x hinj (mem_range.mp hj)]]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (card_pos.mpr hS))]
  · simp
  · intro j _ hj0
    simp [zero_pow hj0]

/-- **`lem:correct`, first claim, with Lagrange terms.** If the `s_{1,i}` are Shamir shares of
`s₁ = a_0` (degree `< |S|`) and party `i` answers `z_i = y_i + c (L_i • s_{1,i})`, the aggregate
response is `∑ y_i + c s₁`. -/
theorem aggregate_lagrange {M : Type*} [AddCommGroup M] [Module F M] (c : M →ₗ[F] M)
    (S : Finset ι) (x : ι → F) (hinj : Set.InjOn x S) (hS : S.Nonempty) (a : ℕ → M)
    (y : ι → M) :
    ∑ i ∈ S, (y i + c ((Lagrange.basis S x i).eval 0 • ∑ j ∈ range S.card, x i ^ j • a j))
      = ∑ i ∈ S, y i + c (a 0) := by
  rw [aggregate_eq, lagrange_recon S x hinj hS a]

end Lagrange

/-- Single-signer correctness of FIPS 204 for a fixed key, message and challenge: whenever the
mask `y` and the response `z = y + c s₁` pass the signer's acceptance predicates `Accept`
(norm bound, low-bits bound, hint weight), the candidate `cand y z` verifies. This is the
FIPS 204 correctness argument, used by the paper and taken here as a hypothesis. -/
def FIPS204SignerCorrect {M Cand : Type*} [Add M] (c : M → M) (s₁ : M)
    (Accept : M → M → Prop) (cand : M → M → Cand) (Verify : Cand → Prop) : Prop :=
  ∀ y, Accept y (y + c s₁) → Verify (cand y (y + c s₁))

/-- **`lem:correct`, second claim, modulo `FIPS204SignerCorrect`.** If the aggregated mask and
response pass the signer-side acceptance predicates, the unmodified verifier accepts the
assembled candidate: the verifier sees exactly a centralized candidate for mask `∑ y_i`. -/
theorem verify_of_aggregate {F M ι Cand : Type*} [Field F] [AddCommGroup M] [Module F M]
    (c : M →ₗ[F] M) (s₁ : M) (Accept : M → M → Prop) (cand : M → M → Cand)
    (Verify : Cand → Prop) (hF : FIPS204SignerCorrect c s₁ Accept cand Verify)
    (S : Finset ι) (y a : ι → M) (hs : ∑ i ∈ S, a i = s₁)
    (hacc : Accept (∑ i ∈ S, y i) (∑ i ∈ S, (y i + c (a i)))) :
    Verify (cand (∑ i ∈ S, y i) (∑ i ∈ S, (y i + c (a i)))) := by
  rw [aggregate_eq, hs] at hacc ⊢
  exact hF _ hacc

/-! ### (O1) Norm growth -/

/-- **(O1), `eq:normgrowth`.** Coordinate-wise, `|∑_{i∈S} z_i| ≤ |S| · B` when every
`|z_i| ≤ B`. -/
theorem normgrowth {ι : Type*} {n : ℕ} (S : Finset ι) (z : ι → Fin n → ℤ) (B : ℤ)
    (hz : ∀ i ∈ S, ∀ l, |z i l| ≤ B) (l : Fin n) :
    |∑ i ∈ S, z i l| ≤ S.card * B := by
  calc |∑ i ∈ S, z i l| ≤ ∑ i ∈ S, |z i l| := abs_sum_le_sum_abs _ _
    _ ≤ S.card • B := sum_le_card_nsmul _ _ _ fun i hi => hz i hi l
    _ = S.card * B := by rw [nsmul_eq_mul]

/-- **(O1) is attained.** `T` responses that each sit at the bound `B` sum to `T·B`, which
exceeds `B` once `T ≥ 2` and `B ≥ 1`. With `B = γ₁ − β − 1` (the largest coefficient the
verifier accepts) the aggregate of `T ≥ 2` individually valid responses can fail verification. -/
theorem normgrowth_attained (T : ℕ) (B : ℤ) (hT : 2 ≤ T) (hB : 1 ≤ B) :
    ∑ _i : Fin T, B = T * B ∧ B < T * B := by
  refine ⟨by simp, ?_⟩
  have : (2 : ℤ) ≤ T := by exact_mod_cast hT
  nlinarith

/-! ### (O2) Lagrange coefficients are not short -/

/-- **(O2), an instance.** For the quorum `{1, 3}`, `L_1 = 3 · (3 − 1)⁻¹ = 4190210` in `Z_q`,
and its centred representative `4190210 − q = −4190207` exceeds `γ₁ = 2^19` in absolute value. -/
theorem lagrange_not_short :
    (3 : ZMod 8380417) * ((3 : ZMod 8380417) - 1)⁻¹ = 4190210 ∧
      8380417 / 2 < 4190210 ∧ 8380417 - 4190210 = 4190207 ∧ 2 ^ 19 < 4190207 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have h2 : ((3 : ZMod 8380417) - 1) = 2 := by decide
  have hinv : (2 : ZMod 8380417)⁻¹ = 4190209 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  rw [h2, hinv]
  decide

end LatticeAggregator.Aggregation
