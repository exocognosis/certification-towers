import Mathlib

/-!
# Renormalization lemmas behind the two aggregation results

* `block_cauchy_schwarz`, `hint_operator_levels`: the per-level and total bound
  on the hint operator of a multi-hop additive aggregation tree. A level whose
  nodes partition the hidden leaves contributes at most `Λ^{2(L-j)} / ρ^{2(L-j)}`
  times `‖x‖²`, and the levels sum to at most `1 / (1 - Λ²/ρ²)` when `ρ² > Λ²`,
  uniformly in the depth.
* `cascade_second_moment_le`: the normalized χ² cascade
  `e_{ℓ+1} = (3 e_ℓ + 2) / M`, `e_0 = 0`, where `e_ℓ = E[Z_ℓ²] - 1`, stays below
  `2 / (M - 3)` at every depth when `M > 3`: Kahane–Peyrière at order 2.
-/

namespace CertTowers

open Finset

/-- One level of the tree: nodes `b ∈ blocks`, node `b` reading the hidden leaves
`B b` with weights `a`. The squared node values sum to at most `C` times the
squared mass of the leaves, if every node's weight vector has squared norm `≤ C`. -/
theorem block_cauchy_schwarz {ι κ : Type*} (blocks : Finset κ) (B : κ → Finset ι)
    (a x : ι → ℝ) {C : ℝ} (hC : ∀ b ∈ blocks, ∑ h ∈ B b, a h ^ 2 ≤ C) :
    ∑ b ∈ blocks, (∑ h ∈ B b, a h * x h) ^ 2 ≤ C * ∑ b ∈ blocks, ∑ h ∈ B b, x h ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  calc (∑ h ∈ B b, a h * x h) ^ 2
      ≤ (∑ h ∈ B b, a h ^ 2) * ∑ h ∈ B b, x h ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ C * ∑ h ∈ B b, x h ^ 2 :=
        mul_le_mul_of_nonneg_right (hC b hb) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Summing the levels: with ratio `r = Λ²/ρ² < 1`, the hint operator's norm is
at most `1/(1-r)` times one level's, whatever the depth `L`. -/
theorem hint_operator_levels (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ i ∈ range (L + 1), r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1) (L + 1)]
  have h1 : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ (L + 1) := pow_nonneg hr0 _
  have heq : (r ^ (L + 1) - 1) / (r - 1) = (1 - r ^ (L + 1)) / (1 - r) := by
    rw [← neg_sub 1 (r ^ (L + 1)), ← neg_sub 1 r, neg_div_neg_eq]
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- At the borderline `ρ² = Λ²` (natural aggregation, `ρ = √k`), the factor is
exactly the number of levels. -/
theorem hint_operator_borderline (L : ℕ) : ∑ _i ∈ range (L + 1), (1 : ℝ) ^ _i = L + 1 := by
  simp

/-- Second moment of the normalized χ² cascade. -/
noncomputable def cascadeE (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (3 * cascadeE M n + 2) / M

theorem cascade_second_moment_le (M : ℝ) (hM : 3 < M) (n : ℕ) :
    cascadeE M n ≤ 2 / (M - 3) := by
  have hM3 : 0 < M - 3 := by linarith
  have hfix : 0 ≤ 2 / (M - 3) := div_nonneg (by norm_num) hM3.le
  induction n with
  | zero => simpa [cascadeE] using hfix
  | succ n ih =>
    simp only [cascadeE]
    rw [div_le_div_iff₀ (by linarith) hM3]
    have : 3 * cascadeE M n ≤ 3 * (2 / (M - 3)) := by linarith
    have key : (3 * (2 / (M - 3)) + 2) * (M - 3) = 2 * M := by
      field_simp; ring
    nlinarith [key, this, hM3]

theorem cascade_second_moment_nonneg (M : ℝ) (hM : 0 < M) (n : ℕ) : 0 ≤ cascadeE M n := by
  induction n with
  | zero => simp [cascadeE]
  | succ n ih => simp only [cascadeE]; positivity

end CertTowers
