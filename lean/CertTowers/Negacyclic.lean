import Mathlib

/-!
# Step 1 of cascade domination: coefficients of a negacyclic product

In `ℤ[X]/(X^d + 1)`, the canonical representative of `w * y` (division by the
monic `X^d + 1`, Mathlib's `%ₘ`) has, for `w` and `y` of degree `< d`,

  `coeff j = Σ_{t < d} w_t · (y_{j-t} if t ≤ j, else -y_{j+d-t})`.

With `w ∈ T_α`, whose coefficients are `0` off a support `P` and `±1` on it, this
is the signed sum `Σ_{t ∈ P} ε_t s(j,t) y[(j - t) mod d]` that the cascade proof
starts from (step 1).
-/

namespace CertTowers

open Polynomial Finset

/-- The negacyclic reduction of `p`: coefficient `j < d` is `p_j - p_{j+d}`. -/
noncomputable def negRed (d : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ range d, C (p.coeff j - p.coeff (j + d)) * X ^ j

theorem negRed_coeff (d : ℕ) (p : ℤ[X]) (n : ℕ) :
    (negRed d p).coeff n = if n < d then p.coeff n - p.coeff (n + d) else 0 := by
  simp only [negRed, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem negRed_degree_lt (d : ℕ) (p : ℤ[X]) : (negRed d p).degree < d := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  rw [negRed_coeff]
  simp [show ¬ n < d by omega]

theorem dvd_sub_negRed (d : ℕ) (p : ℤ[X]) (hp : p.natDegree < 2 * d) :
    (X ^ d + C 1 : ℤ[X]) ∣ p - negRed d p := by
  refine ⟨∑ k ∈ range d, C (p.coeff (k + d)) * X ^ k, ?_⟩
  ext n
  have hQ : ∀ m, (∑ k ∈ range d, C (p.coeff (k + d)) * X ^ k : ℤ[X]).coeff m =
      if m < d then p.coeff (m + d) else 0 := by
    intro m
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  rw [coeff_sub, negRed_coeff, add_mul, coeff_add, coeff_X_pow_mul', C_1, one_mul, hQ, hQ]
  by_cases h1 : n < d
  · simp [h1, show ¬ d ≤ n by omega]
  · by_cases h2 : n < 2 * d
    · simp [h1, show d ≤ n by omega, show n - d < d by omega, Nat.sub_add_cancel (show d ≤ n by omega)]
    · have hz : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h1, hz, show d ≤ n by omega, show ¬ (n - d < d) by omega]

/-- The canonical representative of `p` modulo `X^d + 1` is `negRed d p`. -/
theorem modByMonic_negacyclic (d : ℕ) (hd : 0 < d) (p : ℤ[X]) (hp : p.natDegree < 2 * d) :
    p %ₘ (X ^ d + C 1) = negRed d p := by
  have hm : (X ^ d + C 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (by omega)
  rw [modByMonic_eq_of_dvd_sub hm (dvd_sub_negRed d p hp)]
  rw [(modByMonic_eq_self_iff hm).2]
  rw [degree_X_pow_add_C hd]
  exact negRed_degree_lt d p

/-- **Step 1.** The coefficients of a negacyclic product are signed sums. -/
theorem negacyclic_coeff (d : ℕ) (hd : 0 < d) (w y : ℤ[X]) (hw : w.natDegree < d)
    (hy : y.natDegree < d) (j : ℕ) (hj : j < d) :
    ((w * y) %ₘ (X ^ d + C 1)).coeff j =
      ∑ t ∈ range d, w.coeff t * (if t ≤ j then y.coeff (j - t) else -y.coeff (j + d - t)) := by
  have hdeg : (w * y).natDegree < 2 * d := by
    have := natDegree_mul_le (p := w) (q := y); omega
  rw [modByMonic_negacyclic d hd _ hdeg, negRed_coeff]
  simp only [hj, ↓reduceIte]
  -- low part: coefficient j of w * y
  have hlow : (w * y).coeff j =
      ∑ t ∈ range d, if t ≤ j then w.coeff t * y.coeff (j - t) else 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
  -- high part: coefficient j + d of w * y, folded back by X^d = -1
  have hhigh : (w * y).coeff (j + d) =
      ∑ t ∈ range d, if t ≤ j then 0 else w.coeff t * y.coeff (j + d - t) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (j + d).succ = d + (j + 1) by omega, Finset.sum_range_add]
    have hzero : ∑ x ∈ range (j + 1), w.coeff (d + x) * y.coeff (j + d - (d + x)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [coeff_eq_zero_of_natDegree_lt (show w.natDegree < d + x by omega), zero_mul]
    simp only at hzero ⊢
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    split_ifs with h
    · rw [coeff_eq_zero_of_natDegree_lt (show y.natDegree < j + d - t by omega), mul_zero]
    · rfl
  rw [hlow, hhigh, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

end CertTowers
