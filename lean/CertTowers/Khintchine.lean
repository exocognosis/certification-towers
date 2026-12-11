import Mathlib

/-!
# Khintchine's inequality with the Gaussian constant, for all even moments

Step 3 of the cascade-domination proof: for real `a₁,…,aₙ` and independent
uniform signs `ε`, `E[(Σ aᵢ εᵢ)^{2p}] ≤ (2p-1)!! (Σ aᵢ²)^p`. Expectations are exact
finite averages over all `2^n` sign vectors.

The proof is by induction on `n`. Averaging over the new sign keeps the even
binomial terms, and the termwise comparison is the identity
`C(2p,2k) (2k-1)!! (2p-2k-1)!! = (2p-1)!! C(p,k)` (`choose_mul_odf`), which is the
statement that two independent Gaussians add.
-/

namespace CertTowers

open Finset

/-- The odd double factorial `(2k-1)!!`, with `(-1)!! = 1`. -/
def odf : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * odf k

theorem odf_pos (k : ℕ) : 0 < odf k := by
  induction k with
  | zero => simp [odf]
  | succ k ih => simp only [odf]; positivity

theorem odf_mul (k : ℕ) : odf k * 2 ^ k * k.factorial = (2 * k).factorial := by
  induction k with
  | zero => simp [odf]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h2, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), ← ih,
      Nat.factorial_succ k, odf, pow_succ]
    ring

/-- `C(2p,2k) (2k-1)!! (2p-2k-1)!! = (2p-1)!! C(p,k)`. -/
theorem choose_mul_odf {p k : ℕ} (hk : k ≤ p) :
    (2 * p).choose (2 * k) * odf k * odf (p - k) = odf p * p.choose k := by
  have hpos : 0 < 2 ^ p * k.factorial * (p - k).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hsplit : 2 ^ p = 2 ^ k * 2 ^ (p - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h2 : 2 * p - 2 * k = 2 * (p - k) := by omega
  have hL : (2 * p).choose (2 * k) * odf k * odf (p - k) *
      (2 ^ p * k.factorial * (p - k).factorial) = (2 * p).factorial := by
    rw [hsplit]
    have e1 := odf_mul k
    have e2 := odf_mul (p - k)
    have e3 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * p by omega)
    rw [h2] at e3
    calc (2 * p).choose (2 * k) * odf k * odf (p - k) *
          (2 ^ k * 2 ^ (p - k) * k.factorial * (p - k).factorial)
        = (2 * p).choose (2 * k) * (odf k * 2 ^ k * k.factorial) *
            (odf (p - k) * 2 ^ (p - k) * (p - k).factorial) := by ring
      _ = (2 * p).factorial := by rw [e1, e2, e3]
  have hR : odf p * p.choose k * (2 ^ p * k.factorial * (p - k).factorial) =
      (2 * p).factorial := by
    have e1 := odf_mul p
    have e3 := Nat.choose_mul_factorial_mul_factorial hk
    calc odf p * p.choose k * (2 ^ p * k.factorial * (p - k).factorial)
        = odf p * 2 ^ p * (p.choose k * k.factorial * (p - k).factorial) := by ring
      _ = (2 * p).factorial := by rw [e3, e1]
  rw [hL, hR]

/-- `C(2p,2k) (2p-2k-1)!! ≤ (2p-1)!! C(p,k)`: the Rademacher term is at most the
Gaussian term, because `(2k-1)!! ≥ 1`. -/
theorem choose_odf_le {p k : ℕ} (hk : k ≤ p) :
    (2 * p).choose (2 * k) * odf (p - k) ≤ odf p * p.choose k := by
  rw [← choose_mul_odf hk, mul_right_comm]
  exact Nat.le_mul_of_pos_right _ (odf_pos k) |>.trans (le_of_eq (by ring))

/-! ## Rademacher averages -/

/-- A sign as a real number. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- `Σ aᵢ εᵢ`. -/
def rsum {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) : ℝ := ∑ i, a i * sgn (e i)

/-- The exact average over all `2^n` sign vectors. -/
noncomputable def ravg (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ := (∑ e, f e) / 2 ^ n

theorem ravg_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ravg (n + 1) f =
      (ravg n (fun e => f (Fin.cons true e)) + ravg n (fun e => f (Fin.cons false e))) / 2 := by
  unfold ravg
  have h := Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun x : Bool × (Fin n → Bool) => f (Fin.cons x.1 x.2)) f (fun x => rfl)
  rw [← h, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  field_simp

theorem rsum_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool) (e : Fin n → Bool) :
    rsum a (Fin.cons b e) = a 0 * sgn b + rsum (fun i => a i.succ) e := by
  simp [rsum, Fin.sum_univ_succ]

theorem ravg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    ravg n (fun e => ∑ k ∈ s, g k e) = ∑ k ∈ s, ravg n (g k) := by
  unfold ravg
  rw [Finset.sum_comm, Finset.sum_div]

theorem ravg_const_mul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    ravg n (fun e => c * f e) = c * ravg n f := by
  unfold ravg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Averaging over one sign keeps the even binomial terms. -/
theorem even_part (c s : ℝ) (p : ℕ) :
    ((c + s) ^ (2 * p) + (-c + s) ^ (2 * p)) / 2 =
      ∑ k ∈ range (p + 1), ((2 * p).choose (2 * k) : ℝ) * c ^ (2 * k) * s ^ (2 * (p - k)) := by
  rw [add_pow, add_pow, ← Finset.sum_add_distrib, Finset.sum_div]
  set F : ℕ → ℝ := fun j => (c ^ j * s ^ (2 * p - j) * ((2 * p).choose j : ℝ) +
      (-c) ^ j * s ^ (2 * p - j) * ((2 * p).choose j : ℝ)) / 2 with hF
  have hodd : ∀ j, ¬ Even j → F j = 0 := by
    intro j hj
    rw [Nat.not_even_iff_odd] at hj
    simp [hF, hj.neg_pow]
  have heven : ∀ k, F (2 * k) = ((2 * p).choose (2 * k) : ℝ) * c ^ (2 * k) * s ^ (2 * (p - k)) := by
    intro k
    have : 2 * p - 2 * k = 2 * (p - k) := by omega
    simp only [hF, this, (even_two_mul k).neg_pow]
    ring
  apply Finset.sum_bij_ne_zero (fun j _ _ => j / 2)
  · intro j hj _
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j₁ _ h₁ j₂ _ h₂ heq
    have e₁ : Even j₁ := by by_contra h; exact h₁ (hodd j₁ h)
    have e₂ : Even j₂ := by by_contra h; exact h₂ (hodd j₂ h)
    obtain ⟨u, rfl⟩ := e₁
    obtain ⟨v, rfl⟩ := e₂
    omega
  · intro k hk hne
    refine ⟨2 * k, ?_, ?_, ?_⟩
    · simp only [Finset.mem_range] at hk ⊢; omega
    · show F (2 * k) ≠ 0
      rw [heven]; exact hne
    · omega
  · intro j _ hne
    have e : Even j := by by_contra h; exact hne (hodd j h)
    obtain ⟨u, rfl⟩ := e
    have : (u + u) / 2 = u := by omega
    rw [this, show u + u = 2 * u by ring]
    show F (2 * u) = _
    rw [heven]

/-- **Khintchine with the Gaussian constant.** For independent uniform signs,
`E[(Σ aᵢ εᵢ)^{2p}] ≤ (2p-1)!! (Σ aᵢ²)^p`. -/
theorem khintchine : ∀ (n : ℕ) (a : Fin n → ℝ) (p : ℕ),
    ravg n (fun e => rsum a e ^ (2 * p)) ≤ (odf p : ℝ) * (∑ i, a i ^ 2) ^ p := by
  intro n
  induction n with
  | zero =>
    intro a p
    rcases p with _ | p
    · simp [ravg, rsum, odf]
    · simp [ravg, rsum]
  | succ n ih =>
    intro a p
    set c := a 0
    set a' : Fin n → ℝ := fun i => a i.succ
    set V := ∑ i, a' i ^ 2
    have hV : ∑ i, a i ^ 2 = c ^ 2 + V := by simp [Fin.sum_univ_succ, c, V, a']
    have hstep : ravg (n + 1) (fun e => rsum a e ^ (2 * p)) =
        ravg n (fun e => ((c + rsum a' e) ^ (2 * p) + (-c + rsum a' e) ^ (2 * p)) / 2) := by
      rw [ravg_succ]
      simp only [rsum_cons, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg_one]
      unfold ravg
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.sum_div]
      congr 1; ext e; ring
    rw [hstep, hV]
    simp only [even_part]
    rw [ravg_sum]
    simp only [mul_assoc]
    simp only [ravg_const_mul]
    -- bound each term by the inductive hypothesis, then by the Gaussian term
    calc ∑ k ∈ range (p + 1), ((2 * p).choose (2 * k) : ℝ) * (c ^ (2 * k) *
            ravg n (fun e => rsum a' e ^ (2 * (p - k))))
        ≤ ∑ k ∈ range (p + 1), ((2 * p).choose (2 * k) : ℝ) * (c ^ (2 * k) *
            ((odf (p - k) : ℝ) * V ^ (p - k))) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left (ih a' (p - k))
          rw [pow_mul]; positivity
      _ ≤ ∑ k ∈ range (p + 1), (odf p : ℝ) * ((c ^ 2) ^ k * V ^ (p - k) * (p.choose k : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkp : k ≤ p := by simp only [Finset.mem_range] at hk; omega
          have hcmp : ((2 * p).choose (2 * k) : ℝ) * (odf (p - k) : ℝ) ≤
              (odf p : ℝ) * (p.choose k : ℝ) := by exact_mod_cast choose_odf_le hkp
          have hnn : 0 ≤ (c ^ 2) ^ k * V ^ (p - k) := by
            have : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
            positivity
          calc ((2 * p).choose (2 * k) : ℝ) * (c ^ (2 * k) * ((odf (p - k) : ℝ) * V ^ (p - k)))
              = (((2 * p).choose (2 * k) : ℝ) * (odf (p - k) : ℝ)) * ((c ^ 2) ^ k * V ^ (p - k)) := by
                rw [← pow_mul]; ring
            _ ≤ ((odf p : ℝ) * (p.choose k : ℝ)) * ((c ^ 2) ^ k * V ^ (p - k)) :=
                mul_le_mul_of_nonneg_right hcmp hnn
            _ = (odf p : ℝ) * ((c ^ 2) ^ k * V ^ (p - k) * (p.choose k : ℝ)) := by ring
      _ = (odf p : ℝ) * (c ^ 2 + V) ^ p := by rw [add_pow, Finset.mul_sum]

end CertTowers
