import CertTowers.Khintchine
import CertTowers.Renormalization

/-!
# The cascade identification (step 7 of the cascade-domination proof)

The moment recursion that the Khintchine argument produces is

  `r_{ℓ+1}(p) = p! [y^p] ( Σ_k (2k-1)!! r_ℓ(k) y^k / (k! M^k) )^M`,

an exponential-generating-function power. The normalized χ² cascade
`Z_{ℓ+1} = (1/M) Σ_{c<M} Z_ℓ^{(c)} g_c²` has moments given by binomial convolution
of `M` independent copies of `X = Z g²`, with `E X^k = (2k-1)!! E Z^k`.

`rRec_eq_zMom` proves the two recursions equal. The two probabilistic facts used to
read `zMom` as the cascade's moments (Gaussian even moments, and moments of sums
of independent variables as binomial convolutions) are standard and not
formalized here.
-/

namespace CertTowers

open Finset PowerSeries

/-- Moments of a sum of `M` independent copies of a variable with moments `x`:
`S (M+1) x p = Σ_k C(p,k) x_k S M x (p-k)`. -/
def convPow : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, p => if p = 0 then 1 else 0
  | M + 1, x, p => ∑ k ∈ range (p + 1), (p.choose k : ℝ) * x k * convPow M x (p - k)

/-- The exponential generating function of a moment sequence. -/
noncomputable def egf (x : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => x k / k.factorial

/-- `p! [y^p] egf(x)^M = S M x p`: powers of EGFs are binomial convolutions. -/
theorem egf_pow_coeff (x : ℕ → ℝ) : ∀ (M p : ℕ),
    (p.factorial : ℝ) * coeff p (egf x ^ M) = convPow M x p := by
  intro M
  induction M with
  | zero =>
    intro p
    rcases p with _ | p
    · simp [convPow]
    · simp [convPow, coeff_one]
  | succ M ih =>
    intro p
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convPow,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkp : k ≤ p := by simp only [Finset.mem_range] at hk; omega
    have hih := ih (p - k)
    simp only [egf, coeff_mk]
    have hfac : (p.factorial : ℝ) = (p.choose k : ℝ) * k.factorial * (p - k).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkp).symm
    rw [← hih, hfac]
    have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rfl

/-- Homogeneity: scaling the `k`-th moment by `t^k` scales `S` by `t^p`. -/
theorem convPow_smul (t : ℝ) (x : ℕ → ℝ) : ∀ (M p : ℕ),
    convPow M (fun k => x k * t ^ k) p = t ^ p * convPow M x p := by
  intro M
  induction M with
  | zero => intro p; rcases p with _ | p <;> simp [convPow]
  | succ M ih =>
    intro p
    simp only [convPow, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkp : k ≤ p := by simp only [Finset.mem_range] at hk; omega
    have : t ^ p = t ^ k * t ^ (p - k) := by rw [← pow_add, Nat.add_sub_cancel' hkp]
    rw [this]; ring

/-- The paper's recursion, level `ℓ` with fan-in `Ms ℓ`; `rRec Ms 0 = 1` is height 1. -/
noncomputable def rRec (Ms : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | ℓ + 1, p => (p.factorial : ℝ) *
      coeff p ((PowerSeries.mk fun k =>
        (odf k : ℝ) * rRec Ms ℓ k / (k.factorial * (Ms ℓ : ℝ) ^ k)) ^ Ms ℓ)

/-- The cascade's moments: `E Z_{ℓ+1}^p = M^{-p} S(M, k ↦ (2k-1)!! E Z_ℓ^k, p)`. -/
noncomputable def zMom (Ms : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | ℓ + 1, p => convPow (Ms ℓ) (fun k => (odf k : ℝ) * zMom Ms ℓ k) p / (Ms ℓ : ℝ) ^ p

/-- **Cascade identification.** The moment recursion of the bound equals the
moment recursion of the normalized χ² cascade, at every depth and order. -/
theorem rRec_eq_zMom (Ms : ℕ → ℕ) (hMs : ∀ ℓ, 0 < Ms ℓ) : ∀ ℓ p, rRec Ms ℓ p = zMom Ms ℓ p := by
  intro ℓ
  induction ℓ with
  | zero => intro p; simp [rRec, zMom]
  | succ ℓ ih =>
    intro p
    have hM : (Ms ℓ : ℝ) ≠ 0 := by have := hMs ℓ; positivity
    simp only [rRec, zMom]
    set y : ℕ → ℝ := fun k => (odf k : ℝ) * zMom Ms ℓ k
    have hser : (PowerSeries.mk fun k =>
        (odf k : ℝ) * rRec Ms ℓ k / (k.factorial * (Ms ℓ : ℝ) ^ k)) =
        egf (fun k => y k * ((Ms ℓ : ℝ)⁻¹) ^ k) := by
      ext k
      simp only [egf, coeff_mk, y, ih k, inv_pow]
      field_simp
    rw [hser, egf_pow_coeff, convPow_smul, inv_pow]
    field_simp

/-- Consistency with `cascadeE`: for homogeneous fan-in, the second moment of
`zMom` is `1 + cascadeE`. -/
theorem convPow_two (x : ℕ → ℝ) (hx0 : x 0 = 1) : ∀ M : ℕ,
    convPow M x 2 = M * x 2 + M * (M - 1) * x 1 ^ 2 ∧ convPow M x 1 = M * x 1 ∧
      convPow M x 0 = 1 := by
  intro M
  induction M with
  | zero => simp [convPow]
  | succ M ih =>
    obtain ⟨h2, h1, h0⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [convPow, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [Nat.choose, Nat.sub_self, Nat.sub_zero, show 2 - 1 = 1 by rfl, h2, h1, h0, hx0]
      push_cast; ring
    · simp only [convPow, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [Nat.choose, Nat.sub_self, Nat.sub_zero, h1, h0, hx0]
      push_cast; ring
    · simp [convPow, h0, hx0]

theorem zMom_two_eq (M : ℕ) (hM : 0 < M) : ∀ ℓ,
    zMom (fun _ => M) ℓ 2 = 1 + cascadeE M ℓ ∧ zMom (fun _ => M) ℓ 1 = 1 ∧
      zMom (fun _ => M) ℓ 0 = 1 := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  intro ℓ
  induction ℓ with
  | zero => simp [zMom, cascadeE]
  | succ ℓ ih =>
    obtain ⟨h2, h1, h0⟩ := ih
    set x : ℕ → ℝ := fun k => (odf k : ℝ) * zMom (fun _ => M) ℓ k with hxdef
    have hx0 : x 0 = 1 := by simp [hxdef, odf, h0]
    obtain ⟨c2, c1, c0⟩ := convPow_two x hx0 M
    refine ⟨?_, ?_, ?_⟩
    · show convPow M x 2 / (M : ℝ) ^ 2 = 1 + cascadeE M (ℓ + 1)
      rw [c2]
      simp only [hxdef, h2, h1, cascadeE, odf]
      field_simp; ring
    · show convPow M x 1 / (M : ℝ) ^ 1 = 1
      rw [c1]; simp only [hxdef, h1, odf]; field_simp; norm_num
    · show convPow M x 0 / (M : ℝ) ^ 0 = 1
      rw [c0]; simp

theorem convPow_nonneg {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) : ∀ M p, 0 ≤ convPow M x p := by
  intro M
  induction M with
  | zero => intro p; simp only [convPow]; split <;> norm_num
  | succ M ih =>
    intro p
    simp only [convPow]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hx k)) (ih _)

theorem convPow_mono {x y : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (hxy : ∀ k, x k ≤ y k) :
    ∀ M p, convPow M x p ≤ convPow M y p := by
  intro M
  induction M with
  | zero => intro p; exact le_rfl
  | succ M ih =>
    intro p
    simp only [convPow]
    apply Finset.sum_le_sum
    intro k _
    have hy : 0 ≤ y k := (hx k).trans (hxy k)
    have h1 : (p.choose k : ℝ) * x k ≤ (p.choose k : ℝ) * y k :=
      mul_le_mul_of_nonneg_left (hxy k) (by positivity)
    exact mul_le_mul h1 (ih _) (convPow_nonneg hx _ _) (mul_nonneg (by positivity) hy)

/-- **One level of the recursion (steps 4–7).** Premises, each a step of the paper's
proof that is not formalized here:
* `hV`: `E V^p` is the binomial convolution of the children's `E Q^k` (independence, step 4);
* `hQ`: `E Q^k ≤ α^k μ(k)` (Minkowski, step 5);
* `hμ`: the children's moments obey the level-`ℓ` bound `μ(k) ≤ (2k-1)!! σ^{2k} E Z_ℓ^k`.
Conclusion: `(2p-1)!! E V^p ≤ (2p-1)!! (α M σ²)^p E Z_{ℓ+1}^p`, the bound at level `ℓ+1`. -/
theorem level_step (Ms : ℕ → ℕ) (hMs : ∀ ℓ, 0 < Ms ℓ) (ℓ : ℕ) (α σ2 : ℝ) (hα : 0 ≤ α)
    (EV q μ : ℕ → ℝ) (hq0 : ∀ k, 0 ≤ q k)
    (hV : ∀ p, EV p = convPow (Ms ℓ) q p)
    (hQ : ∀ k, q k ≤ α ^ k * μ k)
    (hμ : ∀ k, μ k ≤ (odf k : ℝ) * σ2 ^ k * zMom Ms ℓ k) (p : ℕ) :
    (odf p : ℝ) * EV p ≤ (odf p : ℝ) * (α * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p := by
  have hM : (Ms ℓ : ℝ) ≠ 0 := by have := hMs ℓ; positivity
  have hb : ∀ k, q k ≤ ((odf k : ℝ) * zMom Ms ℓ k) * (α * σ2) ^ k := by
    intro k
    calc q k ≤ α ^ k * μ k := hQ k
      _ ≤ α ^ k * ((odf k : ℝ) * σ2 ^ k * zMom Ms ℓ k) :=
          mul_le_mul_of_nonneg_left (hμ k) (pow_nonneg hα k)
      _ = ((odf k : ℝ) * zMom Ms ℓ k) * (α * σ2) ^ k := by rw [mul_pow]; ring
  have hstep : EV p ≤ (α * σ2) ^ p * convPow (Ms ℓ) (fun k => (odf k : ℝ) * zMom Ms ℓ k) p := by
    rw [hV, ← convPow_smul]
    exact convPow_mono hq0 hb _ _
  have hz : zMom Ms (ℓ + 1) p =
      convPow (Ms ℓ) (fun k => (odf k : ℝ) * zMom Ms ℓ k) p / (Ms ℓ : ℝ) ^ p := rfl
  calc (odf p : ℝ) * EV p
      ≤ (odf p : ℝ) * ((α * σ2) ^ p * convPow (Ms ℓ) (fun k => (odf k : ℝ) * zMom Ms ℓ k) p) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (odf p : ℝ) * (α * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p := by
        rw [hz, mul_pow, mul_pow, mul_pow]
        field_simp

end CertTowers
