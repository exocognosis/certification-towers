import Mathlib
import CertTowers.CascadeId

/-!
# `sec-cascade`: reading the moment recursion as the moments `E Z_ℓ^p` of the cascade

`CertTowers.rRec_eq_zMom` proves that the paper's recursion `r_ℓ(p)` equals `zMom`, the recursion
`E Z_{ℓ+1}^p = M^{-p} S(M, k ↦ (2k−1)!! E Z_ℓ^k, p)`. This file proves, on an arbitrary probability
space with Mathlib's independence, that the random variables of `def:cascade` have these moments:

* `indep_add_moment`, `indep_mul_moment`: for independent `X, Y` with all moments finite,
  `E(X+Y)^p = Σ_k C(p,k) E X^k E Y^{p−k}` and `E(XY)^k = E X^k E Y^k`.
* `indep_sum_moment`: for mutually independent `X_c` with common moments `x`,
  `E(Σ_{c∈s} X_c)^p = convPow |s| x p` (binomial convolution).
* `cascade_level_step`: **if `Z^{(c)}` and `g_c` (`c < M = Ms ℓ`) are mutually independent (as pairs,
  and within each pair), `E (Z^{(c)})^k = zMom Ms ℓ k` and `E g_c^{2k} = (2k−1)!!`, then
  `M^{-1} Σ_c Z^{(c)} g_c²` has `p`-th moment `zMom Ms (ℓ+1) p`.** Index convention of `CascadeId`:
  `zMom Ms 0 = E Z_1^· = 1` (`cascade_base`), so `zMom Ms ℓ` is `E Z_{ℓ+1}^·` and `Ms ℓ` is the fan-in
  `M_{ℓ+2}` of `def:cascade`; by induction on `ℓ` every construction of `def:cascade` has
  `E Z_{ℓ+1}^p = zMom Ms ℓ p = rRec Ms ℓ p` (`cascade_level_step_rRec`).

Hypotheses, not proved here: the Gaussian even moments `E g^{2k} = (2k−1)!!` (not in Mathlib) and the
finiteness of all moments of `Z^{(c)}` and `g_c`; and the construction of a probability space carrying
independent copies at every level.
-/

open MeasureTheory ProbabilityTheory Finset

namespace CertTowers.AlgCascade

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Moments of an independent sum**: `E(X+Y)^p = Σ_k C(p,k) E X^k E Y^{p−k}`. -/
theorem indep_add_moment {X Y : Ω → ℝ} (hXY : IndepFun X Y μ) (hX : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) μ)
    (hY : ∀ k : ℕ, Integrable (fun ω => Y ω ^ k) μ) (p : ℕ) :
    Integrable (fun ω => (X ω + Y ω) ^ p) μ ∧
      ∫ ω, (X ω + Y ω) ^ p ∂μ =
        ∑ k ∈ range (p + 1), (p.choose k : ℝ) * (∫ ω, X ω ^ k ∂μ) * ∫ ω, Y ω ^ (p - k) ∂μ := by
  have hind : ∀ k j : ℕ, IndepFun (fun ω => X ω ^ k) (fun ω => Y ω ^ j) μ := fun k j =>
    hXY.comp (measurable_id.pow_const k) (measurable_id.pow_const j)
  have hterm : ∀ k j : ℕ, Integrable (fun ω => X ω ^ k * Y ω ^ j) μ := fun k j =>
    (hind k j).integrable_mul (hX k) (hY j)
  have hexp : (fun ω => (X ω + Y ω) ^ p) =
      fun ω => ∑ k ∈ range (p + 1), (p.choose k : ℝ) * (X ω ^ k * Y ω ^ (p - k)) := by
    funext ω; rw [add_pow]; refine sum_congr rfl fun k _ => ?_; ring
  refine ⟨?_, ?_⟩
  · rw [hexp]; exact integrable_finsetSum _ fun k _ => (hterm k (p - k)).const_mul _
  · rw [hexp, integral_finsetSum _ fun k _ => (hterm k (p - k)).const_mul _]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, mul_assoc]
    congr 1
    exact (hind k (p - k)).integral_mul_eq_mul_integral (hX k).aestronglyMeasurable
      (hY (p - k)).aestronglyMeasurable

/-- **Moments of an independent product**: `E(XY)^k = E X^k E Y^k`. -/
theorem indep_mul_moment {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hX : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) μ)
    (hY : ∀ k : ℕ, Integrable (fun ω => Y ω ^ k) μ) (k : ℕ) :
    Integrable (fun ω => (X ω * Y ω) ^ k) μ ∧
      ∫ ω, (X ω * Y ω) ^ k ∂μ = (∫ ω, X ω ^ k ∂μ) * ∫ ω, Y ω ^ k ∂μ := by
  have hind : IndepFun (fun ω => X ω ^ k) (fun ω => Y ω ^ k) μ :=
    hXY.comp (measurable_id.pow_const k) (measurable_id.pow_const k)
  have e : (fun ω => (X ω * Y ω) ^ k) = fun ω => X ω ^ k * Y ω ^ k := by funext ω; rw [mul_pow]
  rw [e]
  exact ⟨hind.integrable_mul (hX k) (hY k),
    hind.integral_mul_eq_mul_integral (hX k).aestronglyMeasurable (hY k).aestronglyMeasurable⟩

/-- **Moments of a sum of mutually independent variables** with common moments `x`: the binomial
convolution `convPow`. -/
theorem indep_sum_moment [IsProbabilityMeasure μ] {M : ℕ} (X : Fin M → Ω → ℝ) (hind : iIndepFun X μ)
    (hm : ∀ c, Measurable (X c)) (x : ℕ → ℝ) (hint : ∀ c (k : ℕ), Integrable (fun ω => X c ω ^ k) μ)
    (hmom : ∀ c (k : ℕ), ∫ ω, X c ω ^ k ∂μ = x k) (s : Finset (Fin M)) :
    ∀ p : ℕ, Integrable (fun ω => (∑ c ∈ s, X c ω) ^ p) μ ∧
      ∫ ω, (∑ c ∈ s, X c ω) ^ p ∂μ = convPow s.card x p := by
  induction s using Finset.induction_on with
  | empty =>
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [convPow]
    · simp [convPow, zero_pow hp.ne', hp.ne']
  | insert j s hj ih =>
    intro p
    have hsm : Measurable fun ω => ∑ c ∈ s, X c ω := Finset.measurable_sum s fun c _ => hm c
    have hI : IndepFun (X j) (fun ω => ∑ c ∈ s, X c ω) μ := by
      have h := (hind.indepFun_finsetSum_of_notMem hm hj).symm
      have e : (∑ c ∈ s, X c) = fun ω => ∑ c ∈ s, X c ω := by funext ω; simp [Finset.sum_apply]
      rwa [e] at h
    have hA := indep_add_moment hI (hint j) (fun k => (ih k).1) p
    have e2 : (fun ω => (∑ c ∈ insert j s, X c ω) ^ p) = fun ω => (X j ω + ∑ c ∈ s, X c ω) ^ p := by
      funext ω; rw [sum_insert hj]
    rw [e2, card_insert_of_notMem hj]
    refine ⟨hA.1, ?_⟩
    rw [hA.2, convPow]
    refine sum_congr rfl fun k _ => ?_
    rw [hmom j k, (ih (p - k)).2]

/-- **`def:cascade`, one level.** If the pairs `(Z^{(c)}, g_c)`, `c < M = Ms ℓ`, are mutually
independent, `Z^{(c)}` and `g_c` are independent, `E (Z^{(c)})^k = zMom Ms ℓ k` (copies of `Z_{ℓ+1}`),
`E g_c^{2k} = (2k−1)!!` and all moments are finite, then `Z_{ℓ+2} = M^{-1} Σ_c Z^{(c)} g_c²` has
`E Z_{ℓ+2}^p = zMom Ms (ℓ+1) p`. -/
theorem cascade_level_step [IsProbabilityMeasure μ] (Ms : ℕ → ℕ) (ℓ : ℕ) (Z G : Fin (Ms ℓ) → Ω → ℝ)
    (hpair : iIndepFun (fun c ω => (Z c ω, G c ω)) μ) (hZG : ∀ c, IndepFun (Z c) (G c) μ)
    (hZm : ∀ c, Measurable (Z c)) (hGm : ∀ c, Measurable (G c))
    (hZi : ∀ c (k : ℕ), Integrable (fun ω => Z c ω ^ k) μ)
    (hGi : ∀ c (k : ℕ), Integrable (fun ω => G c ω ^ k) μ)
    (hZmom : ∀ c (k : ℕ), ∫ ω, Z c ω ^ k ∂μ = zMom Ms ℓ k)
    (hGmom : ∀ c (k : ℕ), ∫ ω, G c ω ^ (2 * k) ∂μ = odf k) (p : ℕ) :
    ∫ ω, ((Ms ℓ : ℝ)⁻¹ * ∑ c, Z c ω * G c ω ^ 2) ^ p ∂μ = zMom Ms (ℓ + 1) p := by
  set X : Fin (Ms ℓ) → Ω → ℝ := fun c ω => Z c ω * G c ω ^ 2
  have hXind : iIndepFun X μ :=
    hpair.comp (fun _ (zg : ℝ × ℝ) => zg.1 * zg.2 ^ 2) (fun _ => by fun_prop)
  have hXm : ∀ c, Measurable (X c) := fun c => (hZm c).mul ((hGm c).pow_const 2)
  have hG2 : ∀ c (k : ℕ), Integrable (fun ω => (G c ω ^ 2) ^ k) μ := fun c k => by
    simpa [← pow_mul] using hGi c (2 * k)
  have hZG2 : ∀ c, IndepFun (Z c) (fun ω => G c ω ^ 2) μ := fun c =>
    (hZG c).comp measurable_id (measurable_id.pow_const 2)
  have hXi : ∀ c (k : ℕ), Integrable (fun ω => X c ω ^ k) μ := fun c k =>
    (indep_mul_moment (hZG2 c) (hZi c) (hG2 c) k).1
  have hXmom : ∀ c (k : ℕ), ∫ ω, X c ω ^ k ∂μ = (odf k : ℝ) * zMom Ms ℓ k := fun c k => by
    rw [(indep_mul_moment (hZG2 c) (hZi c) (hG2 c) k).2, hZmom]
    have : ∫ ω, (G c ω ^ 2) ^ k ∂μ = odf k := by simpa [← pow_mul] using hGmom c k
    rw [this, mul_comm]
  have hS := (indep_sum_moment X hXind hXm _ hXi hXmom univ p).2
  rw [card_univ, Fintype.card_fin] at hS
  simp only [mul_pow, inv_pow]
  rw [integral_const_mul]
  change ((Ms ℓ : ℝ) ^ p)⁻¹ * ∫ ω, (∑ c, X c ω) ^ p ∂μ = zMom Ms (ℓ + 1) p
  rw [hS, zMom, div_eq_inv_mul]

/-- `Z_1 = 1` has `E Z_1^p = 1 = zMom Ms 0 p` (`zMom Ms 0` is height 1). -/
theorem cascade_base [IsProbabilityMeasure μ] (p : ℕ) (Ms : ℕ → ℕ) : ∫ _ω, (1 : ℝ) ^ p ∂μ = zMom Ms 0 p := by
  simp [zMom]

/-- **The bound's recursion is the cascade's moments**: with `cascade_level_step` and
`rRec_eq_zMom`, copies with moments `rRec Ms ℓ` give `M^{-1} Σ_c Z^{(c)} g_c²` the moments
`rRec Ms (ℓ+1)` (`rRec Ms 0` is height 1). -/
theorem cascade_level_step_rRec [IsProbabilityMeasure μ] (Ms : ℕ → ℕ) (hMs : ∀ ℓ, 0 < Ms ℓ) (ℓ : ℕ)
    (Z G : Fin (Ms ℓ) → Ω → ℝ)
    (hpair : iIndepFun (fun c ω => (Z c ω, G c ω)) μ) (hZG : ∀ c, IndepFun (Z c) (G c) μ)
    (hZm : ∀ c, Measurable (Z c)) (hGm : ∀ c, Measurable (G c))
    (hZi : ∀ c (k : ℕ), Integrable (fun ω => Z c ω ^ k) μ)
    (hGi : ∀ c (k : ℕ), Integrable (fun ω => G c ω ^ k) μ)
    (hZmom : ∀ c (k : ℕ), ∫ ω, Z c ω ^ k ∂μ = rRec Ms ℓ k)
    (hGmom : ∀ c (k : ℕ), ∫ ω, G c ω ^ (2 * k) ∂μ = odf k) (p : ℕ) :
    ∫ ω, ((Ms ℓ : ℝ)⁻¹ * ∑ c, Z c ω * G c ω ^ 2) ^ p ∂μ = rRec Ms (ℓ + 1) p := by
  rw [rRec_eq_zMom Ms hMs]
  exact cascade_level_step Ms ℓ Z G hpair hZG hZm hGm hZi hGi
    (fun c k => by rw [hZmom, rRec_eq_zMom Ms hMs]) hGmom p

end CertTowers.AlgCascade
