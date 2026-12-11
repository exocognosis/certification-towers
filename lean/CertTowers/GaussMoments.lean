import Mathlib
import CertTowers.AlgCascade

/-!
# `sec-cascade`: the Gaussian even moments, discharged

`AlgCascade.cascade_level_step` assumes `E g^{2k} = (2k−1)!!` and that every moment of `g` is finite
("not in Mathlib"). Both hold for the standard Gaussian `gaussianReal 0 1`:

* `odf_eq_doubleFactorial`: the project's `odf k` is Mathlib's `(2k−1)‼`;
* `gaussian_even_moment`: `∫ x^{2k} d(gaussianReal 0 1) = odf k`, from the density, the
  even-function split `integral_comp_abs`, `integral_rpow_mul_exp_neg_mul_rpow` and
  `Real.Gamma_nat_add_half`;
* `gaussian_moment_integrable`: every `x^k` is integrable (`memLp_id_gaussianReal`);
* `cascade_level_step_gaussian`: `cascade_level_step` with the hypotheses on `g` replaced by
  "each `g_c` has law `gaussianReal 0 1`".

* `cascade_level_integrable_gaussian`: the next level's moments are finite, so the
  integrability hypothesis on `Z^{(c)}` need only be assumed at height 1 (`Z_1 = 1`).

* `cascade_exists`, `cascade_exists_rRec`: the cascade itself, constructed level by level on
  `(Ω × ℝ)^M` under product measures, with `E Z^p = zMom Ms ℓ p = rRec Ms ℓ p`. No hypothesis of
  `cascade_level_step` is left open.

Not imported by the library root, so `lake build` does not check it; check it with
`lake env lean CertTowers/GaussMoments.lean` (seven public theorems, standard axioms only).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped Nat NNReal ENNReal

namespace CertTowers.GaussMoments

theorem odf_eq_doubleFactorial (k : ℕ) : odf k = (2 * k - 1)‼ := by
  induction k with
  | zero => simp [odf]
  | succ k ih =>
    rw [odf, ih]
    rcases k with _ | k
    · simp
    · have h : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
      have h' : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h, Nat.doubleFactorial_add_two, h']
      ring

/-- The integrand on `(0, ∞)`, as a function of `|x|`. -/
private theorem even_integrand (k : ℕ) (x : ℝ) :
    x ^ (2 * k) * rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) =
      |x| ^ ((2 * k : ℕ) : ℝ) * rexp (-(1 / 2) * |x| ^ (2 : ℝ)) := by
  have h1 : x ^ (2 * k) = |x| ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have h2 : (x - 0) ^ 2 = |x| ^ (2 : ℝ) := by
    rw [sub_zero, rpow_two, sq_abs]
  rw [h1, h2, rpow_natCast]
  congr 2
  push_cast
  ring

theorem gaussian_even_moment (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂(gaussianReal 0 1) = odf k := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, smul_eq_mul]
  have hrw : (fun x : ℝ => (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      * x ^ (2 * k)) = fun x => (√(2 * π))⁻¹ *
        (fun y : ℝ => y ^ ((2 * k : ℕ) : ℝ) * rexp (-(1 / 2) * y ^ (2 : ℝ))) |x| := by
    funext x
    rw [mul_comm _ (x ^ (2 * k)), ← mul_assoc, mul_comm (x ^ (2 * k)), mul_assoc, even_integrand]
    simp
  rw [hrw, integral_const_mul,
    integral_comp_abs (f := fun y : ℝ => y ^ ((2 * k : ℕ) : ℝ) * rexp (-(1 / 2) * y ^ (2 : ℝ)))]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by positivity
        linarith) (by norm_num)]
  have hg : ((((2 * k : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 / 2 := by push_cast; ring
  rw [hg, Gamma_nat_add_half, odf_eq_doubleFactorial]
  have hpow : (1 / 2 : ℝ) ^ (-(((2 * k : ℕ) : ℝ) + 1) / 2) = 2 ^ (k : ℝ) * √2 := by
    rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num)]
    have : -(-(((2 * k : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 / 2 := by push_cast; ring
    rw [this, rpow_add (by norm_num), sqrt_eq_rpow]
  rw [hpow, rpow_natCast]
  have hs : √(2 * π) = √2 * √π := sqrt_mul (by norm_num) π
  rw [hs]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hpi : (0 : ℝ) < √π := sqrt_pos.mpr pi_pos
  field_simp

theorem gaussian_moment_integrable (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h : MemLp id (k : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)
  refine (h.integrable_norm_pow hk.ne').mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

/-- `cascade_level_step` with each `g_c` standard Gaussian: its moment hypotheses are discharged. -/
theorem cascade_level_step_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Ms : ℕ → ℕ) (ℓ : ℕ) (Z G : Fin (Ms ℓ) → Ω → ℝ)
    (hpair : iIndepFun (fun c ω => (Z c ω, G c ω)) μ) (hZG : ∀ c, IndepFun (Z c) (G c) μ)
    (hZm : ∀ c, Measurable (Z c)) (hGm : ∀ c, Measurable (G c))
    (hZi : ∀ c (k : ℕ), Integrable (fun ω => Z c ω ^ k) μ)
    (hZmom : ∀ c (k : ℕ), ∫ ω, Z c ω ^ k ∂μ = zMom Ms ℓ k)
    (hGlaw : ∀ c, μ.map (G c) = gaussianReal 0 1) (p : ℕ) :
    ∫ ω, ((Ms ℓ : ℝ)⁻¹ * ∑ c, Z c ω * G c ω ^ 2) ^ p ∂μ = zMom Ms (ℓ + 1) p := by
  refine AlgCascade.cascade_level_step Ms ℓ Z G hpair hZG hZm hGm hZi (fun c k => ?_) hZmom
    (fun c k => ?_) p
  · have h := gaussian_moment_integrable k
    rw [← hGlaw c] at h
    exact (integrable_map_measure ((measurable_id.pow_const k).aestronglyMeasurable)
      (hGm c).aemeasurable).mp h
  · calc ∫ ω, G c ω ^ (2 * k) ∂μ = ∫ x, x ^ (2 * k) ∂(μ.map (G c)) :=
          (integral_map (hGm c).aemeasurable
            ((measurable_id.pow_const (2 * k)).aestronglyMeasurable)).symm
      _ = odf k := by rw [hGlaw c]; exact gaussian_even_moment k

/-- The next level's moments are finite: the integrability hypothesis `hZi` of the level above
follows from this level's, so it need only be assumed at height 1 (`Z_1 = 1`). -/
theorem cascade_level_integrable_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Ms : ℕ → ℕ) (ℓ : ℕ) (Z G : Fin (Ms ℓ) → Ω → ℝ)
    (hpair : iIndepFun (fun c ω => (Z c ω, G c ω)) μ) (hZG : ∀ c, IndepFun (Z c) (G c) μ)
    (hZm : ∀ c, Measurable (Z c)) (hGm : ∀ c, Measurable (G c))
    (hZi : ∀ c (k : ℕ), Integrable (fun ω => Z c ω ^ k) μ)
    (hZmom : ∀ c (k : ℕ), ∫ ω, Z c ω ^ k ∂μ = zMom Ms ℓ k)
    (hGlaw : ∀ c, μ.map (G c) = gaussianReal 0 1) (p : ℕ) :
    Integrable (fun ω => ((Ms ℓ : ℝ)⁻¹ * ∑ c, Z c ω * G c ω ^ 2) ^ p) μ := by
  set X : Fin (Ms ℓ) → Ω → ℝ := fun c ω => Z c ω * G c ω ^ 2
  have hGi : ∀ c (k : ℕ), Integrable (fun ω => G c ω ^ k) μ := fun c k => by
    have h := gaussian_moment_integrable k
    rw [← hGlaw c] at h
    exact (integrable_map_measure ((measurable_id.pow_const k).aestronglyMeasurable)
      (hGm c).aemeasurable).mp h
  have hGmom : ∀ c (k : ℕ), ∫ ω, G c ω ^ (2 * k) ∂μ = odf k := fun c k =>
    calc ∫ ω, G c ω ^ (2 * k) ∂μ = ∫ x, x ^ (2 * k) ∂(μ.map (G c)) :=
          (integral_map (hGm c).aemeasurable
            ((measurable_id.pow_const (2 * k)).aestronglyMeasurable)).symm
      _ = odf k := by rw [hGlaw c]; exact gaussian_even_moment k
  have hXind : iIndepFun X μ :=
    hpair.comp (fun _ (zg : ℝ × ℝ) => zg.1 * zg.2 ^ 2) (fun _ => by fun_prop)
  have hXm : ∀ c, Measurable (X c) := fun c => (hZm c).mul ((hGm c).pow_const 2)
  have hG2 : ∀ c (k : ℕ), Integrable (fun ω => (G c ω ^ 2) ^ k) μ := fun c k => by
    simpa [← pow_mul] using hGi c (2 * k)
  have hZG2 : ∀ c, IndepFun (Z c) (fun ω => G c ω ^ 2) μ := fun c =>
    (hZG c).comp measurable_id (measurable_id.pow_const 2)
  have hXi : ∀ c (k : ℕ), Integrable (fun ω => X c ω ^ k) μ := fun c k =>
    (AlgCascade.indep_mul_moment (hZG2 c) (hZi c) (hG2 c) k).1
  have hXmom : ∀ c (k : ℕ), ∫ ω, X c ω ^ k ∂μ = (odf k : ℝ) * zMom Ms ℓ k := fun c k => by
    rw [(AlgCascade.indep_mul_moment (hZG2 c) (hZi c) (hG2 c) k).2, hZmom]
    have : ∫ ω, (G c ω ^ 2) ^ k ∂μ = odf k := by simpa [← pow_mul] using hGmom c k
    rw [this, mul_comm]
  have hS := (AlgCascade.indep_sum_moment X hXind hXm _ hXi hXmom Finset.univ p).1
  simpa [mul_pow] using hS.const_mul (((Ms ℓ : ℝ)⁻¹) ^ p)

/-- **`def:cascade`, constructed.** For every fan-in sequence `Ms` and level `ℓ` there is a
probability space and a random variable `Z` (the cascade of height `ℓ+1`) with all moments finite
and `E Z^p = zMom Ms ℓ p`. Level `ℓ+1` lives on `(Ω × ℝ)^{M}` with `M = Ms ℓ`, under the product of
`M` copies of (level-`ℓ` law) ⊗ `gaussianReal 0 1`, and is `M⁻¹ Σ_c Z(ω_c.1) (ω_c.2)²`; the
independence hypotheses of `cascade_level_step` are discharged by `iIndepFun_pi` and
`indepFun_prod`. -/
theorem cascade_exists (Ms : ℕ → ℕ) : ∀ ℓ : ℕ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ Z : Ω → ℝ, Measurable Z ∧
      (∀ k : ℕ, Integrable (fun ω => Z ω ^ k) μ) ∧ ∀ p : ℕ, ∫ ω, Z ω ^ p ∂μ = zMom Ms ℓ p
  | 0 => ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => 1, measurable_const,
      fun _ => by simp, fun p => by simp [zMom]⟩
  | ℓ + 1 => by
    obtain ⟨Ω, mΩ, μ, hμ, Z, hZm, hZi, hZmom⟩ := cascade_exists Ms ℓ
    have hev : ∀ c : Fin (Ms ℓ), MeasurePreserving (fun ω : Fin (Ms ℓ) → Ω × ℝ => ω c)
        (Measure.pi fun _ => μ.prod (gaussianReal 0 1)) (μ.prod (gaussianReal 0 1)) :=
      fun c => measurePreserving_eval (fun _ => μ.prod (gaussianReal 0 1)) c
    have hfst : ∀ c : Fin (Ms ℓ), MeasurePreserving (fun ω : Fin (Ms ℓ) → Ω × ℝ => (ω c).1)
        (Measure.pi fun _ => μ.prod (gaussianReal 0 1)) μ :=
      fun c => measurePreserving_fst.comp (hev c)
    have hsnd : ∀ c : Fin (Ms ℓ), MeasurePreserving (fun ω : Fin (Ms ℓ) → Ω × ℝ => (ω c).2)
        (Measure.pi fun _ => μ.prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
      fun c => measurePreserving_snd.comp (hev c)
    have hZcm : ∀ c : Fin (Ms ℓ), Measurable (fun ω : Fin (Ms ℓ) → Ω × ℝ => Z (ω c).1) :=
      fun c => hZm.comp (hfst c).measurable
    have hGcm : ∀ c : Fin (Ms ℓ), Measurable (fun ω : Fin (Ms ℓ) → Ω × ℝ => (ω c).2) :=
      fun c => (hsnd c).measurable
    have hpair : iIndepFun (fun c (ω : Fin (Ms ℓ) → Ω × ℝ) => (Z (ω c).1, (ω c).2))
        (Measure.pi fun _ => μ.prod (gaussianReal 0 1)) :=
      iIndepFun_pi (X := fun _ (x : Ω × ℝ) => (Z x.1, x.2))
        (fun _ => ((hZm.comp measurable_fst).prodMk measurable_snd).aemeasurable)
    have hZG : ∀ c : Fin (Ms ℓ), IndepFun (fun ω : Fin (Ms ℓ) → Ω × ℝ => Z (ω c).1)
        (fun ω => (ω c).2) (Measure.pi fun _ => μ.prod (gaussianReal 0 1)) := by
      intro c
      have h0 : IndepFun (fun x : Ω × ℝ => Z x.1) (fun x : Ω × ℝ => x.2) (μ.prod (gaussianReal 0 1)) :=
        indepFun_prod (Y := id) hZm measurable_id
      have mp : Measurable fun x : Ω × ℝ => (Z x.1, x.2) := (hZm.comp measurable_fst).prodMk measurable_snd
      have k1 : (Measure.pi fun _ => μ.prod (gaussianReal 0 1)).map
          (fun ω : Fin (Ms ℓ) → Ω × ℝ => (Z (ω c).1, (ω c).2)) =
            (μ.prod (gaussianReal 0 1)).map (fun x : Ω × ℝ => (Z x.1, x.2)) := by
        have h := Measure.map_map mp (hev c).measurable
          (μ := Measure.pi fun _ => μ.prod (gaussianReal 0 1))
        rw [(hev c).map_eq] at h
        exact h.symm
      have k2 : (Measure.pi fun _ => μ.prod (gaussianReal 0 1)).map
          (fun ω : Fin (Ms ℓ) → Ω × ℝ => Z (ω c).1) = (μ.prod (gaussianReal 0 1)).map (fun x => Z x.1) := by
        have h := Measure.map_map (hZm.comp measurable_fst) (hev c).measurable
          (μ := Measure.pi fun _ => μ.prod (gaussianReal 0 1))
        rw [(hev c).map_eq] at h
        exact h.symm
      have k3 : (Measure.pi fun _ => μ.prod (gaussianReal 0 1)).map
          (fun ω : Fin (Ms ℓ) → Ω × ℝ => (ω c).2) = (μ.prod (gaussianReal 0 1)).map (fun x => x.2) := by
        have h := Measure.map_map measurable_snd (hev c).measurable
          (μ := Measure.pi fun _ => μ.prod (gaussianReal 0 1))
        rw [(hev c).map_eq] at h
        exact h.symm
      refine (indepFun_iff_map_prod_eq_prod_map_map (hZcm c).aemeasurable (hGcm c).aemeasurable).2 ?_
      rw [k1, k2, k3]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hZm.comp measurable_fst).aemeasurable
        measurable_snd.aemeasurable).1 h0
    have hZci : ∀ (c : Fin (Ms ℓ)) (k : ℕ), Integrable (fun ω : Fin (Ms ℓ) → Ω × ℝ => Z (ω c).1 ^ k)
        (Measure.pi fun _ => μ.prod (gaussianReal 0 1)) := fun c k =>
      ((hfst c).integrable_comp (hZi k).aestronglyMeasurable).2 (hZi k)
    have hZcmom : ∀ (c : Fin (Ms ℓ)) (k : ℕ), ∫ ω, Z ((ω : Fin (Ms ℓ) → Ω × ℝ) c).1 ^ k
        ∂(Measure.pi fun _ => μ.prod (gaussianReal 0 1)) = zMom Ms ℓ k := fun c k => by
      have h := integral_map (μ := Measure.pi fun _ => μ.prod (gaussianReal 0 1))
        (hfst c).measurable.aemeasurable (f := fun x => Z x ^ k)
        (by rw [(hfst c).map_eq]; exact (hZi k).aestronglyMeasurable)
      rw [(hfst c).map_eq] at h
      rw [← hZmom k]; exact h.symm
    refine ⟨Fin (Ms ℓ) → Ω × ℝ, inferInstance, Measure.pi fun _ => μ.prod (gaussianReal 0 1),
      inferInstance, fun ω => (Ms ℓ : ℝ)⁻¹ * ∑ c, Z (ω c).1 * (ω c).2 ^ 2, ?_,
      fun k => cascade_level_integrable_gaussian Ms ℓ _ _ hpair hZG hZcm hGcm hZci hZcmom
        (fun c => (hsnd c).map_eq) k,
      fun p => cascade_level_step_gaussian Ms ℓ _ _ hpair hZG hZcm hGcm hZci hZcmom
        (fun c => (hsnd c).map_eq) p⟩
    exact measurable_const.mul (Finset.measurable_sum _ fun c _ => (hZcm c).mul ((hGcm c).pow_const 2))

/-- With positive fan-ins, the constructed cascade has the paper's recursion `rRec` as moments. -/
theorem cascade_exists_rRec (Ms : ℕ → ℕ) (hMs : ∀ ℓ, 0 < Ms ℓ) (ℓ : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ k : ℕ, Integrable (fun ω => Z ω ^ k) μ) ∧
        ∀ p : ℕ, ∫ ω, Z ω ^ p ∂μ = rRec Ms ℓ p := by
  obtain ⟨Ω, mΩ, μ, hμ, Z, hZm, hZi, hZmom⟩ := cascade_exists Ms ℓ
  exact ⟨Ω, mΩ, μ, hμ, Z, hZm, hZi, fun p => by rw [rRec_eq_zMom Ms hMs]; exact hZmom p⟩

end CertTowers.GaussMoments
