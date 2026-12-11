import LeanGames.QModel

/-!
# Hybrid lemma and one-way-to-hiding, abstract form

For an algorithm `A : QAlg E` run against two oracle sequences `O`, `O'` that agree on the range
of `1 - Pᵢ` at query `i` (`Pᵢ` the projector onto the queries where they may differ):

* `QAlg.hybrid`: `‖ψ_q - ψ'_q‖ ≤ 2 ∑_{i<q} ‖Pᵢ ψ_i‖` (Bennett–Bernstein–Brassard–Vazirani
  style), with `ψ_i` the states of the run against `O`.
* `abs_acceptProb_sub_le`: a projective measurement's acceptance probability is
  1-Lipschitz in the state on the unit sphere (via the reflection `2K - 1`).
* `QAlg.o2h`: `|P_O - P_{O'}| ≤ 2q √P_guess`, with `P_guess` the probability that, for a uniform
  `i < q`, measuring `{Pᵢ, 1 - Pᵢ}` on the `i`-th query state of the `O`-run gives `Pᵢ`.
  This is the O2H theorem of Ambainis, Hamburg and Unruh (CRYPTO 2019, Thm. 3) in the form of
  Jaeger, Song and Tessaro (TCC 2021, arXiv version, Thm. 1), for a fixed (deterministic)
  instance; `QAlg.o2h_symm` measures in the `O'`-run instead.
* `QAlg.o2h_avg`: the same bound for a finite distribution over instances (the distribution `D`
  of JST21 Thm. 1, auxiliary input `z` absorbed into the per-instance algorithm), via Jensen.

Model differences: see `LeanGames.QModel` (finite dimension, pure states, exactly `q` queries,
unitaries only). The final measurement is a binary projective measurement `{K, Kᗮ}`.
-/

namespace QROM

open scoped InnerProductSpace
open RCLike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One query step: if `O` and `O'` agree on the range of `1 - P`, they differ on `v` by at most
`2 ‖P v‖`. -/
theorem norm_oracle_sub_le (O O' : E ≃ₗᵢ[ℂ] E) (P : E →ₗ[ℂ] E)
    (h : ∀ v, O (v - P v) = O' (v - P v)) (v : E) :
    ‖O v - O' v‖ ≤ 2 * ‖P v‖ := by
  have hv : O v - O' v = O (P v) - O' (P v) := by
    have := h v
    rw [map_sub, map_sub] at this
    exact (sub_eq_sub_iff_sub_eq_sub).1 this
  rw [hv]
  calc ‖O (P v) - O' (P v)‖ ≤ ‖O (P v)‖ + ‖O' (P v)‖ := norm_sub_le _ _
    _ = 2 * ‖P v‖ := by simp only [LinearIsometryEquiv.norm_map]; ring

/-- **Hybrid lemma** (BBBV style). If at every query `i` the oracles `O i` and `O' i` agree on
the range of `1 - P i`, then after `q` queries the final states are within
`2 ∑_{i<q} ‖P i ψ_i‖`, where `ψ_i` is the state at query `i` of the run against `O`. -/
theorem QAlg.hybrid (A : QAlg E) (O O' : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →ₗ[ℂ] E)
    (h : ∀ i v, O i (v - P i v) = O' i (v - P i v)) (q : ℕ) :
    ‖A.state O q - A.state O' q‖ ≤ 2 * ∑ i ∈ Finset.range q, ‖P i (A.state O i)‖ := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [QAlg.state_succ, QAlg.state_succ, ← map_sub, LinearIsometryEquiv.norm_map,
      Finset.sum_range_succ, mul_add]
    set a := A.state O n
    set b := A.state O' n
    calc ‖O n a - O' n b‖ ≤ ‖O n a - O' n a‖ + ‖O' n a - O' n b‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖O n a - O' n a‖ + ‖a - b‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ 2 * ‖P n a‖ + 2 * ∑ i ∈ Finset.range n, ‖P i (A.state O i)‖ :=
          add_le_add (norm_oracle_sub_le _ _ _ (h n) a) ih
      _ = _ := by ring

/-- The probability that the projective measurement `{K, Kᗮ}` accepts `v`. -/
noncomputable def acceptProb (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) : ℝ :=
  ‖K.starProjection v‖ ^ 2

theorem re_inner_reflection (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    re ⟪v, K.reflection v⟫_ℂ = 2 * acceptProb K v - ‖v‖ ^ 2 := by
  have hP : ⟪v, K.starProjection v⟫_ℂ = ⟪K.starProjection v, K.starProjection v⟫_ℂ := by
    have h0 := K.starProjection_inner_eq_zero v (K.starProjection v)
      (K.starProjection_apply_mem v)
    rw [inner_sub_left] at h0
    exact sub_eq_zero.1 h0
  rw [Submodule.reflection_apply, inner_sub_right, inner_smul_right_eq_smul, hP, map_sub,
    acceptProb, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  norm_cast
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- The acceptance probability of a projective measurement is 1-Lipschitz on unit vectors:
`|‖K a‖² - ‖K b‖²| ≤ ‖a - b‖`. -/
theorem abs_acceptProb_sub_le (K : Submodule ℂ E) [K.HasOrthogonalProjection] (a b : E)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |acceptProb K a - acceptProb K b| ≤ ‖a - b‖ := by
  set R := K.reflection
  have hid : 2 * (acceptProb K a - acceptProb K b) =
      re ⟪a - b, R a⟫_ℂ + re ⟪b, R (a - b)⟫_ℂ := by
    have h1 := re_inner_reflection K a
    have h2 := re_inner_reflection K b
    rw [map_sub, inner_sub_left, inner_sub_right, map_sub, map_sub]
    rw [ha] at h1; rw [hb] at h2
    linarith
  have e1 : |re ⟪a - b, R a⟫_ℂ| ≤ ‖a - b‖ := by
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simp [R, ha]
  have e2 : |re ⟪b, R (a - b)⟫_ℂ| ≤ ‖a - b‖ := by
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simp only [LinearIsometryEquiv.norm_map, hb, one_mul, le_refl]
  have : |2 * (acceptProb K a - acceptProb K b)| ≤ 2 * ‖a - b‖ := by
    rw [hid]; exact (abs_add_le _ _).trans (by linarith)
  rw [abs_mul, abs_two] at this
  linarith

/-- The guessing probability of JST21 Fig. 2 / AHU19: pick `i < q` uniformly, run `A` against
`O` up to query `i`, and measure `{P i, 1 - P i}` on the query state. -/
noncomputable def QAlg.guessProb (A : QAlg E) (O : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →ₗ[ℂ] E)
    (q : ℕ) : ℝ :=
  (1 / q) * ∑ i ∈ Finset.range q, ‖P i (A.state O i)‖ ^ 2

theorem QAlg.guessProb_nonneg (A : QAlg E) (O : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →ₗ[ℂ] E)
    (q : ℕ) : 0 ≤ A.guessProb O P q := by
  unfold QAlg.guessProb; positivity

/-- Cauchy–Schwarz step: `∑_{i<q} f i ≤ q √((1/q) ∑ f i²)` for `f ≥ 0`. -/
theorem sum_le_mul_sqrt_mean_sq (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (q : ℕ) :
    ∑ i ∈ Finset.range q, f i ≤ q * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q, f i ^ 2) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hS : 0 ≤ ∑ i ∈ Finset.range q, f i := Finset.sum_nonneg fun i _ => hf i
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range q) (f := f)
  rw [Finset.card_range] at hcs
  have hrhs : (q : ℝ) * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q, f i ^ 2) =
      Real.sqrt (q * ∑ i ∈ Finset.range q, f i ^ 2) := by
    rw [← Real.sqrt_sq hqR.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqR.le]
    congr 1
    field_simp
  rw [hrhs, ← Real.sqrt_sq hS]
  exact Real.sqrt_le_sqrt hcs

/-- **One-way to hiding** (AHU19 Thm. 3 as stated in JST21 Thm. 1, fixed instance). If at every
query `i` the oracles `O i` and `O' i` agree on the range of `1 - P i`, and `A` starts from a unit
state, then for every projective measurement `K`,
`|Pr[A^O accepts] - Pr[A^{O'} accepts]| ≤ 2 q √(guessProb)`. -/
theorem QAlg.o2h (A : QAlg E) (hA : ‖A.init‖ = 1) (O O' : ℕ → E ≃ₗᵢ[ℂ] E)
    (P : ℕ → E →ₗ[ℂ] E) (h : ∀ i v, O i (v - P i v) = O' i (v - P i v))
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (q : ℕ) :
    |acceptProb K (A.state O q) - acceptProb K (A.state O' q)| ≤
      2 * q * Real.sqrt (A.guessProb O P q) := by
  calc |acceptProb K (A.state O q) - acceptProb K (A.state O' q)|
      ≤ ‖A.state O q - A.state O' q‖ :=
        abs_acceptProb_sub_le K _ _ (by rw [A.norm_state, hA]) (by rw [A.norm_state, hA])
    _ ≤ 2 * ∑ i ∈ Finset.range q, ‖P i (A.state O i)‖ := A.hybrid O O' P h q
    _ ≤ 2 * (q * Real.sqrt (A.guessProb O P q)) := by
        gcongr
        exact sum_le_mul_sqrt_mean_sq (fun i => ‖P i (A.state O i)‖) (fun _ => norm_nonneg _) q
    _ = 2 * q * Real.sqrt (A.guessProb O P q) := by ring

/-- O2H with the guessing game run against `O'` instead of `O` (the symmetric statement). -/
theorem QAlg.o2h_symm (A : QAlg E) (hA : ‖A.init‖ = 1) (O O' : ℕ → E ≃ₗᵢ[ℂ] E)
    (P : ℕ → E →ₗ[ℂ] E) (h : ∀ i v, O i (v - P i v) = O' i (v - P i v))
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (q : ℕ) :
    |acceptProb K (A.state O q) - acceptProb K (A.state O' q)| ≤
      2 * q * Real.sqrt (A.guessProb O' P q) := by
  rw [abs_sub_comm]
  exact A.o2h hA O' O P (fun i v => (h i v).symm) K q

/-- Jensen for the square root: `∑ w_j √g_j ≤ √(∑ w_j g_j)` for probability weights `w`. -/
theorem sum_mul_sqrt_le_sqrt_sum {J : Type*} (t : Finset J) (w g : J → ℝ)
    (hw : ∀ j ∈ t, 0 ≤ w j) (hw1 : ∑ j ∈ t, w j = 1) (hg : ∀ j ∈ t, 0 ≤ g j) :
    ∑ j ∈ t, w j * Real.sqrt (g j) ≤ Real.sqrt (∑ j ∈ t, w j * g j) := by
  have := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum hw hw1 (p := g)
    (fun j hj => Set.mem_Ici.2 (hg j hj))
  simpa only [smul_eq_mul] using this

/-- **One-way to hiding over a finite distribution** (JST21 Thm. 1 with a finite distribution
`D`). Instances `j ∈ t` carry weights `w j` summing to one; each instance has its own algorithm
(which absorbs the auxiliary input `z`), oracle sequences, projectors and final measurement.
Then `|E_j[Pr[A_j^{O_j}] - Pr[A_j^{O'_j}]]| ≤ 2 q √(E_j[guessProb_j])`. -/
theorem o2h_avg {J : Type*} (t : Finset J) (w : J → ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (hw1 : ∑ j ∈ t, w j = 1) (A : J → QAlg E) (hA : ∀ j, ‖(A j).init‖ = 1)
    (O O' : J → ℕ → E ≃ₗᵢ[ℂ] E) (P : J → ℕ → E →ₗ[ℂ] E)
    (h : ∀ j i v, O j i (v - P j i v) = O' j i (v - P j i v))
    (K : J → Submodule ℂ E) [∀ j, (K j).HasOrthogonalProjection] (q : ℕ) :
    |∑ j ∈ t, w j * (acceptProb (K j) ((A j).state (O j) q) -
        acceptProb (K j) ((A j).state (O' j) q))| ≤
      2 * q * Real.sqrt (∑ j ∈ t, w j * (A j).guessProb (O j) (P j) q) := by
  calc _ ≤ ∑ j ∈ t, |w j * (acceptProb (K j) ((A j).state (O j) q) -
          acceptProb (K j) ((A j).state (O' j) q))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ t, w j * (2 * q * Real.sqrt ((A j).guessProb (O j) (P j) q)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_of_nonneg (hw j hj)]
        exact mul_le_mul_of_nonneg_left ((A j).o2h (hA j) _ _ _ (h j) (K j) q) (hw j hj)
    _ = 2 * q * ∑ j ∈ t, w j * Real.sqrt ((A j).guessProb (O j) (P j) q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ ≤ 2 * q * Real.sqrt (∑ j ∈ t, w j * (A j).guessProb (O j) (P j) q) := by
        gcongr
        exact sum_mul_sqrt_le_sqrt_sum t w _ hw hw1 fun j _ => (A j).guessProb_nonneg _ _ _

end QROM
