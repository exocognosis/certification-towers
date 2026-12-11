import LeanGames.QRepro

/-!
# Purification equivalence for the superposition oracle

The uniform-superposition initial state `initState ψ = |ψ⟩ ⊗ |default, …⟩ ⊗ ∑_G |G⟩/√|Orc|`
is the purification of a uniformly random table `G : X ⊕ Fin T → Y` (the random oracle
`O = G ∘ inl` and the fresh values `y_n = G (inr n)`).

* `ReproAlg.tau`: the table after `n` steps, starting from table `G`, when the samples are `s`:
  each reprogramming at step `n` (flag set) applies the swap `O(pt (s n)) ↔ y_n`, i.e.
  `O := O[pt (s n) ↦ y_n]`.
* `ReproAlg.supp_evolve`: started from the basis table `|G⟩` (`initG ψ G`), every branch of the
  run carries the classical table `tau … G`; queries in that branch are answered by the
  classical oracle `|x, y⟩ ↦ |x, y + O(x)⟩` for the current table (`qry_apply`).
* `ReproAlg.accProb_purify`: for any reprogramming flags,
  `Pr[accept] = E_{G uniform} Pr[accept | run started from the classical table G]`.
  With all flags off this is the random-oracle game `Repro₀`; with all flags on it is `Repro₁`
  (each instruction overwrites `O(x)` with a fresh uniform `y_n`).
* `initState_unif`, `initState_fresh`, `norm_initState`: `initState ψ` satisfies the
  hypotheses of `ghhm_adaptive`; `ReproAlg.ghhm_uniform_init` restates the paper's corollary for
  this initial state.
-/

set_option linter.unusedSectionVars false

namespace QROM

open scoped InnerProductSpace

theorem euclid_sum_apply {M : Type*} [Fintype M] {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℂ M) (m : M) : (∑ i ∈ s, v i) m = ∑ i ∈ s, v i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

section Purify

variable {X Y Z S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Inhabited S]
  {T : ℕ}

variable (X Y T) in
/-- The uniform amplitude `1/√|Orc|`. -/
noncomputable def uamp : ℂ := ((Real.sqrt (Fintype.card (Orc X Y T)))⁻¹ : ℝ)

theorem norm_uamp_sq : ‖uamp X Y T‖ ^ 2 = (Fintype.card (Orc X Y T) : ℝ)⁻¹ := by
  rw [uamp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

variable (X Y Z S T) in
/-- The initial state with a classical table `G`: `|ψ⟩ ⊗ |default, …⟩ ⊗ |G⟩`. -/
noncomputable def initG (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T) : St X Y Z S T :=
  WithLp.toLp 2 (fun m => if m.1.2 = (fun _ => default) ∧ m.2 = G then ψ m.1.1 else 0)

variable (X Y Z S T) in
/-- The purified initial state `|ψ⟩ ⊗ |default, …⟩ ⊗ ∑_G |G⟩/√|Orc|`. -/
noncomputable def initState (ψ : EuclideanSpace ℂ (X × Y × Z)) : St X Y Z S T :=
  WithLp.toLp 2 (fun m => if m.1.2 = (fun _ => default) then uamp X Y T * ψ m.1.1 else 0)

theorem initState_eq_sum (ψ : EuclideanSpace ℂ (X × Y × Z)) :
    initState X Y Z S T ψ = ∑ G, uamp X Y T • initG X Y Z S T ψ G := by
  ext m
  rw [euclid_sum_apply]
  simp only [initState, initG, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : m.1.2 = (fun _ => default)
  · simp [h]
  · simp [h]

theorem initState_unif (ψ : EuclideanSpace ℂ (X × Y × Z)) (i : X ⊕ Fin T) :
    avg (fun _ : Cl X Y Z S T => i) (initState X Y Z S T ψ) = initState X Y Z S T ψ := by
  ext ⟨c, f⟩
  rw [avg_apply]
  simp only [initState, PiLp.toLp_apply]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [card_ne_zero' (Y := Y)]

theorem initState_fresh (ψ : EuclideanSpace ℂ (X × Y × Z)) :
    Fresh X Y Z S T 0 (initState X Y Z S T ψ) := fun c f ⟨k, _, hk⟩ => by
  simp only [initState, PiLp.toLp_apply]
  rw [if_neg]
  intro h
  exact hk (by rw [h])

theorem norm_initState (ψ : EuclideanSpace ℂ (X × Y × Z)) :
    ‖initState X Y Z S T ψ‖ = ‖ψ‖ := by
  have hc : (Fintype.card (Orc X Y T) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hf : ∀ f : Orc X Y T, ∑ c : Cl X Y Z S T, ‖initState X Y Z S T ψ (c, f)‖ ^ 2 =
      ‖uamp X Y T‖ ^ 2 * ‖ψ‖ ^ 2 := by
    intro f
    rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (fun _ => default)]
    · simp [initState, norm_mul, mul_pow]
    · intro s _ hs; simp [initState, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ‖initState X Y Z S T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    simp_rw [hf]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_uamp_sq]
    field_simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

namespace ReproAlg

variable (D : ReproAlg X Y Z S T) (pt : S → X)

/-- One step of the classical table: reprogramming at step `n` (flag set) swaps the table entry
`pt (s n)` with the fresh value `n`. -/
def tstep (b : ℕ → Bool) (n : ℕ) (s : Fin T → S) (g : Orc X Y T) : Orc X Y T :=
  if h : n < T then
    (if ((D.step n).isRepro && b n) = true then
      g ∘ Equiv.swap (Sum.inl (pt (s ⟨n, h⟩))) (Sum.inr ⟨n, h⟩)
    else g)
  else g

/-- The classical table after `n` steps of the run started from table `G`, in the branch with
samples `s`. -/
def tau (b : ℕ → Bool) : ℕ → (Fin T → S) → Orc X Y T → Orc X Y T
  | 0, _, g => g
  | n + 1, s, g => D.tstep pt b n s (tau b n s g)

theorem tau_succ (b : ℕ → Bool) (n : ℕ) (s : Fin T → S) (g : Orc X Y T) :
    D.tau pt b (n + 1) s g = D.tstep pt b n s (D.tau pt b n s g) := rfl

theorem tstep_injective (b : ℕ → Bool) (n : ℕ) (s : Fin T → S) :
    Function.Injective (D.tstep pt b n s) := by
  intro g g' h
  unfold tstep at h
  split_ifs at h with h1 h2
  · funext i
    have := congrFun h (Equiv.swap (Sum.inl (pt (s ⟨n, h1⟩))) (Sum.inr ⟨n, h1⟩) i)
    simpa using this
  · exact h
  · exact h

theorem tau_injective (b : ℕ → Bool) (n : ℕ) (s : Fin T → S) :
    Function.Injective (D.tau pt b n s) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (D.tstep_injective pt b n s).comp ih

theorem tau_update (b : ℕ → Bool) (n : ℕ) (s : Fin T → S) (m : Fin T) (hm : n ≤ m.val)
    (t : S) : D.tau pt b n (Function.update s m t) = D.tau pt b n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext g
    rw [tau_succ, tau_succ, ih (by omega)]
    unfold tstep
    split_ifs with h1
    · have hne : (⟨n, h1⟩ : Fin T) ≠ m := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      rw [Function.update_of_ne hne]
    · rfl
    · rfl

/-- `SuppT b n G v`: every branch of `v` carries the table `tau b n s G`. -/
def SuppT (b : ℕ → Bool) (n : ℕ) (G : Orc X Y T) (v : St X Y Z S T) : Prop :=
  ∀ c f, v (c, f) ≠ 0 → f = D.tau pt b n c.2 G

theorem prep_eq_zero (n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (v : St X Y Z S T)
    (c : Cl X Y Z S T) (f : Orc X Y T)
    (h : ∀ t, v ((c.1, Function.update c.2 n t), f) = 0) : prep n V v (c, f) = 0 := by
  have h0 : (WithLp.toLp 2 (fun t => v ((c.1, Function.update c.2 n t), f)) :
      EuclideanSpace ℂ S) = 0 := by
    ext t; exact h t
  rw [prep_apply, h0, map_zero]; rfl

theorem advU_eq_zero (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (X × Y × Z)) (v : St X Y Z S T) (c : Cl X Y Z S T) (f : Orc X Y T)
    (h : ∀ w, v ((w, c.2), f) = 0) : advU U v (c, f) = 0 := by
  have h0 : sliceL c.2 (sliceL f v) = 0 := by
    ext w; exact h w
  show ctrlU U (sliceL f v) c = 0
  rw [ctrlU_apply, h0, map_zero]; rfl

theorem supp_prep (b : ℕ → Bool) (n : ℕ) (hn : n < T) (G : Orc X Y T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (v : St X Y Z S T)
    (hv : D.SuppT pt b n G v) : D.SuppT pt b n G (prep ⟨n, hn⟩ V v) := by
  intro c f hc
  by_contra hf
  apply hc
  refine prep_eq_zero _ V v c f fun t => ?_
  by_contra ht
  have := hv _ _ ht
  rw [tau_update D pt b n c.2 ⟨n, hn⟩ le_rfl] at this
  exact hf this

theorem supp_op (b : ℕ → Bool) (n : ℕ) (G : Orc X Y T) (v : St X Y Z S T)
    (hv : D.SuppT pt b n G v) : D.SuppT pt b (n + 1) G (D.op pt b n v) := by
  unfold op
  by_cases hT : n < T
  · rw [dif_pos hT]
    cases hs : D.step n with
    | unitary U =>
      intro c f hc
      have htau : D.tau pt b (n + 1) c.2 G = D.tau pt b n c.2 G := by
        rw [tau_succ]; unfold tstep; simp [hT, hs, Step.isRepro]
      rw [htau]
      by_contra hf
      exact hc (advU_eq_zero U v c f fun w => by
        by_contra hw; exact hf (hv (w, c.2) f hw))
    | query =>
      intro c f hc
      have htau : D.tau pt b (n + 1) c.2 G = D.tau pt b n c.2 G := by
        rw [tau_succ]; unfold tstep; simp [hT, hs, Step.isRepro]
      rw [htau]
      exact hv (((c.1.1, c.1.2.1 - f (Sum.inl c.1.1), c.1.2.2), c.2)) f hc
    | repro V =>
      simp only [stepOp]
      by_cases hb : b n = true
      · rw [if_pos hb]
        intro c f hc
        have htau : D.tau pt b (n + 1) c.2 G = D.tau pt b n c.2 G ∘
            Equiv.swap (Sum.inl (pt (c.2 ⟨n, hT⟩))) (Sum.inr ⟨n, hT⟩) := by
          rw [tau_succ]; unfold tstep; simp [hT, hs, Step.isRepro, hb]
        rw [htau]
        have h1 := D.supp_prep pt b n hT G V v hv c _ hc
        rw [← h1]
        funext i; simp
      · rw [if_neg hb]
        intro c f hc
        have htau : D.tau pt b (n + 1) c.2 G = D.tau pt b n c.2 G := by
          rw [tau_succ]; unfold tstep; simp [hT, hs, Step.isRepro, hb]
        rw [htau]
        exact D.supp_prep pt b n hT G V v hv c f hc
  · rw [dif_neg hT]
    intro c f hc
    have htau : D.tau pt b (n + 1) c.2 G = D.tau pt b n c.2 G := by
      rw [tau_succ]; unfold tstep; simp [hT]
    rw [htau]
    exact hv c f hc

theorem supp_evolve (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (n : ℕ) : D.SuppT pt b n G (D.evolve pt b 0 n (initG X Y Z S T ψ G)) := by
  induction n with
  | zero =>
    intro c f hc
    change initG X Y Z S T ψ G (c, f) ≠ 0 at hc
    simp only [initG, PiLp.toLp_apply] at hc
    split_ifs at hc with h
    · exact h.2
    · exact absurd rfl hc
  | succ n ih =>
    have := D.supp_op pt b n G _ ih
    rw [evolve_succ, zero_add]
    exact this

/-- **Purification equivalence.** For the purified initial state, the acceptance probability
(under any reprogramming flags) is the average over a uniformly random classical table `G`
(oracle `G ∘ inl`, fresh values `G ∘ inr`) of the acceptance probability of the run started
from `|G⟩`, in every branch of which the table is classical (`supp_evolve`). -/
theorem accProb_purify (ψ : EuclideanSpace ℂ (X × Y × Z))
    (hinit : D.init = initState X Y Z S T ψ) (acc : Cl X Y Z S T → (X → Y) → Bool)
    (b : ℕ → Bool) :
    D.accProb pt acc b = (Fintype.card (Orc X Y T) : ℝ)⁻¹ * ∑ G,
      basisProb (fun m : Lab X Y Z S T => acc m.1 (fun x => m.2 (Sum.inl x)) = true)
        (D.evolve pt b 0 T (initG X Y Z S T ψ G)) := by
  set φ : Orc X Y T → St X Y Z S T := fun G => D.evolve pt b 0 T (initG X Y Z S T ψ G)
    with hφ
  have hrun : D.run pt b T = ∑ G, uamp X Y T • φ G := by
    rw [run, hinit, initState_eq_sum, map_sum]
    simp only [map_smul, hφ]
  have huniq : ∀ m G G', φ G m ≠ 0 → φ G' m ≠ 0 → G = G' := by
    intro m G G' h h'
    have e1 := D.supp_evolve pt b ψ G T m.1 m.2 h
    have e2 := D.supp_evolve pt b ψ G' T m.1 m.2 h'
    exact D.tau_injective pt b T m.1.2 (e1.symm.trans e2)
  have hpt : ∀ m, ‖(∑ G, uamp X Y T • φ G) m‖ ^ 2 =
      (Fintype.card (Orc X Y T) : ℝ)⁻¹ * ∑ G, ‖φ G m‖ ^ 2 := by
    intro m
    rw [euclid_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    by_cases hex : ∃ G0, φ G0 m ≠ 0
    · obtain ⟨G0, hG0⟩ := hex
      have hz : ∀ G, G ≠ G0 → φ G m = 0 := fun G hG => by
        by_contra h; exact hG (huniq m G G0 h hG0)
      rw [Finset.sum_eq_single G0 (fun G _ hG => by rw [hz G hG, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single G0 (fun G _ hG => by rw [hz G hG, norm_zero]; ring)
          (fun h => absurd (Finset.mem_univ _) h),
        norm_mul, mul_pow, norm_uamp_sq]
    · push_neg at hex
      simp [hex]
  unfold accProb
  rw [hrun]
  unfold basisProb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  beta_reduce
  by_cases hm : acc m.1 (fun x => m.2 (Sum.inl x)) = true
  · rw [if_pos hm, hpt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [if_pos hm]
  · simp [hm]

end ReproAlg

/-- Every unit vector is the image of `|default⟩` under some unitary. -/
theorem exists_unitary_single (φ : EuclideanSpace ℂ S) (hφ : ‖φ‖ = 1) :
    ∃ V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
      V (EuclideanSpace.single default 1) = φ := by
  have hv : Orthonormal ℂ (({default} : Set S).domRestrict (fun _ : S => φ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j]
    simp [Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, hφ]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun S ℂ).equiv b (Equiv.refl S), ?_⟩
  rw [← EuclideanSpace.basisFun_apply, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,
    hb default (Set.mem_singleton _)]

/-- The amplitude vector `∑ₜ √(p t) |t⟩` of a distribution `p`. -/
noncomputable def sampleVec (p : S → ℝ) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 (fun t => ((Real.sqrt (p t) : ℝ) : ℂ))

theorem norm_sampleVec_apply_sq (p : S → ℝ) (hp : ∀ t, 0 ≤ p t) (t : S) :
    ‖sampleVec p t‖ ^ 2 = p t := by
  rw [sampleVec, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hp t)]

theorem norm_sampleVec (p : S → ℝ) (hp : ∀ t, 0 ≤ p t) (h1 : ∑ t, p t = 1) :
    ‖sampleVec p‖ = 1 := by
  have h : ‖sampleVec p‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [norm_sampleVec_apply_sq p hp]
    rw [h1, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h

/-- The sampling unitaries for a family of distributions `p w` on `S` (controlled by the
distinguisher register `w`): `sampler p w |default⟩ = ∑ₜ √(p w t) |t⟩`. -/
noncomputable def sampler (p : X × Y × Z → S → ℝ) (w : X × Y × Z) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S :=
  if h : (∀ t, 0 ≤ p w t) ∧ ∑ t, p w t = 1 then
    Classical.choose (exists_unitary_single (sampleVec (p w)) (norm_sampleVec _ h.1 h.2))
  else LinearIsometryEquiv.refl ℂ _

theorem sampler_single (p : X × Y × Z → S → ℝ) (w : X × Y × Z) (hp : ∀ t, 0 ≤ p w t)
    (h1 : ∑ t, p w t = 1) :
    sampler p w (EuclideanSpace.single default 1) = sampleVec (p w) := by
  rw [sampler, dif_pos ⟨hp, h1⟩]
  exact Classical.choose_spec (exists_unitary_single (sampleVec (p w)) (norm_sampleVec _ hp h1))

/-- For `sampler p`, the hypothesis `hV` of the reprogramming theorems is the statement that
each fibre `pt⁻¹ x` has probability at most `pmax` under `p w`. -/
theorem sampler_fibre (pt : S → X) (p : X × Y × Z → S → ℝ) (hp : ∀ w t, 0 ≤ p w t)
    (h1 : ∀ w, ∑ t, p w t = 1) (w : X × Y × Z) (x : X) :
    ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
        ‖sampler p w (EuclideanSpace.single default 1) t‖ ^ 2 =
      ∑ t ∈ Finset.univ.filter (fun t => pt t = x), p w t := by
  rw [sampler_single p w (hp w) (h1 w)]
  exact Finset.sum_congr rfl fun t _ => norm_sampleVec_apply_sq _ (hp w) t

namespace ReproAlg

variable (D : ReproAlg X Y Z S T) (pt : S → X)

/-- **The paper's corollary for the purified initial state** (`thm:qrej`, `G0 → G1`): with
`init = initState ψ`, `‖ψ‖ = 1`, at most `R` instructions each putting probability at most
`pmax` on every point, and at most `Q` queries before each instruction,
`|Pr[G0 ⇒ 1] - Pr[G1 ⇒ 1]| ≤ R (√(Q pmax) + Q pmax / 2)`. -/
theorem ghhm_uniform_init (acc : Cl X Y Z S T → (X → Y) → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z))
    (hψ : ‖ψ‖ = 1) (hinit : D.init = initState X Y Z S T ψ) (pmax Q : ℝ) (R : ℕ)
    (hpm : 0 ≤ pmax) (hQ0 : 0 ≤ Q)
    (hV : ∀ k V, k < T → D.step k = .repro V → ∀ w x,
      ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
        ‖V w (EuclideanSpace.single default 1) t‖ ^ 2 ≤ pmax)
    (hQ : ∀ k, k < T → (D.step k).isRepro → (D.qhat k : ℝ) ≤ Q)
    (hR : D.nRepro ≤ R) :
    |D.accProb pt acc (fun _ => false) - D.accProb pt acc (fun _ => true)| ≤
      R * (Real.sqrt (Q * pmax) + Q * pmax / 2) :=
  D.ghhm_uniform pt acc pmax Q R hpm hQ0 hV hQ hR (by rw [hinit, norm_initState, hψ])
    (fun i => by rw [hinit]; exact initState_unif ψ i) (by rw [hinit]; exact initState_fresh ψ)

/-- **`ghhm_uniform` stated on distributions.** Every instruction samples from
`sampler (p k)` for distributions `p k w` on `S` whose `X`-marginal (fibres of `pt`) has mass at
most `pmax` on every point. -/
theorem ghhm_uniform_dist (acc : Cl X Y Z S T → (X → Y) → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z))
    (hψ : ‖ψ‖ = 1) (hinit : D.init = initState X Y Z S T ψ) (pmax Q : ℝ) (R : ℕ)
    (hpm : 0 ≤ pmax) (hQ0 : 0 ≤ Q)
    (hstep : ∀ k V, k < T → D.step k = .repro V → ∃ p : X × Y × Z → S → ℝ,
      V = sampler p ∧ (∀ w t, 0 ≤ p w t) ∧ (∀ w, ∑ t, p w t = 1) ∧
      ∀ w x, ∑ t ∈ Finset.univ.filter (fun t => pt t = x), p w t ≤ pmax)
    (hQ : ∀ k, k < T → (D.step k).isRepro → (D.qhat k : ℝ) ≤ Q)
    (hR : D.nRepro ≤ R) :
    |D.accProb pt acc (fun _ => false) - D.accProb pt acc (fun _ => true)| ≤
      R * (Real.sqrt (Q * pmax) + Q * pmax / 2) :=
  D.ghhm_uniform_init pt acc ψ hψ hinit pmax Q R hpm hQ0
    (fun k V hk hV w x => by
      obtain ⟨p, rfl, hp, h1, hfib⟩ := hstep k V hk hV
      rw [sampler_fibre pt p hp h1 w x]
      exact hfib w x) hQ hR

end ReproAlg

/-- **Bridge to the classical oracle.** On the branch where the oracle register holds the
table `G`, a query acts as the standard oracle `xorOracle (G ∘ inl)` on the distinguisher's
`X × Y × Z` register (for every value of the sample registers). -/
theorem sliceL_qry (G : Orc X Y T) (v : St X Y Z S T) :
    sliceL G (qry X Y Z S T v) =
      ctrlU (fun _ : Fin T → S => xorOracle (Z := Z) (fun x => G (Sum.inl x))) (sliceL G v) := by
  ext ⟨w, s⟩
  rfl

/-- GHHM21 Thm. 1 (adaptive reprogramming), top-level name; see `ReproAlg.ghhm_adaptive`. -/
alias ghhm_adaptive := ReproAlg.ghhm_adaptive

/-- GHHM21 Thm. 6 (one reprogramming instruction); see `ReproAlg.ghhm_single`. -/
alias ghhm_single := ReproAlg.ghhm_single

/-- The paper's form `R (√(Q pmax) + Q pmax / 2)`; see `ReproAlg.ghhm_uniform`. -/
alias ghhm_uniform := ReproAlg.ghhm_uniform

/-- `ghhm_uniform` for the purified initial state `initState ψ`. -/
alias ghhm_uniform_init := ReproAlg.ghhm_uniform_init

/-- The purification equivalence; see `ReproAlg.accProb_purify`. -/
alias accProb_purify := ReproAlg.accProb_purify

end Purify

end QROM
