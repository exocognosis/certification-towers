import LeanGames.QPurify
import LeanGames.QRejGame

/-!
# Branch semantics of the purified reprogramming model, and small tools

Tools for `LeanGames.QRejGhhm` (connecting `QRejGame`'s hop `G₀ → G₁` to `ghhm_uniform`).

* `ReproAlg.brv`: on the branch where the oracle register started in the classical table `G`,
  the amplitude of the classical label `c` (the table is then `tau … c.2 G`, `supp_evolve`).
  `brv_unitary`, `brv_query`, `brv_repro`: one step of the run on this amplitude (a query is
  the classical XOR oracle of the current table, a sampling step multiplies by the sampler's
  amplitude). `basisProb_evolve_initG`: the final basis measurement as a sum over `c`.
* `exists_rot`: every projective measurement `{K, Kᗮ}` on `EuclideanSpace ℂ M` is a basis
  measurement after a unitary.
* `look_sorted`, `look_none`: lookup in a list sorted by decreasing key returns the entry of
  maximal key.
* `sum_comp_inj`: averaging `F (f ∘ k)` over `f : J → α` for injective `k : I → J`.
-/

set_option linter.unusedSectionVars false

namespace QROM

open scoped InnerProductSpace

section Branch

variable {X Y Z S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Inhabited S]
  {T : ℕ}

theorem initG_fresh (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T) :
    Fresh X Y Z S T 0 (initG X Y Z S T ψ G) := fun c f ⟨k, _, hk⟩ => by
  simp only [initG, PiLp.toLp_apply]
  rw [if_neg]
  rintro ⟨h, -⟩
  exact hk (by rw [h])

namespace ReproAlg

variable (D : ReproAlg X Y Z S T) (pt : S → X)

theorem fresh_evolveG (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (n : ℕ) : Fresh X Y Z S T n (D.evolve pt b 0 n (initG X Y Z S T ψ G)) := by
  induction n with
  | zero => exact initG_fresh ψ G
  | succ n ih =>
    have := D.fresh_op pt b n _ (ih.mono (Nat.le_succ n))
    rw [evolve_succ, zero_add]
    exact this

/-- The branch amplitude: the run started from the classical table `G`, read at the classical
label `c` and the table `tau … c.2 G` that this branch carries. -/
noncomputable def brv (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (n : ℕ) (c : Cl X Y Z S T) : ℂ :=
  D.evolve pt b 0 n (initG X Y Z S T ψ G) (c, D.tau pt b n c.2 G)

theorem brv_zero (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (w : X × Y × Z) (s : Fin T → S) :
    D.brv pt b ψ G 0 (w, s) = if s = (fun _ => default) then ψ w else 0 := by
  change initG X Y Z S T ψ G ((w, s), D.tau pt b 0 s G) = _
  simp only [initG, PiLp.toLp_apply]
  by_cases h : s = fun _ => default
  · simp [h, tau]
  · simp [h]

theorem tau_unchanged (b : ℕ → Bool) (n : ℕ) (hn : n < T) (hr : (D.step n).isRepro = false)
    (s : Fin T → S) (G : Orc X Y T) : D.tau pt b (n + 1) s G = D.tau pt b n s G := by
  rw [tau_succ]; unfold tstep; simp [hn, hr]

theorem brv_unitary (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (n : ℕ) (hn : n < T)
    (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × Y × Z))
    (h : D.step n = .unitary U) (w : X × Y × Z) (s : Fin T → S) :
    D.brv pt b ψ G (n + 1) (w, s) =
      U s (WithLp.toLp 2 (fun w' => D.brv pt b ψ G n (w', s))) w := by
  have ht := D.tau_unchanged pt b n hn (by rw [h]; rfl) s G
  simp only [brv]
  rw [evolve_succ, zero_add, ht]
  unfold op
  rw [dif_pos hn, h]
  simp only [stepOp]
  rfl

theorem brv_query (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (n : ℕ) (hn : n < T) (h : D.step n = .query) (w : X × Y × Z) (s : Fin T → S) :
    D.brv pt b ψ G (n + 1) (w, s) =
      D.brv pt b ψ G n ((w.1, w.2.1 - D.tau pt b n s G (Sum.inl w.1), w.2.2), s) := by
  have ht := D.tau_unchanged pt b n hn (by rw [h]; rfl) s G
  simp only [brv]
  rw [evolve_succ, zero_add, ht]
  unfold op
  rw [dif_pos hn, h]
  simp only [stepOp]
  rfl

theorem brv_repro (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z)) (G : Orc X Y T)
    (n : ℕ) (hn : n < T) (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (h : D.step n = .repro V) (w : X × Y × Z) (s : Fin T → S) :
    D.brv pt b ψ G (n + 1) (w, s) =
      V w (EuclideanSpace.single default 1) (s ⟨n, hn⟩) *
        D.brv pt b ψ G n (w, Function.update s ⟨n, hn⟩ default) := by
  have hF := D.fresh_evolveG pt b ψ G n
  have hψ : ∀ (c : Cl X Y Z S T) f, c.2 ⟨n, hn⟩ ≠ default →
      D.evolve pt b 0 n (initG X Y Z S T ψ G) (c, f) = 0 :=
    fun c f hc => hF c f ⟨⟨n, hn⟩, le_rfl, hc⟩
  have htu : D.tau pt b n (Function.update s ⟨n, hn⟩ default) G = D.tau pt b n s G :=
    congrFun (D.tau_update pt b n s ⟨n, hn⟩ le_rfl default) G
  simp only [brv]
  rw [evolve_succ, zero_add, htu]
  unfold op
  rw [dif_pos hn, h]
  simp only [stepOp]
  cases hb : b n
  · have ht : D.tau pt b (n + 1) s G = D.tau pt b n s G := by
      rw [tau_succ]; unfold tstep; simp [hn, h, Step.isRepro, hb]
    rw [if_neg (by simp), ht, prep_apply_fresh _ V _ hψ]
  · have ht : D.tau pt b (n + 1) s G = D.tau pt b n s G ∘
        Equiv.swap (Sum.inl (pt (s ⟨n, hn⟩))) (Sum.inr ⟨n, hn⟩) := by
      rw [tau_succ]; unfold tstep; simp [hn, h, Step.isRepro, hb]
    rw [if_pos rfl, LinearIsometryEquiv.trans_apply, ht, swp_apply]
    have : (D.tau pt b n s G ∘ Equiv.swap (Sum.inl (pt (s ⟨n, hn⟩))) (Sum.inr ⟨n, hn⟩)) ∘
        Equiv.swap (Sum.inl (pt (s ⟨n, hn⟩))) (Sum.inr ⟨n, hn⟩) = D.tau pt b n s G := by
      funext i; simp
    rw [this, prep_apply_fresh _ V _ hψ]

/-- The final basis measurement of the run from the classical table `G`, as a sum over the
classical labels. -/
theorem basisProb_evolve_initG (b : ℕ → Bool) (ψ : EuclideanSpace ℂ (X × Y × Z))
    (G : Orc X Y T) (acc : Cl X Y Z S T → (X → Y) → Bool) :
    basisProb (fun m : Lab X Y Z S T => acc m.1 (fun x => m.2 (Sum.inl x)) = true)
        (D.evolve pt b 0 T (initG X Y Z S T ψ G)) =
      ∑ c : Cl X Y Z S T, if acc c (fun x => D.tau pt b T c.2 G (Sum.inl x)) = true then
        ‖D.brv pt b ψ G T c‖ ^ 2 else 0 := by
  unfold basisProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (D.tau pt b T c.2 G)]
  · rfl
  · intro f _ hf
    have h0 : D.evolve pt b 0 T (initG X Y Z S T ψ G) (c, f) = 0 := by
      by_contra h
      exact hf (D.supp_evolve pt b ψ G T c f h)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

end ReproAlg

end Branch

/-! ## Projective measurements as basis measurements -/

section Rot

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Every projective measurement is a computational-basis measurement after a unitary. -/
theorem exists_rot (K : Submodule ℂ (EuclideanSpace ℂ M)) :
    ∃ (R : EuclideanSpace ℂ M ≃ₗᵢ[ℂ] EuclideanSpace ℂ M) (Bs : Finset M),
      ∀ v, ‖K.starProjection v‖ ^ 2 = ∑ m ∈ Bs, ‖R v m‖ ^ 2 := by
  set n := Module.finrank ℂ K
  let bK := stdOrthonormalBasis ℂ K
  have hn : n ≤ Fintype.card M := by
    have := Submodule.finrank_le K
    simpa [finrank_euclideanSpace] using this
  let ι : Fin n ↪ M := (Fin.castLEEmb hn).trans (Fintype.equivFin M).symm.toEmbedding
  let f : M → EuclideanSpace ℂ M := fun m =>
    if h : ∃ a, ι a = m then (bK (Classical.choose h) : EuclideanSpace ℂ M) else 0
  have hf : ∀ a, f (ι a) = bK a := by
    intro a
    have h : ∃ a', ι a' = ι a := ⟨a, rfl⟩
    simp only [f, dif_pos h]
    rw [ι.injective (Classical.choose_spec h)]
  have hon : Orthonormal ℂ ((Set.range ι).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨a', rfl⟩⟩
    simp only [Set.domRestrict_apply, hf]
    rw [← Submodule.coe_inner, bK.inner_eq_ite]
    by_cases h : a = a'
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (ι.injective (congrArg Subtype.val h'))
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr, Finset.univ.map ι, fun v => ?_⟩
  rw [Finset.sum_map]
  have h1 : ‖K.starProjection v‖ = ‖bK.repr (K.orthogonalProjectionOnto v)‖ := by
    rw [LinearIsometryEquiv.norm_map]; rfl
  rw [h1, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bK.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    b.repr_apply_apply, hb _ ⟨a, rfl⟩, hf]

end Rot

/-! ## Lookup in a list sorted by decreasing key -/

section Look

variable {ι α β : Type*} [DecidableEq α]

theorem look_sorted (l : List ι) (key : ι → ℕ) (hl : l.Pairwise (fun i j => key j < key i))
    (A : ι → Prop) [DecidablePred A] (pnt : ι → α) (val : ι → β) (x : α) (i : ι)
    (hi : i ∈ l) (hA : A i) (hx : pnt i = x)
    (hmax : ∀ j ∈ l, A j → pnt j = x → key j ≤ key i) :
    QRej.look (l.filterMap fun j => if A j then some (pnt j, val j) else none) x =
      some (val i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hj : A j ∧ pnt j = x
    · have hij : i = j := by
        rcases List.mem_cons.1 hi with h | h
        · exact h
        · have h1 := hl.1 i h
          have h2 := hmax j List.mem_cons_self hj.1 hj.2
          omega
      subst hij
      simp [QRej.look, hj.1, hj.2]
    · have hi' : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd (h ▸ ⟨hA, hx⟩) hj
        · exact h
      have := ih hl.2 hi' fun k hk => hmax k (List.mem_cons_of_mem _ hk)
      by_cases hAj : A j
      · have hpx : pnt j ≠ x := fun h => hj ⟨hAj, h⟩
        simp [hAj, QRej.look, hpx, this]
      · simp [hAj, this]

theorem look_none (l : List ι) (A : ι → Prop) [DecidablePred A] (pnt : ι → α) (val : ι → β)
    (x : α) (h : ∀ j ∈ l, A j → pnt j ≠ x) :
    QRej.look (l.filterMap fun j => if A j then some (pnt j, val j) else none) x = none := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have ih' := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    by_cases hAj : A j
    · have hpx := h j List.mem_cons_self hAj
      simp [hAj, QRej.look, hpx, ih']
    · simp [hAj, ih']

end Look

/-! ## Averaging over a function restricted along an injection -/

section SumComp

variable {I J α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype α] [DecidableEq α]

/-- Averaging `F (f ∘ k)` over uniform `f : J → α` is averaging `F` over uniform `c : I → α`. -/
theorem avg_comp_inj [Nonempty α] (k : I → J) (hk : Function.Injective k) (F : (I → α) → ℝ) :
    (Fintype.card (J → α) : ℝ)⁻¹ * ∑ f : J → α, F (f ∘ k) =
      (Fintype.card (I → α) : ℝ)⁻¹ * ∑ c : I → α, F c := by
  classical
  let p : J → Prop := fun j => j ∈ Set.range k
  let e1 := Equiv.piEquivPiSubtypeProd p (fun _ => α)
  let ek : I ≃ {j // p j} := Equiv.ofInjective k hk
  let ea : ({j // p j} → α) ≃ (I → α) := (ek.arrowCongr (Equiv.refl α)).symm
  have hF : ∀ f : J → α, F (f ∘ k) = F (ea (e1 f).1) := fun f => by
    congr 1
  have hsum : ∑ f : J → α, F (f ∘ k) =
      (Fintype.card ({j // ¬ p j} → α) : ℝ) * ∑ c : I → α, F c := by
    simp_rw [hF]
    rw [← e1.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ea.sum_comp]
  have hcard : (Fintype.card (J → α) : ℝ) =
      Fintype.card (I → α) * Fintype.card ({j // ¬ p j} → α) := by
    rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_congr ea]; push_cast; ring
  have hpos : (Fintype.card ({j // ¬ p j} → α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpos' : (Fintype.card (I → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [hsum, hcard]
  field_simp


/-- Summing over `s : J → α` that are `default` outside the range of an injection `k`. -/
theorem sum_ext_inj {β : Type*} [AddCommMonoid β] [Inhabited α] (k : I → J)
    (hk : Function.Injective k) (F : (I → α) → β) :
    ∑ s : J → α, (if ∀ j, (∀ i, j ≠ k i) → s j = default then F (s ∘ k) else 0) =
      ∑ t : I → α, F t := by
  classical
  let p : J → Prop := fun j => j ∈ Set.range k
  let e1 := Equiv.piEquivPiSubtypeProd p (fun _ => α)
  let ek : I ≃ {j // p j} := Equiv.ofInjective k hk
  let ea : ({j // p j} → α) ≃ (I → α) := (ek.arrowCongr (Equiv.refl α)).symm
  have hea : ∀ a i, ea a i = a ⟨k i, ⟨i, rfl⟩⟩ := fun a i => rfl
  rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
  refine (Fintype.sum_congr _ _ fun a => ?_).trans (ea.sum_comp F)
  rw [Finset.sum_eq_single (fun _ => default)]
  · rw [if_pos]
    · congr 1
      funext i
      rw [hea]
      simp [e1, Equiv.piEquivPiSubtypeProd_symm_apply, p]
    · intro j hj
      have hpj : ¬ p j := by rintro ⟨i, rfl⟩; exact hj i rfl
      simp [e1, Equiv.piEquivPiSubtypeProd_symm_apply, hpj]
  · intro b _ hb
    rw [if_neg]
    intro hc
    apply hb
    funext ⟨j, hj⟩
    have := hc j (fun i he => hj ⟨i, he.symm⟩)
    simpa [e1, Equiv.piEquivPiSubtypeProd_symm_apply, hj] using this
  · intro h; exact absurd (Finset.mem_univ _) h

end SumComp


/-! ## Partition by a basis measurement -/

theorem mask_part {M α : Type*} [Fintype M] [DecidableEq M] [Fintype α] [DecidableEq α]
    (f : M → α) (u : EuclideanSpace ℂ M) :
    ∑ a, ‖mask (fun m => f m = a) u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp_rw [norm_mask_sq]
  unfold basisProb
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem mask_congr {M : Type*} [Fintype M] [DecidableEq M] (p q : M → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ m, p m ↔ q m) (v : EuclideanSpace ℂ M) : mask p v = mask q v := by
  refine PiLp.ext fun m => ?_
  by_cases hm : p m
  · rw [mask_apply, mask_apply, if_pos hm, if_pos ((h m).1 hm)]
  · rw [mask_apply, mask_apply, if_neg hm, if_neg (fun h' => hm ((h m).2 h'))]

end QROM
