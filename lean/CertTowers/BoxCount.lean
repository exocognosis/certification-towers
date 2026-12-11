import Mathlib

/-!
# A box meets a d-dimensional affine subspace in at most m^d points

The counting core of the strong min-entropy lemma: for uniform `y` in a box whose
sides have at most `m` points, `Pr[A y = v] ≤ m^{dim ker A} / |box|`, because the
fiber is a coset of `ker A`.

Proof: some `d' ≤ d` coordinates determine every vector of the subspace
(a maximal linearly independent family of coordinate functionals restricted to
the subspace spans its dual), and those coordinates of a box point take at
most `m^{d'}` values.
-/

namespace CertTowers

open Module

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Coordinate `i`, restricted to the subspace `K`. -/
def coordOn (K : Submodule F (Fin n → F)) (i : Fin n) : Dual F K :=
  (LinearMap.proj i).comp K.subtype

omit [Fintype F] [DecidableEq F] in
/-- Some set `J` of at most `finrank K` coordinates determines every vector of `K`. -/
theorem exists_determining_coords (K : Submodule F (Fin n → F)) :
    ∃ J : Finset (Fin n), J.card ≤ finrank F K ∧
      ∀ w ∈ K, (∀ j ∈ J, w j = 0) → w = 0 := by
  classical
  obtain ⟨b, hbsub, hspan, hli⟩ := exists_linearIndependent F (Set.range (coordOn K))
  obtain ⟨u, hu, hinj⟩ := Set.exists_image_eq_and_injOn (coordOn K ⁻¹' b) (coordOn K)
  have hub : coordOn K '' u = b := by
    rw [hu, Set.image_preimage_eq_of_subset hbsub]
  refine ⟨u.toFinset, ?_, ?_⟩
  · have hfin : b.Finite := hub ▸ (u.toFinite.image _)
    have hcard : u.ncard = b.ncard := by
      rw [← hub, hinj.ncard_image]
    have hb : b.ncard ≤ finrank F (Dual F K) := by
      have := hfin.fintype
      rw [Set.ncard_eq_toFinset_card' b]
      have := hli.fintype_card_le_finrank
      simpa [Set.toFinset_card] using this
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
    simpa [Subspace.dual_finrank_eq] using hb
  · intro w hw hJ
    have hzero : ∀ g ∈ Submodule.span F b, g ⟨w, hw⟩ = 0 := by
      intro g hg
      refine Submodule.span_induction (p := fun g _ => g ⟨w, hw⟩ = 0) ?_ ?_ ?_ ?_ hg
      · intro g hgb
        rw [← hub] at hgb
        obtain ⟨i, hi, rfl⟩ := hgb
        simpa [coordOn] using hJ i (Set.mem_toFinset.2 hi)
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    funext i
    have := hzero (coordOn K i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    simpa [coordOn] using this

open Classical in
/-- **Box count.** A coset `y₀ + K` meets the box `∏ S i` (sides of at most
`m ≥ 1` points) in at most `m ^ finrank K` points. -/
theorem coset_box_card (K : Submodule F (Fin n → F)) (y₀ : Fin n → F)
    (S : Fin n → Finset F) {m : ℕ} (hm : 1 ≤ m) (hS : ∀ i, (S i).card ≤ m) :
    (Finset.univ.filter (fun y : Fin n → F => y - y₀ ∈ K ∧ ∀ i, y i ∈ S i)).card
      ≤ m ^ finrank F K := by
  classical
  obtain ⟨J, hJcard, hJ⟩ := exists_determining_coords K
  let proj : (Fin n → F) → (J → F) := fun y j => y j
  have hinj : Set.InjOn proj
      (Finset.univ.filter (fun y : Fin n → F => y - y₀ ∈ K ∧ ∀ i, y i ∈ S i) : Set _) := by
    intro y hy y' hy' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
    have hK : y - y' ∈ K := by
      have := K.sub_mem hy.1 hy'.1
      simpa using this
    have h0 := hJ (y - y') hK (fun j hj => by
      have := congrFun heq ⟨j, hj⟩
      simp [proj] at this
      simp [this])
    exact sub_eq_zero.1 h0
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y : Fin n → F => y - y₀ ∈ K ∧ ∀ i, y i ∈ S i),
      proj y ∈ Fintype.piFinset (fun j : J => S j) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [Fintype.mem_piFinset, proj, hy.2]
  calc _ ≤ (Fintype.piFinset (fun j : J => S j)).card :=
        Finset.card_le_card_of_injOn proj hmaps hinj
    _ = ∏ j : J, (S j).card := Fintype.card_piFinset _
    _ ≤ ∏ _j : J, m := Finset.prod_le_prod' fun j _ => hS j
    _ = m ^ J.card := by simp
    _ ≤ m ^ finrank F K := Nat.pow_le_pow_right hm hJcard

end CertTowers
