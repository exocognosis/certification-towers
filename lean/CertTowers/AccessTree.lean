/-
Proposition `prop:worst` (paper commit 304dd8c): worst-case thresholds of read-once threshold
trees, for mixed arities `(k₁,t₁),…,(k_L,t_L)` listed root first.

Leaves are addresses `a = [a₁,…,a_L]` with `a_j < k_j`. For a leaf set `S`,
  F_0(S) = [[] ∈ S],   F_{(k,t)::ar}(S) = [#{j < k : F_ar(S_j)} ≥ t],
where `S_j = {a : j :: a ∈ S}` is the restriction to the `j`-th subtree.

* `minAuth_isLeast`: the least size of an authorized subset of the leaves is `∏ t_j`
  (needs `t_j ≤ k_j`).
* `minBlock_isLeast`: the least size of a blocking set `B` (one whose complement in the leaves
  is unauthorized) is `∏ (k_j − t_j + 1)` (needs `1 ≤ t_j`).
* uniform corollaries `t^L` and `(k − t + 1)^L`, and `t^L = N^{log_k t}` with `N = k^L`.

Both side conditions are implicit in the paper: with `t_j > k_j` no set is authorized, and with
`t_j = 0` every set (even `∅`) is authorized at that node, so nothing blocks.
-/
import Mathlib

open Finset

namespace CertTowers.Access

attribute [local instance] Classical.propDecidable

/-- Restriction of a leaf set to the `j`-th subtree. -/
noncomputable def restrict (S : Finset (List ℕ)) (j : ℕ) : Finset (List ℕ) :=
  (S.filter (fun a => a.head? = some j)).image List.tail

theorem mem_restrict {S : Finset (List ℕ)} {j : ℕ} {a : List ℕ} :
    a ∈ restrict S j ↔ j :: a ∈ S := by
  unfold restrict
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hh⟩, rfl⟩
    cases b with
    | nil => simp at hh
    | cons x b => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; simpa using hb
  · intro h; exact ⟨j :: a, ⟨h, rfl⟩, rfl⟩

/-- The access function of a read-once threshold tree with gadget list `ar = [(k₁,t₁),…]`. -/
noncomputable def F : List (ℕ × ℕ) → Finset (List ℕ) → Prop
  | [], S => [] ∈ S
  | (k, t) :: ar, S => t ≤ ((range k).filter (fun j => F ar (restrict S j))).card

/-- The grid of leaves for an arity list. -/
def leaves : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | k :: ks => (range k).biUnion (fun j => (leaves ks).image (List.cons j))

theorem mem_leaves_cons {k : ℕ} {ks : List ℕ} {b : List ℕ} :
    b ∈ leaves (k :: ks) ↔ ∃ j < k, ∃ a ∈ leaves ks, b = j :: a := by
  simp only [leaves, mem_biUnion, mem_range, mem_image]
  constructor
  · rintro ⟨j, hj, a, ha, rfl⟩; exact ⟨j, hj, a, ha, rfl⟩
  · rintro ⟨j, hj, a, ha, rfl⟩; exact ⟨j, hj, a, ha, rfl⟩

theorem cons_mem_leaves_cons {k j : ℕ} {ks : List ℕ} {a : List ℕ} :
    j :: a ∈ leaves (k :: ks) ↔ j < k ∧ a ∈ leaves ks := by
  rw [mem_leaves_cons]
  constructor
  · rintro ⟨j', hj', a', ha', h⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨hj', ha'⟩
  · rintro ⟨hj, ha⟩; exact ⟨j, hj, a, ha, rfl⟩

theorem card_leaves (ks : List ℕ) : (leaves ks).card = ks.prod := by
  induction ks with
  | nil => simp [leaves]
  | cons k ks ih =>
    rw [leaves, card_biUnion]
    · simp only [card_image_of_injective _ (List.cons_injective), ih, sum_const, card_range,
        smul_eq_mul, List.prod_cons]
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hbx hby
      simp only [mem_image] at hbx hby
      obtain ⟨a, _, rfl⟩ := hbx
      obtain ⟨a', _, h⟩ := hby
      exact hxy (List.cons.inj h).1.symm

theorem restrict_leaves {u j : ℕ} {us : List ℕ} (hj : j < u) :
    restrict (leaves (u :: us)) j = leaves us := by
  ext a; rw [mem_restrict, cons_mem_leaves_cons]; simp [hj]

theorem leaves_mono : ∀ {us ks : List ℕ}, List.Forall₂ (· ≤ ·) us ks → leaves us ⊆ leaves ks
  | [], [], _ => le_refl _
  | u :: us, k :: ks, List.Forall₂.cons huk hrest => by
    intro b hb
    rw [mem_leaves_cons] at hb ⊢
    obtain ⟨j, hj, a, ha, rfl⟩ := hb
    exact ⟨j, lt_of_lt_of_le hj huk, a, leaves_mono hrest ha, rfl⟩

/-! ### Minimum authorized sets -/

/-- Lower bound: every authorized set has at least `∏ t_j` elements. -/
theorem prod_le_card_of_F : ∀ (ar : List (ℕ × ℕ)) (S : Finset (List ℕ)),
    F ar S → (ar.map Prod.snd).prod ≤ S.card
  | [], S, hS => by
    simp only [List.map_nil, List.prod_nil]
    exact Finset.card_pos.mpr ⟨_, hS⟩
  | (k, t) :: ar, S, hS => by
    simp only [F] at hS
    simp only [List.map_cons, List.prod_cons]
    set J := (range k).filter (fun j => F ar (restrict S j)) with hJ
    have hsub : J.biUnion (fun j => S.filter (fun a => a.head? = some j)) ⊆ S := by
      intro a ha; simp only [mem_biUnion, mem_filter] at ha; obtain ⟨_, _, h, _⟩ := ha; exact h
    have hdisj : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
        Disjoint (S.filter (fun a => a.head? = some x)) (S.filter (fun a => a.head? = some y)) := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a hax hay
      simp only [mem_filter] at hax hay
      rw [hax.2] at hay
      exact hxy (Option.some.inj hay.2)
    calc t * (ar.map Prod.snd).prod ≤ J.card * (ar.map Prod.snd).prod :=
          Nat.mul_le_mul_right _ hS
      _ = ∑ j ∈ J, (ar.map Prod.snd).prod := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, (restrict S j).card := by
          apply sum_le_sum
          intro j hj
          exact prod_le_card_of_F ar _ (mem_filter.mp hj).2
      _ ≤ ∑ j ∈ J, (S.filter (fun a => a.head? = some j)).card := by
          apply sum_le_sum; intro j _; exact card_image_le
      _ = (J.biUnion (fun j => S.filter (fun a => a.head? = some j))).card :=
          (card_biUnion hdisj).symm
      _ ≤ S.card := card_le_card hsub

/-- Gadgets are well formed for authorization: `t_j ≤ k_j`. -/
def WellFormed (ar : List (ℕ × ℕ)) : Prop := ∀ p ∈ ar, p.2 ≤ p.1

/-- The sub-grid choosing the first `t_j` children at every level is authorized. -/
theorem F_leaves_snd : ∀ (ar : List (ℕ × ℕ)), WellFormed ar → F ar (leaves (ar.map Prod.snd))
  | [], _ => by simp [F, leaves]
  | (k, t) :: ar, hwf => by
    simp only [F, List.map_cons]
    have hwf' : WellFormed ar := fun p hp => hwf p (List.mem_cons_of_mem _ hp)
    have htk : t ≤ k := hwf (k, t) (List.mem_cons_self ..)
    calc t = (range t).card := (card_range t).symm
      _ ≤ _ := by
        apply card_le_card
        intro j hj
        have hjt := mem_range.mp hj
        rw [mem_filter, mem_range, restrict_leaves hjt]
        exact ⟨lt_of_lt_of_le hjt htk, F_leaves_snd ar hwf'⟩

theorem forall₂_snd_fst : ∀ (ar : List (ℕ × ℕ)), WellFormed ar →
    List.Forall₂ (· ≤ ·) (ar.map Prod.snd) (ar.map Prod.fst)
  | [], _ => List.Forall₂.nil
  | p :: ar, hwf =>
    List.Forall₂.cons (hwf p (List.mem_cons_self ..))
      (forall₂_snd_fst ar fun q hq => hwf q (List.mem_cons_of_mem _ hq))

/-- **Proposition `prop:worst`, first item (mixed arities).** The least size of an authorized
set of leaves is `∏ t_j`. -/
theorem minAuth_isLeast (ar : List (ℕ × ℕ)) (hwf : WellFormed ar) :
    IsLeast {N | ∃ S ⊆ leaves (ar.map Prod.fst), F ar S ∧ S.card = N} (ar.map Prod.snd).prod := by
  refine ⟨⟨leaves (ar.map Prod.snd), leaves_mono (forall₂_snd_fst ar hwf),
    F_leaves_snd ar hwf, card_leaves _⟩, ?_⟩
  rintro N ⟨S, -, hS, rfl⟩
  exact prod_le_card_of_F ar S hS

/-! ### Minimum blocking sets -/

/-- Dual gadget list: thresholds `k − t + 1`. -/
def dual (ar : List (ℕ × ℕ)) : List (ℕ × ℕ) := ar.map fun p => (p.1, p.1 + 1 - p.2)

theorem dual_fst (ar : List (ℕ × ℕ)) : (dual ar).map Prod.fst = ar.map Prod.fst := by
  simp [dual, List.map_map, Function.comp_def]

theorem restrict_sdiff {k j : ℕ} {ks : List ℕ} (hj : j < k) (B : Finset (List ℕ)) :
    restrict (leaves (k :: ks) \ B) j = leaves ks \ restrict B j := by
  ext a
  simp only [mem_restrict, mem_sdiff, cons_mem_leaves_cons, hj, true_and]

/-- A set blocks iff it is authorized in the dual tree (no side conditions). -/
theorem blocks_iff_dual : ∀ (ar : List (ℕ × ℕ)) (B : Finset (List ℕ)),
    ¬ F ar (leaves (ar.map Prod.fst) \ B) ↔ F (dual ar) B
  | [], B => by simp [F, dual, leaves]
  | (k, t) :: ar, B => by
    simp only [F, dual, List.map_cons]
    rw [← dual]
    have hcongr : (range k).filter (fun j => F ar (restrict (leaves (k :: ar.map Prod.fst) \ B) j))
        = (range k).filter (fun j => ¬ F (dual ar) (restrict B j)) := by
      apply Finset.filter_congr
      intro j hj
      rw [restrict_sdiff (mem_range.mp hj), ← not_iff_not, not_not]
      exact blocks_iff_dual ar (restrict B j)
    rw [hcongr]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := range k) (fun j => F (dual ar) (restrict B j))
    rw [card_range] at hsum
    omega

/-- Thresholds are positive: `1 ≤ t_j`. -/
def PosThr (ar : List (ℕ × ℕ)) : Prop := ∀ p ∈ ar, 1 ≤ p.2

theorem dual_wellFormed (ar : List (ℕ × ℕ)) (h : PosThr ar) : WellFormed (dual ar) := by
  intro p hp
  simp only [dual, List.mem_map] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  have := h p' hp'
  simp only; omega

/-- **Proposition `prop:worst`, second item (mixed arities).** The least size of a set `B` of
leaves whose complement is unauthorized is `∏ (k_j − t_j + 1)`. -/
theorem minBlock_isLeast (ar : List (ℕ × ℕ)) (hpos : PosThr ar) :
    IsLeast {N | ∃ B ⊆ leaves (ar.map Prod.fst), ¬ F ar (leaves (ar.map Prod.fst) \ B) ∧ B.card = N}
      (ar.map fun p => p.1 + 1 - p.2).prod := by
  have hd := minAuth_isLeast (dual ar) (dual_wellFormed ar hpos)
  rw [dual_fst] at hd
  have e : (dual ar).map Prod.snd = ar.map fun p => p.1 + 1 - p.2 := by
    simp [dual, List.map_map, Function.comp_def]
  rw [e] at hd
  convert hd using 3 with N
  constructor
  · rintro ⟨B, hB, hbl, hc⟩; exact ⟨B, hB, (blocks_iff_dual ar B).mp hbl, hc⟩
  · rintro ⟨B, hB, hbl, hc⟩; exact ⟨B, hB, (blocks_iff_dual ar B).mpr hbl, hc⟩

/-! ### Uniform trees -/

/-- **Proposition `prop:worst`, uniform `t`-of-`k` tree of depth `L`: authorized.** -/
theorem minAuth_uniform (k t L : ℕ) (htk : t ≤ k) :
    IsLeast {N | ∃ S ⊆ leaves (List.replicate L k), F (List.replicate L (k, t)) S ∧ S.card = N}
      (t ^ L) := by
  have := minAuth_isLeast (List.replicate L (k, t)) (by
    intro p hp; rw [List.eq_of_mem_replicate hp]; exact htk)
  simpa [List.map_replicate, List.prod_replicate] using this

/-- **Proposition `prop:worst`, uniform `t`-of-`k` tree of depth `L`: blocking.** -/
theorem minBlock_uniform (k t L : ℕ) (ht : 1 ≤ t) :
    IsLeast {N | ∃ B ⊆ leaves (List.replicate L k),
        ¬ F (List.replicate L (k, t)) (leaves (List.replicate L k) \ B) ∧ B.card = N}
      ((k + 1 - t) ^ L) := by
  have := minBlock_isLeast (List.replicate L (k, t)) (by
    intro p hp; rw [List.eq_of_mem_replicate hp]; exact ht)
  simpa [List.map_replicate, List.prod_replicate] using this

/-- `t^L = N^{log_k t}` with `N = k^L` (the box-counting exponent `D = log_k t`). -/
theorem tL_eq_rpow (k t L : ℕ) (hk : 1 < k) (ht : 0 < t) :
    ((t : ℝ) ^ L) = ((k : ℝ) ^ L) ^ (Real.logb k t) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (k : ℝ) ≠ 1 := by exact_mod_cast (show k ≠ 1 by omega)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, mul_comm,
    Real.rpow_mul hk0.le, Real.rpow_logb hk0 hk1 ht0]

end CertTowers.Access
