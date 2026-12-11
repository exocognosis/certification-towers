import CertTowers.Tower
import CertTowers.Conditioning

/-!
# Proposition `prop:laws`, items 1 and 3

* Item 1 (binding adds): `open_binding` extracts, from an equivocation, a collision of the leaf
  hash or of a node function; if the extracted-collision events have probabilities `ε_leaf` and
  `ε_ℓ`, the equivocation has probability at most `ε_leaf + Σ_ℓ ε_ℓ` (`binding_adds`, a union
  bound over the extracted level, on finite weights as in `CertTowers.Conditioning`).
* Item 3 (storage divides): with `N = ∏_{j ≤ L} K_j` atoms and `a_ℓ` bytes stored once per
  `∏_{j ≤ ℓ} K_j` atoms, the bytes per atom are `Σ_ℓ a_ℓ / ∏_{j ≤ ℓ} K_j` (`storage_divides`);
  an opening carries `Σ_ℓ (K_ℓ − 1)` sibling digests (`opening_siblings`).
-/

open Finset

namespace CertTowers.Laws

open CertTowers.Conditioning

theorem prob_union_le {Ω : Type*} [DecidableEq Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (A B : Finset Ω) : prob p (A ∪ B) ≤ prob p A + prob p B := by
  unfold prob
  rw [← sum_union_inter]
  have : 0 ≤ ∑ ω ∈ A ∩ B, p ω := sum_nonneg fun ω _ => hp ω
  linarith

theorem prob_biUnion_le {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (s : Finset ι) (C : ι → Finset Ω) :
    prob p (s.biUnion C) ≤ ∑ i ∈ s, prob p (C i) := by
  refine Finset.induction_on s (by simp [prob]) ?_
  intro i s hi ih
  rw [biUnion_insert, sum_insert hi]
  exact (prob_union_le hp _ _).trans (by linarith)

/-- **`prop:laws`(1), binding adds.** If every equivocation outcome lies in the leaf-collision
event or in some level's collision event (the extraction of `open_binding`), then
`Pr[equivocation] ≤ ε_leaf + Σ_ℓ ε_ℓ`. -/
theorem binding_adds {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {L : ℕ} (Eq Leaf : Finset Ω) (Coll : Fin L → Finset Ω)
    (hext : Eq ⊆ Leaf ∪ univ.biUnion Coll) (εleaf : ℝ) (ε : Fin L → ℝ)
    (hleaf : prob p Leaf ≤ εleaf) (hcoll : ∀ ℓ, prob p (Coll ℓ) ≤ ε ℓ) :
    prob p Eq ≤ εleaf + ∑ ℓ, ε ℓ := by
  have hU : prob p (univ.biUnion Coll) ≤ ∑ ℓ, prob p (Coll ℓ) := prob_biUnion_le hp _ _
  calc prob p Eq ≤ prob p (Leaf ∪ univ.biUnion Coll) := prob_mono hp hext
    _ ≤ prob p Leaf + prob p (univ.biUnion Coll) := prob_union_le hp _ _
    _ ≤ εleaf + ∑ ℓ, ε ℓ := add_le_add hleaf (hU.trans (sum_le_sum fun ℓ _ => hcoll ℓ))

/-- **`prop:laws`(3), storage divides.** Over `N = ∏_{j<L} K_j` atoms, level `ℓ` stores
`N / ∏_{j ≤ ℓ} K_j` attestations of `a_ℓ` bytes; the bytes per atom are
`Σ_ℓ a_ℓ / ∏_{j ≤ ℓ} K_j`. -/
theorem storage_divides (L : ℕ) (K : ℕ → ℚ) (hK : ∀ j, K j ≠ 0) (a : ℕ → ℚ) :
    (∑ ℓ ∈ range L, a ℓ * ((∏ j ∈ range L, K j) / ∏ j ∈ range (ℓ + 1), K j))
        / ∏ j ∈ range L, K j =
      ∑ ℓ ∈ range L, a ℓ / ∏ j ∈ range (ℓ + 1), K j := by
  have hN : (∏ j ∈ range L, K j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hK j
  rw [sum_div]
  refine sum_congr rfl fun ℓ _ => ?_
  have : (∏ j ∈ range (ℓ + 1), K j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hK j
  field_simp

/-- **`prop:laws`(3), opening cost.** If level `ℓ` of an opening has fan-in `K_ℓ`
(`|left| + 1 + |right| = K_ℓ`), the opening carries `Σ_ℓ (K_ℓ − 1)` sibling digests. -/
theorem opening_siblings {α : Type*} (ss : List (Step α)) (K : List ℕ)
    (hK : ss.map (fun s => s.left.length + 1 + s.right.length) = K) :
    (ss.map fun s => s.left.length + s.right.length).sum = (K.map fun k => k - 1).sum := by
  subst hK
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [ih]; congr 1; omega

end CertTowers.Laws
