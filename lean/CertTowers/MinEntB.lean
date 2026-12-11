import CertTowers.MinEntropy
import CertTowers.BoxCount

/-!
# Lemma `lem:minent`(b): the composed count

The proof of `lem:minent`(b) sums the box count of each fiber `{A_I y = v}` (a coset of
`ker A_I`, `coset_box_card`) over the HighBits preimages `v` (`highbits_vec_fiber_card`). This file
composes the two over `ZMod q`: for any `ZMod q`-linear `L` (the action of `A_I` on coefficient
vectors), the box points `y` whose image has a fixed coefficient-wise HighBits pattern number at
most `(2γ₂+1)^m · M^{dim ker L}`, where `M` bounds the box sides. Dividing by `|B| = (2γ₁)^{n}`
with `M = 2γ₁`, `m = n = 256ℓ` and `dim ker L = d_I` gives `2^{-H_∞}` of `lem:minent`(b)
(`CertTowers.Params.minentBound_eq`).

Not modelled: the NTT isomorphism identifying `dim ker` with `d_I = Σ_j dim ker Â_I[j]`, and the
embedding of the integer box into `ZMod q` (injective since `2γ₁ < q`).
-/

open Finset Module

namespace CertTowers.MinEntB

open CertTowers.MinEntropy

variable {q : ℕ} [Fact q.Prime]

/-- **`lem:minent`(b), the count.** -/
theorem highbits_box_card (γ₂ : ℤ) (hγ : 0 < γ₂) {n m : ℕ}
    (L : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q)) (S : Fin n → Finset (ZMod q)) {M : ℕ}
    (hM : 1 ≤ M) (hS : ∀ i, (S i).card ≤ M) (w : Fin m → ℤ) :
    (univ.filter fun y : Fin n → ZMod q =>
        (∀ i, y i ∈ S i) ∧ ∀ j, highBits (q : ℤ) γ₂ ((L y j).val : ℤ) = w j).card
      ≤ (2 * γ₂ + 1).toNat ^ m * M ^ finrank (ZMod q) (LinearMap.ker L) := by
  classical
  set T := univ.filter fun v : Fin m → ZMod q => ∀ j, highBits (q : ℤ) γ₂ ((v j).val : ℤ) = w j
  have hT : T.card ≤ (2 * γ₂ + 1).toNat ^ m := by
    refine highbits_vec_fiber_card hγ (fun (v : Fin m → ZMod q) (j : Fin m) => ((v j).val : ℤ)) ?_ ?_ w
    · intro a b h
      funext j
      have h1 : ((a j).val : ℤ) = ((b j).val : ℤ) := congrFun h j
      exact ZMod.val_injective q (by exact_mod_cast h1)
    · intro v j
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (v j)⟩
  have hfib : ∀ v, (univ.filter fun y : Fin n → ZMod q => L y = v ∧ ∀ i, y i ∈ S i).card
      ≤ M ^ finrank (ZMod q) (LinearMap.ker L) := by
    intro v
    by_cases hne : (univ.filter fun y : Fin n → ZMod q => L y = v ∧ ∀ i, y i ∈ S i).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      simp only [mem_filter, mem_univ, true_and] at hy₀
      refine le_trans (card_le_card ?_) (coset_box_card (LinearMap.ker L) y₀ S hM hS)
      intro y hy
      simp only [mem_filter, mem_univ, true_and, LinearMap.mem_ker, map_sub] at hy ⊢
      exact ⟨by rw [hy.1, hy₀.1, sub_self], hy.2⟩
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have hsub : (univ.filter fun y : Fin n → ZMod q =>
        (∀ i, y i ∈ S i) ∧ ∀ j, highBits (q : ℤ) γ₂ ((L y j).val : ℤ) = w j)
      ⊆ T.biUnion fun v => univ.filter fun y : Fin n → ZMod q => L y = v ∧ ∀ i, y i ∈ S i := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, T]
    exact ⟨L y, hy.2, rfl, hy.1⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ v ∈ T, (univ.filter fun y : Fin n → ZMod q => L y = v ∧ ∀ i, y i ∈ S i).card :=
        card_biUnion_le
    _ ≤ ∑ _v ∈ T, M ^ finrank (ZMod q) (LinearMap.ker L) := sum_le_sum fun v _ => hfib v
    _ = T.card * M ^ finrank (ZMod q) (LinearMap.ker L) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hT

end CertTowers.MinEntB
