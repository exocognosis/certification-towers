import Mathlib

/-!
# Lemma `lem:shift`: the accepted mask shift is a bijection onto the accepted box

Coefficient vectors `Fin n → ℤ`. The mask box `B = (−γ₁, γ₁]^n`, the accepted box
`B' = (−(γ₁−β), γ₁−β)^n`, a shift `s = c s₁` with `‖s‖_∞ ≤ β`, and any acceptance predicate `acc`
on `z` (the public test `Acc(z, c; A, t)`). With `b(y) = 1[y + s ∈ B'] · acc(y + s)`:

* `shift_count`: for every `z₀`, exactly `1[z₀ ∈ B' ∧ acc z₀]` masks `y ∈ B` have `b(y) = 1` and
  `y + s = z₀`; dividing by `|B|` is the displayed identity of `lem:shift`.
* `zcheck_count`: the `z`-check alone accepts exactly `(2(γ₁−β)−1)^n` of the `(2γ₁)^n` masks, for
  every shift, which is the exact `PzExact` of the paper (`CertTowers.Params.pz_bounds`).
* `shift_identity`: on `z = y + c s₁`, `A z − c t = A y − c s₂` for `t = A s₁ + s₂`.

Not modelled: that FIPS 204's remaining checks are functions of `A y − c s₂` and `c t₀` (they are,
by definition), and the HighBits correctness claim `HighBits(Ay) = HighBits(Ay − cs₂)`.
-/

open Finset

namespace CertTowers.Shift

variable {n : ℕ}

/-- The mask box `(−γ₁, γ₁]^n`. -/
def boxB (γ₁ : ℤ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Ioc (-γ₁) γ₁

/-- The accepted box `(−(γ₁−β), γ₁−β)^n`. -/
def boxB' (γ₁ β : ℤ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Ioo (-(γ₁ - β)) (γ₁ - β)

/-- `B' + [−β, β]^n ⊆ B`. -/
theorem shift_mem {γ₁ β : ℤ} {s z : Fin n → ℤ} (hs : ∀ i, |s i| ≤ β) (hz : z ∈ boxB' γ₁ β) :
    z - s ∈ boxB γ₁ := by
  simp only [boxB, boxB', Fintype.mem_piFinset, mem_Ioc, mem_Ioo] at hz ⊢
  intro i
  have := hz i; have := abs_le.1 (hs i)
  simp only [Pi.sub_apply]; constructor <;> linarith

/-- **`lem:shift`, the count.** For every `z₀`, the masks `y ∈ B` with `b(y) = 1` and `y + s = z₀`
number exactly `1[z₀ ∈ B' ∧ acc z₀]`. -/
theorem shift_count (γ₁ β : ℤ) (s : Fin n → ℤ) (hs : ∀ i, |s i| ≤ β)
    (acc : (Fin n → ℤ) → Prop) [DecidablePred acc] (z₀ : Fin n → ℤ) :
    ((boxB γ₁).filter fun y => (y + s ∈ boxB' γ₁ β ∧ acc (y + s)) ∧ y + s = z₀).card =
      if z₀ ∈ boxB' γ₁ β ∧ acc z₀ then 1 else 0 := by
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨z₀ - s, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, -, hy⟩; rw [← hy]; abel
    · rintro rfl
      refine ⟨shift_mem hs h.1, ?_, by abel⟩
      rw [sub_add_cancel]; exact h
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨h1, h2⟩
    exact h (h2 ▸ h1)

/-- **The exact `z`-check probability.** For `0 ≤ β < γ₁` and every shift with `‖s‖_∞ ≤ β`, the
masks `y ∈ B` with `y + s ∈ B'` number exactly `(2(γ₁−β)−1)^n`, against `|B| = (2γ₁)^n`. -/
theorem zcheck_count (γ₁ β : ℤ) (hβ : β < γ₁) (s : Fin n → ℤ) (hs : ∀ i, |s i| ≤ β) :
    ((boxB γ₁).filter fun y => y + s ∈ boxB' γ₁ β).card = (2 * (γ₁ - β) - 1).toNat ^ n ∧
      (boxB (n := n) γ₁).card = (2 * γ₁).toNat ^ n := by
  constructor
  · have : (boxB γ₁).filter (fun y => y + s ∈ boxB' γ₁ β) = (boxB' γ₁ β).image (· - s) := by
      ext y
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨-, h⟩; exact ⟨y + s, h, by abel⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨shift_mem hs hz, by rw [sub_add_cancel]; exact hz⟩
    rw [this, card_image_of_injective _ (sub_left_injective), boxB', Fintype.card_piFinset,
      prod_const, card_univ, Fintype.card_fin, Int.card_Ioo]
    congr 1; omega
  · rw [boxB, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ioc]
    congr 1; omega

/-- **`lem:shift`, the identity.** For a linear `A` over a commutative ring, `t = A s₁ + s₂` and
`z = y + c s₁`: `A z − c t = A y − c s₂`. -/
theorem shift_identity {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (A : M →ₗ[R] N) (c : R) (y s₁ : M) (s₂ : N) :
    A (y + c • s₁) - c • (A s₁ + s₂) = A y - c • s₂ := by
  rw [map_add, map_smul, smul_add]; abel

end CertTowers.Shift
