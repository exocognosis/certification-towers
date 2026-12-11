/-
Equation `eq:rej1` (rejection-sampling analysis, §`sec:rejection`), LNCS preprint `paper.tex`.

The mask is uniform on `B = (−γ₁, γ₁]^{n}` (`n = 256ℓ`), the shift `v = c s₁` has `‖v‖∞ ≤ β`,
and the z-check accepts iff `‖y + v‖∞ < γ₁ − β`.

* `coord_count`: "for any fixed value of that coefficient, of the `2γ₁` possible mask values,
  exactly `2(γ₁−β) − 1` land `z` inside the box". No hypothesis `β < γ₁` is needed: read as
  `(2(γ₁−β) − 1).toNat`, the formula is also right (`0`) when `β ≥ γ₁`.
* `box_count`: over all `n` coefficients exactly `(2(γ₁−β) − 1)^n` of the `(2γ₁)^n` masks are
  accepted, for EVERY shift `v` with `‖v‖∞ ≤ β`: the acceptance probability does not depend on
  the key or the challenge.
* `mldsa65_z_accept`: at ML-DSA-65 (`γ₁ = 2^19`, `β = τη = 49·4 = 196`, `n = 256·5 = 1280`) the
  acceptance probability is exactly `(1048183/1048576)^1280`.
* `mldsa65_z_accept_bounds`: that number lies in `(0.6188, 0.6189)`. The paper's
  `e^{-256ℓβ/γ₁} = e^{-0.4785} ≈ 0.620` is an approximation of it (`e^{-0.47852} = 0.61970`,
  not machine-checked); the exact value rounds to `0.619`.
* `mldsa65_no_wrap`: `γ₁ + β < q/2`, so the integer box check agrees with FIPS 204's check on
  centred representatives mod `q`.

`eq:rej2` (the low-bits check, `≈ 0.317`) and the "nearly independent" product `≈ 0.196` are
heuristics in the paper and are not formalized.
-/
import Mathlib

open Finset

namespace LatticeAggregator.Rejection

-- `norm_num` must evaluate the 1280th powers exactly.
set_option exponentiation.threshold 1280

/-- **`eq:rej1`, one coefficient.** For `|v| ≤ β`, exactly `2(γ₁ − β) − 1` of the masks
`y ∈ (−γ₁, γ₁]` give `|y + v| < γ₁ − β`. -/
theorem coord_count {γ₁ β v : ℤ} (hv : |v| ≤ β) :
    ((Ioc (-γ₁) γ₁).filter (fun y => |y + v| < γ₁ - β)).card = (2 * (γ₁ - β) - 1).toNat := by
  have hv' := abs_le.mp hv
  have hset : (Ioc (-γ₁) γ₁).filter (fun y => |y + v| < γ₁ - β)
      = (Ioo (-(γ₁ - β)) (γ₁ - β)).map (Equiv.subRight v).toEmbedding := by
    ext y
    simp only [mem_filter, mem_Ioc, mem_map_equiv, Equiv.subRight_symm_apply, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      exact ⟨⟨by linarith [h.1, hv'.2], by linarith [h.2, hv'.1]⟩, h⟩
  rw [hset, card_map, Int.card_Ioo]
  congr 1; ring

/-- The mask box `(−γ₁, γ₁]^n`. -/
def boxB {n : ℕ} (γ₁ : ℤ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Ioc (-γ₁) γ₁

theorem card_B {n : ℕ} {γ₁ : ℤ} (hγ : 0 ≤ γ₁) : (boxB (n := n) γ₁).card = (2 * γ₁).toNat ^ n := by
  rw [boxB, Fintype.card_piFinset]
  simp only [Int.card_Ioc, prod_const, card_univ, Fintype.card_fin]
  congr 1; omega

/-- **`eq:rej1`, all coefficients.** For every shift `v` with `‖v‖∞ ≤ β`, exactly
`(2(γ₁ − β) − 1)^n` masks in `(−γ₁, γ₁]^n` pass the z-check. -/
theorem box_count {n : ℕ} {γ₁ β : ℤ} (v : Fin n → ℤ) (hv : ∀ i, |v i| ≤ β) :
    ((boxB γ₁).filter (fun y : Fin n → ℤ => ∀ i, |y i + v i| < γ₁ - β)).card
      = (2 * (γ₁ - β) - 1).toNat ^ n := by
  have hset : (boxB γ₁).filter (fun y : Fin n → ℤ => ∀ i, |y i + v i| < γ₁ - β)
      = Fintype.piFinset fun i => (Ioc (-γ₁) γ₁).filter (fun y => |y + v i| < γ₁ - β) := by
    ext y
    simp only [boxB, mem_filter, Fintype.mem_piFinset, forall_and]
  rw [hset, Fintype.card_piFinset]
  simp only [coord_count (hv _), prod_const, card_univ, Fintype.card_fin]

/-- **`eq:rej1` at ML-DSA-65.** For every `c s₁` with `‖c s₁‖∞ ≤ β = 196`, the z-check accepts
a uniform mask with probability exactly `(1048183/1048576)^1280`. -/
theorem mldsa65_z_accept (v : Fin 1280 → ℤ) (hv : ∀ i, |v i| ≤ 196) :
    (((boxB (2 ^ 19)).filter (fun y : Fin 1280 → ℤ => ∀ i, |y i + v i| < 2 ^ 19 - 196)).card : ℚ)
      / (boxB (n := 1280) (2 ^ 19)).card = (1048183 / 1048576 : ℚ) ^ 1280 := by
  rw [box_count v hv, card_B (by norm_num)]
  have h1 : (2 * ((2 : ℤ) ^ 19 - 196) - 1).toNat = 1048183 := by rfl
  have h2 : (2 * (2 : ℤ) ^ 19).toNat = 1048576 := by rfl
  rw [h1, h2, div_pow]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- The exact acceptance probability lies in `(0.6188, 0.6189)`. -/
theorem mldsa65_z_accept_bounds :
    (6188 / 10000 : ℚ) < (1048183 / 1048576 : ℚ) ^ 1280 ∧
      (1048183 / 1048576 : ℚ) ^ 1280 < 6189 / 10000 := by
  constructor <;> norm_num

/-- ML-DSA-65's `β = τ·η` and the no-wrap condition `γ₁ + β < q/2`. -/
theorem mldsa65_no_wrap : (196 : ℕ) = 49 * 4 ∧ 2 ^ 19 + 196 < 8380417 / 2 := by norm_num

end LatticeAggregator.Rejection
