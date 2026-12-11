/-
The bucket bound behind Lemma `lem:minent` (min-entropy of the commitment), used by
Theorem `thm:rej`.

FIPS 204 `Decompose` (Algorithm 36), with `α = 2γ₂`:
  `r₀ = r mod± α`; if `r − r₀ = q − 1` then `(r₁, r₀) = (0, r₀ − 1)` else `r₁ = (r − r₀)/α`.
`HighBits(r) = r₁`.

* `cmod_bounds`, `cmod_dvd`: `r mod± α ∈ (−γ₂, γ₂]`, and `α ∣ r − r mod± α`.
* `highbits_fiber_card`: **every HighBits value has at most `2γ₂ + 1` preimages in
  `[0, q)`**. A value `x ≠ 0` has at most `2γ₂`, the interval `(αx − γ₂, αx + γ₂]`. The value `0`
  has at most `(γ₂ + 1) + γ₂`, namely `[0, γ₂]` together with the wrap-around `(q − 1 − γ₂, q − 1]`.
* `highbits_vec_fiber_card`: for any injective map `f` from a finite type into `[0, q)^k`, the
  points whose image has a fixed coefficient-wise HighBits pattern number at most
  `(2γ₂ + 1)^k`. With `f` the injective map `y_j ↦ a_{ij} y_j + const` of Lemma `lem:minent`
  (`a_{ij}` a unit), and `y_j` uniform on `(2γ₁)^{256}` values, this gives
  `Pr[HighBits(Ay) = x] ≤ ((2γ₂ + 1)/(2γ₁))^{256}`.
-/
import Mathlib

open Finset

namespace CertTowers.MinEntropy

/-- Centred reduction `r mod± α`, for `α = 2γ₂`: the representative in `(−γ₂, γ₂]`. -/
def cmod (γ₂ r : ℤ) : ℤ :=
  if r % (2 * γ₂) > γ₂ then r % (2 * γ₂) - 2 * γ₂ else r % (2 * γ₂)

/-- FIPS 204 `HighBits` via `Decompose`. -/
def highBits (q γ₂ r : ℤ) : ℤ :=
  if r - cmod γ₂ r = q - 1 then 0 else (r - cmod γ₂ r) / (2 * γ₂)

theorem cmod_bounds {γ₂ : ℤ} (hγ : 0 < γ₂) (r : ℤ) : -γ₂ < cmod γ₂ r ∧ cmod γ₂ r ≤ γ₂ := by
  have h0 : 0 ≤ r % (2 * γ₂) := Int.emod_nonneg r (by omega)
  have h1 : r % (2 * γ₂) < 2 * γ₂ := Int.emod_lt_of_pos r (by omega)
  unfold cmod
  split_ifs with h <;> omega

theorem cmod_dvd (γ₂ r : ℤ) : 2 * γ₂ ∣ r - cmod γ₂ r := by
  unfold cmod
  have := Int.emod_def r (2 * γ₂)
  split_ifs
  · exact ⟨r / (2 * γ₂) + 1, by linarith⟩
  · exact ⟨r / (2 * γ₂), by linarith⟩

/-- **The bucket bound.** Every HighBits value has at most `2γ₂ + 1` preimages in `[0, q)`. -/
theorem highbits_fiber_card {q γ₂ : ℤ} (hγ : 0 < γ₂) (x : ℤ) :
    ((Ico 0 q).filter fun r => highBits q γ₂ r = x).card ≤ (2 * γ₂ + 1).toNat := by
  by_cases hx : x = 0
  · subst hx
    -- preimages of 0: [0, γ₂] and the wrap-around (q − 1 − γ₂, q − 1]
    have hsub : ((Ico 0 q).filter fun r => highBits q γ₂ r = 0)
        ⊆ Icc 0 γ₂ ∪ Ioc (q - 1 - γ₂) (q - 1) := by
      intro r hr
      simp only [mem_filter, mem_Ico] at hr
      obtain ⟨⟨hr0, hrq⟩, h⟩ := hr
      obtain ⟨lo, hi⟩ := cmod_bounds hγ r
      obtain ⟨k, hk⟩ := cmod_dvd γ₂ r
      simp only [mem_union, mem_Icc, mem_Ioc]
      unfold highBits at h
      split_ifs at h with hw
      · right; constructor <;> omega
      · left
        rw [hk, Int.mul_ediv_cancel_left _ (by omega)] at h
        subst h
        constructor <;> omega
    calc _ ≤ (Icc 0 γ₂ ∪ Ioc (q - 1 - γ₂) (q - 1)).card := card_le_card hsub
      _ ≤ (Icc 0 γ₂).card + (Ioc (q - 1 - γ₂) (q - 1)).card := card_union_le _ _
      _ = (2 * γ₂ + 1).toNat := by
          rw [Int.card_Icc, Int.card_Ioc]; omega
  · -- preimages of x ≠ 0: the interval (2γ₂x − γ₂, 2γ₂x + γ₂]
    have hsub : ((Ico 0 q).filter fun r => highBits q γ₂ r = x)
        ⊆ Ioc (2 * γ₂ * x - γ₂) (2 * γ₂ * x + γ₂) := by
      intro r hr
      simp only [mem_filter, mem_Ico] at hr
      obtain ⟨_, h⟩ := hr
      obtain ⟨lo, hi⟩ := cmod_bounds hγ r
      obtain ⟨k, hk⟩ := cmod_dvd γ₂ r
      simp only [mem_Ioc]
      unfold highBits at h
      split_ifs at h with hw
      · exact absurd h.symm hx
      · rw [hk, Int.mul_ediv_cancel_left _ (by omega)] at h
        subst h
        constructor <;> nlinarith
    calc _ ≤ (Ioc (2 * γ₂ * x - γ₂) (2 * γ₂ * x + γ₂)).card := card_le_card hsub
      _ ≤ (2 * γ₂ + 1).toNat := by rw [Int.card_Ioc]; omega

/-- **The vector bound.** For an injective map `f` into `[0, q)^k`, the points whose image has a
fixed coefficient-wise HighBits pattern number at most `(2γ₂ + 1)^k`. -/
theorem highbits_vec_fiber_card {q γ₂ : ℤ} (hγ : 0 < γ₂) {k : ℕ} {Y : Type*} [Fintype Y]
    [DecidableEq Y] (f : Y → Fin k → ℤ) (hf : Function.Injective f)
    (hrange : ∀ y i, 0 ≤ f y i ∧ f y i < q) (x : Fin k → ℤ) :
    (univ.filter fun y => ∀ i, highBits q γ₂ (f y i) = x i).card ≤ (2 * γ₂ + 1).toNat ^ k := by
  classical
  let T : Fin k → Finset ℤ := fun i => (Ico 0 q).filter fun r => highBits q γ₂ r = x i
  have hmaps : ∀ y ∈ (univ.filter fun y => ∀ i, highBits q γ₂ (f y i) = x i),
      f y ∈ Fintype.piFinset T := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [Fintype.mem_piFinset]
    intro i
    simp only [T, mem_filter, mem_Ico]
    exact ⟨hrange y i, hy i⟩
  calc _ ≤ (Fintype.piFinset T).card :=
        card_le_card_of_injOn f hmaps (hf.injOn)
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ _i : Fin k, (2 * γ₂ + 1).toNat :=
        prod_le_prod' fun i _ => highbits_fiber_card hγ (x i)
    _ = (2 * γ₂ + 1).toNat ^ k := by simp

/-- ML-DSA-65: `q = 8380417`, `γ₂ = (q − 1)/32 = 261888`, so each bucket has at most 523,777
elements, against `2γ₁ = 2^20` mask values per coefficient. -/
theorem mldsa65_bucket :
    (2 * (261888 : ℤ) + 1).toNat = 523777 ∧ (8380417 - 1) / 32 = (261888 : ℤ) := by
  constructor <;> norm_num

end CertTowers.MinEntropy
