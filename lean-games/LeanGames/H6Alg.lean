import Mathlib

/-!
# FIPS 204 `HighBits` and `UseHint`, and the hint-closeness bound (for `thm:comp`, `H₆`)

Ported from `CertTowers.MinEntropy` and `CertTowers.AlgHighBits` (the `lean/` project, a different
Lean and Mathlib; definitions copied verbatim, proofs re-checked here): `cmod`, `highBits`,
`lowBits`, `useHint` (FIPS 204 Algorithms 36, 37, 40), `cmod_bounds`, `cmod_dvd`, `cmod_eq`,
`decomp_normal`, `decomp_wrap`, `decomp_exists`.

New here, for the link of SelfTargetMSIS in verification form to the textbook form on
`[A | t₁·2^d | I]` ([KLS18]; Dilithium's hint lemma, FIPS 204 / [DKL+18, Lemma 1]):

* `useHint_range`: `0 ≤ UseHint(h, r) < m`.
* `useHint_close`: for every hint bit `h` and `r ∈ [0, q)`, `q = 2γ₂ m + 1`, there are `u`, `j`
  with `r + u = 2γ₂ · UseHint(h, r) + q j` and `|u| ≤ 2γ₂ + 1`, i.e.
  `‖r − α·UseHint(h, r)‖∞ ≤ α + 1` (mod± `q`), `α = 2γ₂`.
-/

namespace LeanGames.Alg

/-- `r mod± 2γ₂ ∈ (−γ₂, γ₂]`. -/
def cmod (γ₂ r : ℤ) : ℤ :=
  if r % (2 * γ₂) > γ₂ then r % (2 * γ₂) - 2 * γ₂ else r % (2 * γ₂)

/-- FIPS 204 `HighBits` via `Decompose` (Algorithms 36–37, with the wrap-around `r − r₀ = q − 1`). -/
def highBits (q γ₂ r : ℤ) : ℤ :=
  if r - cmod γ₂ r = q - 1 then 0 else (r - cmod γ₂ r) / (2 * γ₂)

/-- FIPS 204 `LowBits`: the second output `r₀` of `Decompose` (`r₀ − 1` in the wrap-around case). -/
def lowBits (q γ₂ r : ℤ) : ℤ :=
  if r - cmod γ₂ r = q - 1 then cmod γ₂ r - 1 else cmod γ₂ r

/-- FIPS 204 `UseHint(h, r)` (Algorithm 40), `m = (q − 1)/(2γ₂)`. -/
def useHint (q γ₂ : ℤ) (h : Bool) (r : ℤ) : ℤ :=
  if h then
    (if lowBits q γ₂ r > 0 then (highBits q γ₂ r + 1) % ((q - 1) / (2 * γ₂))
      else (highBits q γ₂ r - 1) % ((q - 1) / (2 * γ₂)))
  else highBits q γ₂ r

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

section General

variable {g m : ℤ}

theorem lt_of_two_mul (hg : 0 < g) {a b : ℤ} (h : 2 * g * a < 2 * g * b) : a < b :=
  lt_of_mul_lt_mul_left h (by positivity)

/-- `r mod± 2γ₂` of `2γ₂ k + t` is `t` for `t ∈ (−γ₂, γ₂]`. -/
theorem cmod_eq (hg : 0 < g) (k t : ℤ) (ht : -g < t ∧ t ≤ g) : cmod g (2 * g * k + t) = t := by
  obtain ⟨lo, hi⟩ := cmod_bounds hg (2 * g * k + t)
  obtain ⟨j, hj⟩ := cmod_dvd g (2 * g * k + t)
  have h1 : k < j + 1 := lt_of_two_mul hg (by nlinarith)
  have h2 : j - 1 < k := lt_of_two_mul hg (by nlinarith)
  have hkj : k = j := by omega
  subst hkj
  linarith

/-- `Decompose` of `2γ₂ k + t`, `t ∈ (−γ₂, γ₂]`, off the wrap-around (`k ≠ m`). -/
theorem decomp_normal (hg : 0 < g) (k t : ℤ) (ht : -g < t ∧ t ≤ g) (hk : k ≠ m) :
    highBits (2 * g * m + 1) g (2 * g * k + t) = k ∧
      lowBits (2 * g * m + 1) g (2 * g * k + t) = t := by
  have hc := cmod_eq hg k t ht
  have hne : 2 * g * k + t - cmod g (2 * g * k + t) ≠ 2 * g * m + 1 - 1 := by
    rw [hc]; intro h
    exact hk (mul_left_cancel₀ (by positivity : (2 * g : ℤ) ≠ 0) (by linarith))
  refine ⟨?_, ?_⟩
  · unfold highBits; rw [if_neg hne, hc, add_sub_cancel_right,
      Int.mul_ediv_cancel_left _ (by positivity : (2 * g : ℤ) ≠ 0)]
  · unfold lowBits; rw [if_neg hne, hc]

/-- `Decompose` of `2γ₂ m + t` (the wrap-around): `HighBits = 0`, `LowBits = t − 1`. -/
theorem decomp_wrap (hg : 0 < g) (t : ℤ) (ht : -g < t ∧ t ≤ g) :
    highBits (2 * g * m + 1) g (2 * g * m + t) = 0 ∧
      lowBits (2 * g * m + 1) g (2 * g * m + t) = t - 1 := by
  have hc := cmod_eq hg m t ht
  have he : 2 * g * m + t - cmod g (2 * g * m + t) = 2 * g * m + 1 - 1 := by rw [hc]; ring
  refine ⟨?_, ?_⟩
  · unfold highBits; rw [if_pos he]
  · unfold lowBits; rw [if_pos he, hc]

/-- Every `r ∈ [0, q)` is `2γ₂ k + t` with `t ∈ (−γ₂, γ₂]`, `0 ≤ k ≤ m`, and `t ≤ 0` if `k = m`. -/
theorem decomp_exists (hg : 0 < g) (r : ℤ) (hr : 0 ≤ r ∧ r < 2 * g * m + 1) :
    ∃ k t, r = 2 * g * k + t ∧ -g < t ∧ t ≤ g ∧ 0 ≤ k ∧ k ≤ m ∧ (k = m → t ≤ 0) := by
  obtain ⟨lo, hi⟩ := cmod_bounds hg r
  obtain ⟨k, hk⟩ := cmod_dvd g r
  refine ⟨k, cmod g r, by linarith, lo, hi, ?_, ?_, ?_⟩
  · have : -1 < k := lt_of_two_mul hg (by nlinarith)
    omega
  · have : k < m + 1 := lt_of_two_mul hg (by nlinarith)
    omega
  · rintro rfl; linarith

lemma qm_div (hg : 0 < g) : (2 * g * m + 1 - 1) / (2 * g) = m := by
  rw [add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by positivity : (2 * g : ℤ) ≠ 0)]

/-- **`UseHint` lands in `[0, m)`.** -/
theorem useHint_range (hg : 0 < g) (hm : 1 ≤ m) (h : Bool) (r : ℤ)
    (hr : 0 ≤ r ∧ r < 2 * g * m + 1) :
    0 ≤ useHint (2 * g * m + 1) g h r ∧ useHint (2 * g * m + 1) g h r < m := by
  unfold useHint
  rw [qm_div hg]
  cases h with
  | true =>
    simp only [if_true]
    split_ifs
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨k, t, rfl, ht1, ht2, hk0, hkm, hkt⟩ := decomp_exists hg r hr
    by_cases hk : k = m
    · subst hk
      rw [(decomp_wrap hg (m := k) t ⟨ht1, ht2⟩).1]
      omega
    · rw [(decomp_normal hg k t ⟨ht1, ht2⟩ hk).1]
      omega

/-- **The hint-closeness bound** (FIPS 204 / Dilithium's hint lemma: `‖r − α·UseHint(h, r)‖∞ ≤ α + 1`,
`α = 2γ₂`, the difference taken mod± `q`). For every hint bit `h` and `r ∈ [0, q)`,
`q = 2γ₂ m + 1`: `r + u = 2γ₂ · UseHint(h, r) + q j` for some `|u| ≤ 2γ₂ + 1` and `j`. -/
theorem useHint_close (hg : 0 < g) (hm : 1 ≤ m) (h : Bool) (r : ℤ)
    (hr : 0 ≤ r ∧ r < 2 * g * m + 1) :
    ∃ u j : ℤ, |u| ≤ 2 * g + 1 ∧
      r + u = 2 * g * useHint (2 * g * m + 1) g h r + (2 * g * m + 1) * j := by
  obtain ⟨k, t, rfl, ht1, ht2, hk0, hkm, hkt⟩ := decomp_exists hg r hr
  obtain ⟨hr1, hr2⟩ := hr
  unfold useHint
  rw [qm_div hg]
  by_cases hk : k = m
  · subst hk
    obtain ⟨hh, hl⟩ := decomp_wrap hg (m := k) t ⟨ht1, ht2⟩
    rw [hh, hl]
    have ht0 := hkt rfl
    cases h with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact ⟨1 - t, 1, by rw [abs_le]; constructor <;> linarith, by ring⟩
    | true =>
      simp only [if_true, if_neg (show ¬ (t - 1 > 0) by omega)]
      have e : (0 - 1) % k = k - 1 := by
        rw [show (0 : ℤ) - 1 = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
      rw [e]
      exact ⟨-2 * g - t, 0, by rw [abs_le]; constructor <;> linarith, by ring⟩
  · obtain ⟨hh, hl⟩ := decomp_normal hg k t ⟨ht1, ht2⟩ hk
    rw [hh, hl]
    have hkm' : k ≤ m - 1 := by omega
    cases h with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact ⟨-t, 0, by rw [abs_le]; constructor <;> linarith, by ring⟩
    | true =>
      simp only [if_true]
      by_cases htp : t > 0
      · rw [if_pos htp]
        by_cases hk1 : k + 1 = m
        · have e : (k + 1) % m = 0 := by rw [hk1, Int.emod_self]
          rw [e]
          exact ⟨2 * g + 1 - t, 1, by rw [abs_le]; constructor <;> linarith,
            by rw [← hk1]; ring⟩
        · have e : (k + 1) % m = k + 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [e]
          exact ⟨2 * g - t, 0, by rw [abs_le]; constructor <;> linarith, by ring⟩
      · rw [if_neg htp]
        by_cases hk0' : k = 0
        · subst hk0'
          have ht0 : t = 0 := by
            have : 0 ≤ 2 * g * 0 + t := hr1
            omega
          subst ht0
          have e : (0 - 1) % m = m - 1 := by
            rw [show (0 : ℤ) - 1 = (m - 1) + m * (-1) by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)]
          rw [e]
          exact ⟨-2 * g - 1, -1, by rw [abs_le]; constructor <;> linarith, by ring⟩
        · have e : (k - 1) % m = k - 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [e]
          exact ⟨-2 * g - t, 0, by rw [abs_le]; constructor <;> linarith, by ring⟩

end General

end LeanGames.Alg
