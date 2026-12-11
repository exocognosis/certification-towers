import CertTowers.MinEntropy

/-!
# Lemma `lem:shift`: HighBits correctness (FIPS 204 `Decompose`, `HighBits`, `MakeHint`, `UseHint`)

`CertTowers.MinEntropy` defines FIPS 204 `HighBits` (Algorithm 37 via `Decompose`, Algorithm 36,
with the wrap-around case `r − r₀ = q − 1`). Here `lowBits` is `Decompose`'s second output
(`r₀ − 1` in the wrap-around case), and `makeHint`, `useHint` are FIPS 204 Algorithms 39–40.
Coefficients are integers in `[0, q)`; vector statements are coefficient-wise.

General `γ₂ > 0` and `q = 2γ₂ m + 1`, `m ≥ 1` (FIPS 204: `2γ₂ ∣ q − 1`), every `β`:

* `highBits_shift`: if `|s| ≤ β` and `|LowBits(r)| < γ₂ − β`, then
  `HighBits(r + s mod q) = HighBits(r)`. With `r = w − c s₂` and `s = c s₂` this is
  `HighBits(w − c s₂) = HighBits(w)` under FIPS 204's low-bits check (`lem:shift`, second claim).
* `useHint_makeHint`: if `|z| ≤ γ₂`, then `UseHint(MakeHint(z, r), r) = HighBits(r + z mod q)`.
* `verify_recovers`: if `|u| ≤ β` (`u` a coefficient of `c s₂`), `|v| < γ₂` (`v` of `c t₀`, FIPS 204's
  check `‖c t₀‖∞ < γ₂`) and the low-bits check passes on `w − u`, then `HighBits(w − u) = HighBits(w)`
  and the verifier's `UseHint(h, w − u + v)` with the signer's `h = MakeHint(−v, w − u + v)` equals
  `HighBits(w)`.
* `*_mldsa65`, `*_mldsa44`: the instances `q = 8380417`, `γ₂ = 261888` (`m = 16`, ML-DSA-65/87) and
  `γ₂ = 95232` (`m = 44`, ML-DSA-44).

Not modelled: that `Az − c t₁ 2^d = w − c s₂ + c t₀` in `R_q` (`shift_identity` plus
`t = t₁ 2^d + t₀`), and the byte encodings.
-/

namespace CertTowers.AlgHighBits

open CertTowers.MinEntropy

/-- FIPS 204 `LowBits`: the second output `r₀` of `Decompose` (`r₀ − 1` in the wrap-around case). -/
def lowBits (q γ₂ r : ℤ) : ℤ :=
  if r - cmod γ₂ r = q - 1 then cmod γ₂ r - 1 else cmod γ₂ r

/-- FIPS 204 `MakeHint(z, r)` (Algorithm 39): whether adding `z` changes the high bits. -/
def makeHint (q γ₂ z r : ℤ) : Bool := decide (highBits q γ₂ r ≠ highBits q γ₂ ((r + z) % q))

/-- FIPS 204 `UseHint(h, r)` (Algorithm 40), `m = (q − 1)/(2γ₂)`. -/
def useHint (q γ₂ : ℤ) (h : Bool) (r : ℤ) : ℤ :=
  if h then
    (if lowBits q γ₂ r > 0 then (highBits q γ₂ r + 1) % ((q - 1) / (2 * γ₂))
      else (highBits q γ₂ r - 1) % ((q - 1) / (2 * γ₂)))
  else highBits q γ₂ r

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
    highBits (2 * g * m + 1) g (2 * g * k + t) = k ∧ lowBits (2 * g * m + 1) g (2 * g * k + t) = t := by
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

/-- `x mod q = x − q c` for `x ∈ [q c, q c + q)`. -/
theorem emod_shift (x q c : ℤ) (h1 : q * c ≤ x) (h2 : x < q * c + q) : x % q = x - q * c := by
  have e := Int.add_mul_emod_self_left (x - q * c) q c
  rw [sub_add_cancel] at e
  rw [e]
  exact Int.emod_eq_of_lt (by linarith) (by linarith)

/-- **`lem:shift`, HighBits correctness.** For `q = 2γ₂ m + 1`, `r ∈ [0, q)`, `|s| ≤ β` and
`|LowBits(r)| < γ₂ − β`: `HighBits(r + s mod q) = HighBits(r)`. -/
theorem highBits_shift (hg : 0 < g) (hm : 1 ≤ m) (β r s : ℤ) (hr : 0 ≤ r ∧ r < 2 * g * m + 1)
    (hs : |s| ≤ β) (hlow : |lowBits (2 * g * m + 1) g r| < g - β) :
    highBits (2 * g * m + 1) g ((r + s) % (2 * g * m + 1)) = highBits (2 * g * m + 1) g r := by
  rw [abs_le] at hs
  rw [abs_lt] at hlow
  have hgm : 2 * g ≤ 2 * g * m := by nlinarith
  obtain ⟨k, t, rfl, ht1, ht2, hk0, hkm, hkt⟩ := decomp_exists hg r hr
  obtain ⟨hr1, hr2⟩ := hr
  by_cases hk : k = m
  · subst hk
    obtain ⟨hh, hl⟩ := decomp_wrap hg (m := k) t ⟨ht1, ht2⟩
    rw [hl] at hlow
    rw [hh]
    by_cases hts : t + s ≤ 0
    · rw [emod_shift _ _ 0 (by linarith) (by linarith), mul_zero, sub_zero, add_assoc]
      exact (decomp_wrap hg (t + s) ⟨by linarith, by linarith⟩).1
    · rw [emod_shift _ _ 1 (by linarith) (by linarith)]
      have e : 2 * g * k + t + s - (2 * g * k + 1) * 1 = 2 * g * 0 + (t + s - 1) := by ring
      rw [e]
      exact (decomp_normal hg 0 (t + s - 1) ⟨by linarith, by linarith⟩ (by omega)).1
  · obtain ⟨hh, hl⟩ := decomp_normal hg k t ⟨ht1, ht2⟩ hk
    rw [hl] at hlow
    rw [hh]
    have hkm' : k ≤ m - 1 := by omega
    have hgk : 2 * g * k ≤ 2 * g * m - 2 * g := by nlinarith
    by_cases hneg : 2 * g * k + t + s < 0
    · have hk0' : k < 0 + 1 := lt_of_two_mul hg (by linarith)
      have hk00 : k = 0 := by omega
      subst hk00
      rw [emod_shift _ _ (-1) (by linarith) (by linarith)]
      have e : 2 * g * 0 + t + s - (2 * g * m + 1) * -1 = 2 * g * m + (t + s + 1) := by ring
      rw [e]
      exact (decomp_wrap hg (t + s + 1) ⟨by linarith, by linarith⟩).1
    · rw [emod_shift _ _ 0 (by linarith) (by linarith), mul_zero, sub_zero, add_assoc]
      exact (decomp_normal hg k (t + s) ⟨by linarith, by linarith⟩ hk).1

/-- **`UseHint(MakeHint(z, r), r) = HighBits(r + z mod q)`** for `|z| ≤ γ₂` (FIPS 204's hint
correctness), with `q = 2γ₂ m + 1`. -/
theorem useHint_makeHint (hg : 0 < g) (hm : 1 ≤ m) (r z : ℤ) (hr : 0 ≤ r ∧ r < 2 * g * m + 1)
    (hz : |z| ≤ g) :
    useHint (2 * g * m + 1) g (makeHint (2 * g * m + 1) g z r) r =
      highBits (2 * g * m + 1) g ((r + z) % (2 * g * m + 1)) := by
  rw [abs_le] at hz
  have hM : (2 * g * m + 1 - 1) / (2 * g) = m := by
    rw [add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by positivity : (2 * g : ℤ) ≠ 0)]
  have hgm : 2 * g ≤ 2 * g * m := by nlinarith
  unfold useHint makeHint
  by_cases hch : highBits (2 * g * m + 1) g r ≠ highBits (2 * g * m + 1) g ((r + z) % (2 * g * m + 1))
  swap
  · rw [decide_eq_false hch, if_neg (by simp)]; exact not_not.1 hch
  rw [decide_eq_true hch, if_pos rfl, hM]
  obtain ⟨k, t, rfl, ht1, ht2, hk0, hkm, hkt⟩ := decomp_exists hg r hr
  obtain ⟨hr1, hr2⟩ := hr
  by_cases hk : k = m
  · -- wrap-around: `HighBits = 0`, `LowBits = t − 1 ≤ −1`
    subst hk
    obtain ⟨hh, hl⟩ := decomp_wrap hg (m := k) t ⟨ht1, ht2⟩
    rw [hh] at hch ⊢
    rw [hl, if_neg (not_lt.mpr (by linarith))]
    have hk1 : ((0 : ℤ) - 1) % k = k - 1 := by
      rw [emod_shift _ _ (-1) (by linarith) (by linarith)]; ring
    rw [hk1]
    by_cases h1 : t + z ≤ -g
    · rw [emod_shift _ _ 0 (by linarith) (by linarith), mul_zero, sub_zero]
      have e : 2 * g * k + t + z = 2 * g * (k - 1) + (t + z + 2 * g) := by ring
      rw [e, (decomp_normal hg (k - 1) (t + z + 2 * g) ⟨by linarith, by linarith⟩ (by omega)).1]
    · exfalso; apply hch
      by_cases h2 : t + z ≤ 0
      · rw [emod_shift _ _ 0 (by linarith) (by linarith), mul_zero, sub_zero, add_assoc,
          (decomp_wrap hg (t + z) ⟨by linarith, by linarith⟩).1]
      · rw [emod_shift _ _ 1 (by linarith) (by linarith)]
        have e : 2 * g * k + t + z - (2 * g * k + 1) * 1 = 2 * g * 0 + (t + z - 1) := by ring
        rw [e, (decomp_normal hg 0 (t + z - 1) ⟨by linarith, by linarith⟩ (by omega)).1]
  · obtain ⟨hh, hl⟩ := decomp_normal hg k t ⟨ht1, ht2⟩ hk
    rw [hh] at hch ⊢
    rw [hl]
    have hkm' : k ≤ m - 1 := by omega
    have hgk : 2 * g * k ≤ 2 * g * m - 2 * g := by nlinarith
    -- the unchanged cases contradict `hch`
    have stay : -g < t + z → t + z ≤ g →
        highBits (2 * g * m + 1) g ((2 * g * k + t + z) % (2 * g * m + 1)) = k := by
      intro a1 a2
      by_cases hneg : 2 * g * k + t + z < 0
      · have hk0' : k < 0 + 1 := lt_of_two_mul hg (by linarith)
        have hk00 : k = 0 := by omega
        subst hk00
        rw [emod_shift _ _ (-1) (by linarith) (by linarith)]
        have e : 2 * g * 0 + t + z - (2 * g * m + 1) * -1 = 2 * g * m + (t + z + 1) := by ring
        rw [e]
        exact (decomp_wrap hg (t + z + 1) ⟨by linarith, by linarith⟩).1
      · rw [emod_shift _ _ 0 (by linarith) (by linarith), mul_zero, sub_zero, add_assoc]
        exact (decomp_normal hg k (t + z) ⟨a1, a2⟩ hk).1
    by_cases htp : t > 0
    · rw [if_pos htp]
      by_cases hup : t + z ≤ g
      · exact absurd (stay (by linarith) hup).symm hch
      · by_cases hkl : k + 1 = m
        · rw [emod_shift (2 * g * k + t + z) (2 * g * m + 1) 0 (by linarith) (by linarith), mul_zero, sub_zero]
          have e : 2 * g * k + t + z = 2 * g * m + (t + z - 2 * g) := by rw [← hkl]; ring
          rw [e, (decomp_wrap hg (t + z - 2 * g) ⟨by linarith, by linarith⟩).1, hkl,
            Int.emod_self]
        · rw [emod_shift (2 * g * k + t + z) (2 * g * m + 1) 0 (by linarith) (by linarith), mul_zero, sub_zero]
          have e : 2 * g * k + t + z = 2 * g * (k + 1) + (t + z - 2 * g) := by ring
          rw [e, (decomp_normal hg (k + 1) (t + z - 2 * g) ⟨by linarith, by linarith⟩ hkl).1,
            Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [if_neg htp]
      by_cases hdn : -g < t + z
      · exact absurd (stay hdn (by linarith)).symm hch
      · by_cases hk0z : k = 0
        · -- `r = t = 0` and `z ≤ −γ₂`: lands in the wrap-around bucket, unchanged
          exfalso; subst hk0z
          have ht0 : t = 0 := by linarith
          subst ht0
          apply hch
          rw [emod_shift _ _ (-1) (by linarith) (by linarith)]
          have e : 2 * g * 0 + 0 + z - (2 * g * m + 1) * -1 = 2 * g * m + (z + 1) := by ring
          rw [e, (decomp_wrap hg (z + 1) ⟨by linarith, by linarith⟩).1]
        · have hk1 : 1 ≤ k := by omega
          have hgk1 : 2 * g ≤ 2 * g * k := by nlinarith
          rw [emod_shift (2 * g * k + t + z) (2 * g * m + 1) 0 (by linarith) (by linarith), mul_zero, sub_zero]
          have e : 2 * g * k + t + z = 2 * g * (k - 1) + (t + z + 2 * g) := by ring
          rw [e, (decomp_normal hg (k - 1) (t + z + 2 * g) ⟨by linarith, by linarith⟩ (by omega)).1,
            Int.emod_eq_of_lt (by omega) (by omega)]

/-- **`lem:shift` and verification, the chain.** For `w ∈ [0, q)`, `|u| ≤ β`, `|v| < γ₂` and
`|LowBits(w − u)| < γ₂ − β`: `HighBits(w − u) = HighBits(w)`, and
`UseHint(MakeHint(−v, w − u + v), w − u + v) = HighBits(w)`. -/
theorem verify_recovers (hg : 0 < g) (hm : 1 ≤ m) (β w u v : ℤ)
    (hw : 0 ≤ w ∧ w < 2 * g * m + 1) (hu : |u| ≤ β) (hv : |v| < g)
    (hlow : |lowBits (2 * g * m + 1) g ((w - u) % (2 * g * m + 1))| < g - β) :
    highBits (2 * g * m + 1) g ((w - u) % (2 * g * m + 1)) = highBits (2 * g * m + 1) g w ∧
      useHint (2 * g * m + 1) g (makeHint (2 * g * m + 1) g (-v) ((w - u + v) % (2 * g * m + 1)))
        ((w - u + v) % (2 * g * m + 1)) = highBits (2 * g * m + 1) g w := by
  have hq : (0 : ℤ) < 2 * g * m + 1 := by nlinarith
  have hq0 : (2 * g * m + 1 : ℤ) ≠ 0 := hq.ne'
  have r1 : 0 ≤ (w - u) % (2 * g * m + 1) ∧ (w - u) % (2 * g * m + 1) < 2 * g * m + 1 :=
    ⟨Int.emod_nonneg _ hq0, Int.emod_lt_of_pos _ hq⟩
  have r2 : 0 ≤ (w - u + v) % (2 * g * m + 1) ∧ (w - u + v) % (2 * g * m + 1) < 2 * g * m + 1 :=
    ⟨Int.emod_nonneg _ hq0, Int.emod_lt_of_pos _ hq⟩
  have h1 := highBits_shift hg hm β _ u r1 hu hlow
  have e1 : ((w - u) % (2 * g * m + 1) + u) % (2 * g * m + 1) = w := by
    rw [Int.emod_add_emod, sub_add_cancel]; exact Int.emod_eq_of_lt hw.1 hw.2
  rw [e1] at h1
  refine ⟨h1.symm, ?_⟩
  have h2 := useHint_makeHint hg hm _ (-v) r2 (by rw [abs_neg]; exact le_of_lt hv)
  have e2 : ((w - u + v) % (2 * g * m + 1) + -v) % (2 * g * m + 1) = (w - u) % (2 * g * m + 1) := by
    rw [Int.emod_add_emod]; congr 1; ring
  rw [h2, e2, ← h1]

end General

/-- The coefficient-wise form of `highBits_shift` on vectors (`lem:shift`). -/
theorem highBits_shift_vec {g m : ℤ} (hg : 0 < g) (hm : 1 ≤ m) {n : ℕ} (β : ℤ) (r s : Fin n → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 2 * g * m + 1) (hs : ∀ i, |s i| ≤ β)
    (hlow : ∀ i, |lowBits (2 * g * m + 1) g (r i)| < g - β) :
    (fun i => highBits (2 * g * m + 1) g ((r i + s i) % (2 * g * m + 1))) =
      fun i => highBits (2 * g * m + 1) g (r i) :=
  funext fun i => highBits_shift hg hm β (r i) (s i) (hr i) (hs i) (hlow i)

/-! ## Instances: `q = 8380417` -/

theorem q_65 : (8380417 : ℤ) = 2 * 261888 * 16 + 1 := by norm_num
theorem q_44 : (8380417 : ℤ) = 2 * 95232 * 44 + 1 := by norm_num

/-- **`lem:shift` at ML-DSA-65/87** (`γ₂ = 261888`): the chain of `verify_recovers`. -/
theorem verify_recovers_mldsa65 (β w u v : ℤ) (hw : 0 ≤ w ∧ w < 8380417) (hu : |u| ≤ β)
    (hv : |v| < 261888) (hlow : |lowBits 8380417 261888 ((w - u) % 8380417)| < 261888 - β) :
    highBits 8380417 261888 ((w - u) % 8380417) = highBits 8380417 261888 w ∧
      useHint 8380417 261888 (makeHint 8380417 261888 (-v) ((w - u + v) % 8380417))
        ((w - u + v) % 8380417) = highBits 8380417 261888 w := by
  rw [q_65] at hw hlow ⊢
  exact verify_recovers (by norm_num) (by norm_num) β w u v hw hu hv hlow

/-- **`lem:shift` at ML-DSA-44** (`γ₂ = 95232`): the chain of `verify_recovers`. -/
theorem verify_recovers_mldsa44 (β w u v : ℤ) (hw : 0 ≤ w ∧ w < 8380417) (hu : |u| ≤ β)
    (hv : |v| < 95232) (hlow : |lowBits 8380417 95232 ((w - u) % 8380417)| < 95232 - β) :
    highBits 8380417 95232 ((w - u) % 8380417) = highBits 8380417 95232 w ∧
      useHint 8380417 95232 (makeHint 8380417 95232 (-v) ((w - u + v) % 8380417))
        ((w - u + v) % 8380417) = highBits 8380417 95232 w := by
  rw [q_44] at hw hlow ⊢
  exact verify_recovers (by norm_num) (by norm_num) β w u v hw hu hv hlow

end CertTowers.AlgHighBits
