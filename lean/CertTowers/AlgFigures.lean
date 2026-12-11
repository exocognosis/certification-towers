import CertTowers.Params
import CertTowers.Storage

/-!
# The `κ_max = 512`, cap-miss, `j = 43` and retention figures, in exact arithmetic

Figures of `sec-minent.tex` (`sec:rej`), `sec-keysetup.tex` (`prop:deadline`), `paper.tex`
(`sec:storage`, `app:numbers`) that `scripts/paper_numbers.py` / `new_results.py` /
`deadline_abort.py` print in floating point. Each printed decimal exponent `2^{x}` (one decimal) is
checked as `2^{x − 0.05} ≤ value ≤ 2^{x + 0.05}`, by raising both sides to the 20th power and
comparing integers in the kernel (`decide +kernel`, GMP-accelerated `Nat`).

* `bot_measured_512`: `(1 − 66/390)^512 ∈ [2^{−136.95}, 2^{−136.85}]` (`2^{-136.9}`, `2^{-137}`).
* `bot_heuristic_512`: `(1 − P_acc)^512 ∈ [2^{−161.25}, 2^{−161.15}]` (`2^{-161.2}`, `2^{-161}`), for
  the heuristic `P_acc = P_z · exp(−256·6·196/γ₂)` with `P_z` exact.
* `capmiss_default`, `capmiss_default_low`, `wilson_lower_acc`: the cap of 40 misses with
  probability `2^{-10.7}` at `66/390`, and `2^{-8.4}` at the Wilson lower bound.
* `wilson_upper_abort`, `deadline_abort_j43`, `deadline_abort_j42_fails`: `j = 43`, `κ_max ≥ 344`.
* `retention_*`, `daily_tenK`: `\WGBHundred`, `\WGBOneEighty`, `\WGBTenK` and the 0.48 TB/day.
-/

namespace CertTowers.AlgFigures

open Real CertTowers.Params

/-! ## `κ_max = 512`: probability of `⊥` per signature (`sec:rej`, `app:numbers`) -/

set_option exponentiation.threshold 20000 in
theorem core_meas_lo : 65 ^ (20 * 512) ≤ 2 ^ 2739 * 54 ^ (20 * 512) := by decide +kernel
set_option exponentiation.threshold 20000 in
theorem core_meas_hi : 2 ^ 2737 * 54 ^ (20 * 512) ≤ 65 ^ (20 * 512) := by decide +kernel

/-- Helper, lower side: `2^{−m/20} ≤ (a/b)^e` from `b^{20e} ≤ 2^m a^{20e}`. -/
theorem rpow20_lo (a b e : ℕ) (hb : 0 < b) (m : ℕ) (h : b ^ (20 * e) ≤ 2 ^ m * a ^ (20 * e)) :
    (2 : ℝ) ^ (-(m : ℝ) / 20) ≤ ((a : ℝ) / b) ^ e := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : (0 : ℝ) ≤ ((a : ℝ) / b) ^ e := by positivity
  have hbp : (0 : ℝ) < (b : ℝ) ^ (e * 20) := by positivity
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have ex : (-(m : ℝ) / 20) = (((-(m : ℤ)) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := by push_cast; ring
  rw [ex, two_rpow_le_iff hx _ (by norm_num), zpow_neg, zpow_natCast, ← pow_mul, div_pow,
    inv_eq_one_div, div_le_div_iff₀ h2 hbp]
  have h' : ((b ^ (20 * e) : ℕ) : ℝ) ≤ ((2 ^ m * a ^ (20 * e) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [mul_comm 20 e] at h'
  linarith

/-- Helper, upper side: `(a/b)^e ≤ 2^{−m/20}` from `2^m a^{20e} ≤ b^{20e}`. -/
theorem rpow20_hi (a b e : ℕ) (hb : 0 < b) (m : ℕ) (h : 2 ^ m * a ^ (20 * e) ≤ b ^ (20 * e)) :
    ((a : ℝ) / b) ^ e ≤ (2 : ℝ) ^ (-(m : ℝ) / 20) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : (0 : ℝ) ≤ ((a : ℝ) / b) ^ e := by positivity
  have hbp : (0 : ℝ) < (b : ℝ) ^ (e * 20) := by positivity
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have ex : (-(m : ℝ) / 20) = (((-(m : ℤ)) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := by push_cast; ring
  rw [ex, le_two_rpow_iff hx _ (by norm_num), zpow_neg, zpow_natCast, ← pow_mul, div_pow,
    inv_eq_one_div, div_le_div_iff₀ hbp h2]
  have h' : ((2 ^ m * a ^ (20 * e) : ℕ) : ℝ) ≤ ((b ^ (20 * e) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [mul_comm 20 e] at h'
  linarith

/-- **`κ_max = 512` at the measured acceptance `66/390` (`sec:rej`, `app:numbers`): an honest
committee outputs `⊥` with probability `(1 − 66/390)^{512} ∈ [2^{−136.95}, 2^{−136.85}]`**, which is
the printed `2^{-136.9}` and the `2^{-137}` of `sec:rej`. -/
theorem bot_measured_512 :
    (2 : ℝ) ^ (-2739 / 20 : ℝ) ≤ (1 - 66 / 390 : ℝ) ^ 512 ∧
      (1 - 66 / 390 : ℝ) ^ 512 ≤ (2 : ℝ) ^ (-2737 / 20 : ℝ) := by
  have e : (1 - 66 / 390 : ℝ) = ((54 : ℕ) : ℝ) / ((65 : ℕ) : ℝ) := by norm_num
  rw [e]
  have lo := rpow20_lo 54 65 512 (by norm_num) 2739 core_meas_lo
  have hi := rpow20_hi 54 65 512 (by norm_num) 2737 core_meas_hi
  simp only [Nat.cast_ofNat] at lo hi
  exact ⟨lo, hi⟩

/-! ### The heuristic acceptance `P_acc = P_z · exp(−256 k β / γ₂)` -/

/-- The low-bits factor `P_low = exp(−256·6·196/261888) = exp(−392/341)` (`\PLow`). -/
noncomputable def pLow : ℝ := Real.exp (-(256 * 6 * 196 / 261888))

/-- The heuristic acceptance `P_acc = P_z · P_low` (`\PAcc`). -/
noncomputable def pAcc : ℝ := pz * pLow

set_option exponentiation.threshold 20000 in
theorem core_pz_le6 : 1048183 ^ 1280 * 1000000 ≤ 618891 * 1048576 ^ 1280 := by decide +kernel
set_option exponentiation.threshold 20000 in
theorem core_pz_ge6 : 618890 * 1048576 ^ 1280 ≤ 1048183 ^ 1280 * 1000000 := by decide +kernel

theorem pz_bounds6 : (0.618890 : ℝ) ≤ pz ∧ pz ≤ 0.618891 := by
  have e : pz = (1048183 : ℝ) ^ 1280 / 1048576 ^ 1280 := by
    unfold pz; rw [← div_pow]; norm_num
  have h1 : ((1048183 ^ 1280 * 1000000 : ℕ) : ℝ) ≤ ((618891 * 1048576 ^ 1280 : ℕ) : ℝ) :=
    Nat.cast_le.mpr core_pz_le6
  have h2 : ((618890 * 1048576 ^ 1280 : ℕ) : ℝ) ≤ ((1048183 ^ 1280 * 1000000 : ℕ) : ℝ) :=
    Nat.cast_le.mpr core_pz_ge6
  push_cast at h1 h2
  rw [e]
  generalize (1048183 : ℝ) ^ 1280 = X at *
  generalize hY : (1048576 : ℝ) ^ 1280 = Y at *
  have hYp : 0 < Y := by rw [← hY]; positivity
  constructor
  · rw [le_div_iff₀ hYp]; linarith
  · rw [div_le_iff₀ hYp]; linarith

/-- `0.3167759 ≤ exp(−392/341) ≤ 0.3167762`, from the degree-7 Taylor bound at `−98/341` and
`exp(4x) = exp(x)^4`. -/
theorem pLow_bounds : (0.3167759 : ℝ) ≤ pLow ∧ pLow ≤ 0.3167762 := by
  have hx : |(-(98 / 341) : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have hb := Real.exp_bound hx (n := 8) (by norm_num)
  have hS : (∑ m ∈ Finset.range 8, (-(98 / 341) : ℝ) ^ m / (m.factorial : ℝ)) =
      402224711090205911 / 536143015838069981 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hE : |(-(98 / 341) : ℝ)| ^ 8 * ((Nat.succ 8 : ℕ) / ((Nat.factorial 8 : ℕ) * (8 : ℕ)) : ℝ)
      ≤ 1 / 10 ^ 8 := by
    rw [abs_of_neg (by norm_num)]; simp only [Nat.factorial]; norm_num
  rw [hS] at hb
  have hb' := le_trans hb hE
  rw [abs_le] at hb'
  obtain ⟨hb1, hb2⟩ := hb'
  have e : pLow = Real.exp (-(98 / 341)) ^ 4 := by
    unfold pLow; rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have hE0 : 0 ≤ Real.exp (-(98 / 341)) := (Real.exp_pos _).le
  have c1 : (0.750219 : ℝ) ≤ 402224711090205911 / 536143015838069981 - 1 / 10 ^ 8 := by norm_num
  have c2 : (402224711090205911 / 536143015838069981 + 1 / 10 ^ 8 : ℝ) ≤ 0.7502191 := by norm_num
  have l1 : (0.750219 : ℝ) ≤ Real.exp (-(98 / 341)) := by linarith
  have l2 : Real.exp (-(98 / 341)) ≤ (0.7502191 : ℝ) := by linarith
  constructor
  · calc (0.3167759 : ℝ) ≤ (0.750219 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp (-(98 / 341)) ^ 4 := pow_le_pow_left₀ (by norm_num) l1 4
  · calc Real.exp (-(98 / 341)) ^ 4 ≤ (0.7502191 : ℝ) ^ 4 := pow_le_pow_left₀ hE0 l2 4
      _ ≤ 0.3167762 := by norm_num

theorem pAcc_bounds : (0.19604 : ℝ) ≤ pAcc ∧ pAcc ≤ 0.19606 := by
  obtain ⟨a1, a2⟩ := pz_bounds6
  obtain ⟨b1, b2⟩ := pLow_bounds
  unfold pAcc
  constructor
  · calc (0.19604 : ℝ) ≤ 0.618890 * 0.3167759 := by norm_num
      _ ≤ pz * pLow := mul_le_mul a1 b1 (by norm_num) (by linarith)
  · calc pz * pLow ≤ 0.618891 * 0.3167762 := mul_le_mul a2 b2 (by linarith) (by norm_num)
      _ ≤ 0.19606 := by norm_num

set_option exponentiation.threshold 20000 in
theorem core_heur_lo : 50000 ^ (20 * 512) ≤ 2 ^ 3225 * 40197 ^ (20 * 512) := by decide +kernel
set_option exponentiation.threshold 20000 in
theorem core_heur_hi : 2 ^ 3223 * 20099 ^ (20 * 512) ≤ 25000 ^ (20 * 512) := by decide +kernel

/-- **`κ_max = 512` at the heuristic acceptance (`sec:rej`, `app:numbers`):
`(1 − P_acc)^{512} ∈ [2^{−161.25}, 2^{−161.15}]`** for `P_acc = P_z · exp(−256·6·196/γ₂)` with the exact
`P_z`; the printed `2^{-161.2}` and the `2^{-161}` of `sec:rej`. -/
theorem bot_heuristic_512 :
    (2 : ℝ) ^ (-3225 / 20 : ℝ) ≤ (1 - pAcc) ^ 512 ∧
      (1 - pAcc) ^ 512 ≤ (2 : ℝ) ^ (-3223 / 20 : ℝ) := by
  obtain ⟨h1, h2⟩ := pAcc_bounds
  have lo := rpow20_lo 40197 50000 512 (by norm_num) 3225 core_heur_lo
  have hi := rpow20_hi 20099 25000 512 (by norm_num) 3223 core_heur_hi
  simp only [Nat.cast_ofNat] at lo hi
  constructor
  · refine le_trans lo (pow_le_pow_left₀ (by norm_num) (by linarith) 512)
  · exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 512) hi

/-- `512 · 2^{55} = 2^{64}`: the budget `A_all ≤ 2^{64}` covers `Q_S ≤ 2^{55}` signatures at
`κ_max = 512` (`sec:rej`); `512 = 8 · 64` attempts in batches of `S = 8` waste none (`cor:batch`). -/
theorem budget_512 : 512 * 2 ^ 55 = 2 ^ 64 ∧ 512 % 8 = 0 := by norm_num

/-! ## The cap-miss figures (`prop:deadline`, `sec-keysetup.tex`) -/

set_option exponentiation.threshold 20000 in
theorem core_cap_lo : 65 ^ (20 * 40) ≤ 2 ^ 215 * 54 ^ (20 * 40) := by decide +kernel
set_option exponentiation.threshold 20000 in
theorem core_cap_hi : 2 ^ 213 * 54 ^ (20 * 40) ≤ 65 ^ (20 * 40) := by decide +kernel

/-- **`\CapMissDefault = −10.7`**: the coordinator's default cap of 40 misses with probability
`(1 − 66/390)^{40} ∈ [2^{−10.75}, 2^{−10.65}]` at the measured rate. -/
theorem capmiss_default :
    (2 : ℝ) ^ (-215 / 20 : ℝ) ≤ (1 - 66 / 390 : ℝ) ^ 40 ∧
      (1 - 66 / 390 : ℝ) ^ 40 ≤ (2 : ℝ) ^ (-213 / 20 : ℝ) := by
  have e : (1 - 66 / 390 : ℝ) = ((54 : ℕ) : ℝ) / ((65 : ℕ) : ℝ) := by norm_num
  rw [e]
  have lo := rpow20_lo 54 65 40 (by norm_num) 215 core_cap_lo
  have hi := rpow20_hi 54 65 40 (by norm_num) 213 core_cap_hi
  simp only [Nat.cast_ofNat] at lo hi
  exact ⟨lo, hi⟩

/-- The 95% Wilson interval `(p + z²/2n ∓ z √(p(1−p)/n + z²/4n²)) / (1 + z²/n)` of
`paper_numbers.py` / `deadline_abort.py`, `z = 1.96`. -/
noncomputable def wilsonLower (k n : ℝ) : ℝ :=
  (k / n + 1.96 ^ 2 / (2 * n) - 1.96 * Real.sqrt (k / n * (1 - k / n) / n + 1.96 ^ 2 / (4 * n ^ 2)))
    / (1 + 1.96 ^ 2 / n)

noncomputable def wilsonUpper (k n : ℝ) : ℝ :=
  (k / n + 1.96 ^ 2 / (2 * n) + 1.96 * Real.sqrt (k / n * (1 - k / n) / n + 1.96 ^ 2 / (4 * n ^ 2)))
    / (1 + 1.96 ^ 2 / n)

/-- `lo ≤ √v ≤ hi` from `lo² ≤ v ≤ hi²`. -/
theorem sqrt_between {v lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi) (h1 : lo ^ 2 ≤ v)
    (h2 : v ≤ hi ^ 2) : lo ≤ Real.sqrt v ∧ Real.sqrt v ≤ hi := by
  constructor
  · have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hlo0] at this
  · have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq hhi0] at this

/-- **`\AccLow = 0.135`**: the Wilson lower bound on `66/390` lies in `[0.1352, 0.1353]`. -/
theorem wilson_lower_acc : (0.1352 : ℝ) ≤ wilsonLower 66 390 ∧ wilsonLower 66 390 ≤ 0.1353 := by
  have hs := sqrt_between (v := (66 / 390 : ℝ) * (1 - 66 / 390) / 390 + 1.96 ^ 2 / (4 * 390 ^ 2))
    (lo := 0.019152) (hi := 0.019153) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold wilsonLower
  obtain ⟨s1, s2⟩ := hs
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

set_option exponentiation.threshold 20000 in
theorem core_capl_lo : 10000 ^ (20 * 40) ≤ 2 ^ 169 * 8647 ^ (20 * 40) := by decide +kernel
set_option exponentiation.threshold 20000 in
theorem core_capl_hi : 2 ^ 167 * 173 ^ (20 * 40) ≤ 200 ^ (20 * 40) := by decide +kernel

/-- **`\CapMissDefaultLow = −8.4`**: for every acceptance `p` in `[0.135, 0.1353]` (which contains
the Wilson lower bound, `wilson_lower_acc`), the cap of 40 misses with probability
`(1 − p)^{40} ∈ [2^{−8.45}, 2^{−8.35}]`. -/
theorem capmiss_default_low (p : ℝ) (hp1 : 0.135 ≤ p) (hp2 : p ≤ 0.1353) :
    (2 : ℝ) ^ (-169 / 20 : ℝ) ≤ (1 - p) ^ 40 ∧
      (1 - p) ^ 40 ≤ (2 : ℝ) ^ (-167 / 20 : ℝ) := by
  have lo := rpow20_lo 8647 10000 40 (by norm_num) 169 core_capl_lo
  have hi := rpow20_hi 173 200 40 (by norm_num) 167 core_capl_hi
  simp only [Nat.cast_ofNat] at lo hi
  constructor
  · exact le_trans lo (pow_le_pow_left₀ (by norm_num) (by linarith) 40)
  · exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 40) hi

/-- **`\CapMissDefaultLow` at the exact Wilson lower bound**:
`(1 − wilsonLower 66 390)^{40} ∈ [2^{−8.45}, 2^{−8.35}]`. -/
theorem capmiss_default_low_wilson :
    (2 : ℝ) ^ (-169 / 20 : ℝ) ≤ (1 - wilsonLower 66 390) ^ 40 ∧
      (1 - wilsonLower 66 390) ^ 40 ≤ (2 : ℝ) ^ (-167 / 20 : ℝ) := by
  obtain ⟨h1, h2⟩ := wilson_lower_acc
  exact capmiss_default_low _ (by linarith) h2

/-! ## `j = 43` (`prop:deadline` with aborts at the Wilson upper bound of gate4's `21/51`) -/

/-- **The Wilson upper bound on `21/51` is in `[0.548, 0.5484]`** (printed `0.548`). -/
theorem wilson_upper_abort : (0.548 : ℝ) ≤ wilsonUpper 21 51 ∧ wilsonUpper 21 51 ≤ 0.5484 := by
  have hs := sqrt_between (v := (21 / 51 : ℝ) * (1 - 21 / 51) / 51 + 1.96 ^ 2 / (4 * 51 ^ 2))
    (lo := 0.071544) (hi := 0.071545) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold wilsonUpper
  obtain ⟨s1, s2⟩ := hs
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

set_option exponentiation.threshold 2000 in
/-- **`prop:deadline` with aborts at `a ≤ 0.5484` (above the Wilson upper bound on `21/51`):
`j = 43`, `κ_max ≥ 8·43 = 344 < 512`**, second term included, for `β ≤ 173/200`. -/
theorem deadline_abort_j43 (a β ε : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 0.5484) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 173 / 200) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 1281) :
    7 * ((a + (1 - a) * β ^ 8) ^ 43 + ε / (1 - β) ^ 3) ≤ 1 / 2 ^ 20 ∧ 8 * 43 = 344 ∧ 344 < 512 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hx : β ^ 8 ≤ (173 / 200 : ℝ) ^ 8 := pow_le_pow_left₀ hβ0 hβ _
  have hm := abort_mono ha ha' (by norm_num) (by positivity) hx (by norm_num)
  have h1 : (a + (1 - a) * β ^ 8) ^ 43 ≤ (0.5484 + (1 - 0.5484) * (173 / 200 : ℝ) ^ 8) ^ 43 :=
    pow_le_pow_left₀ (by nlinarith [pow_nonneg hβ0 8, pow_le_one₀ hβ0 (by linarith : β ≤ 1) (n := 8)]) hm _
  have h2 := deadline_second_term hβ hε0 hε
  calc 7 * ((a + (1 - a) * β ^ 8) ^ 43 + ε / (1 - β) ^ 3)
      ≤ 7 * ((0.5484 + (1 - 0.5484) * (173 / 200 : ℝ) ^ 8) ^ 43 + (1 / 2 ^ 1281) / (27 / 200) ^ 3) := by
        gcongr
    _ ≤ 1 / 2 ^ 20 := by norm_num

set_option exponentiation.threshold 2000 in
/-- At `a = 0.548` (`≤` the Wilson upper bound, `wilson_upper_abort`) and `β = 173/200`, `j = 42`
misses `2^{-20}`, so `j = 43` is the least over `a ∈ [0.548, 0.5484]`. -/
theorem deadline_abort_j42_fails (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ^ 20 < 7 * ((0.548 + (1 - 0.548) * (173 / 200 : ℝ) ^ 8) ^ 42 + t) := by
  have : 1 / 2 ^ 20 < 7 * (0.548 + (1 - 0.548) * (173 / 200 : ℝ) ^ 8) ^ 42 := by norm_num
  linarith

set_option exponentiation.threshold 2000 in
/-- **`j = 43` is the least at the exact Wilson upper bound on `21/51`** (`β = 173/200`): `j = 43`
suffices for `a = wilsonUpper 21 51`, and `j = 42` misses `2^{-20}` there. -/
theorem deadline_abort_wilson (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 1281) (t : ℝ) (ht : 0 ≤ t) :
    7 * ((wilsonUpper 21 51 + (1 - wilsonUpper 21 51) * (173 / 200 : ℝ) ^ 8) ^ 43 +
        ε / (1 - 173 / 200) ^ 3) ≤ 1 / 2 ^ 20 ∧
      1 / 2 ^ 20 < 7 * ((wilsonUpper 21 51 + (1 - wilsonUpper 21 51) * (173 / 200 : ℝ) ^ 8) ^ 42 + t) := by
  obtain ⟨h1, h2⟩ := wilson_upper_abort
  refine ⟨(deadline_abort_j43 _ _ ε (by linarith) h2 (by norm_num) le_rfl hε0 hε).1, ?_⟩
  have hm := abort_mono (a := 0.548) (a₀ := wilsonUpper 21 51) (x := (173 / 200 : ℝ) ^ 8)
    (x₀ := (173 / 200 : ℝ) ^ 8) (by norm_num) h1 (by linarith) (by positivity) le_rfl (by norm_num)
  have hp : (0.548 + (1 - 0.548) * (173 / 200 : ℝ) ^ 8) ^ 42 ≤
      (wilsonUpper 21 51 + (1 - wilsonUpper 21 51) * (173 / 200 : ℝ) ^ 8) ^ 42 :=
    pow_le_pow_left₀ (by norm_num) hm 42
  have := deadline_abort_j42_fails 0 le_rfl
  linarith

/-! ## Retention sizes (`sec:storage`) -/

/-- Blocks in the 21-day retention window at 6-second blocks (`W_BLOCKS`). -/
theorem window_blocks : 21 * 24 * 3600 / 6 = (302400 : ℚ) := by norm_num

/-- **`\WGBHundred = 101`**: 100 validators keep `100 · 3349 · 302400` bytes, 101.27 GB. -/
theorem retention_100 : Storage.commit 100 * 302400 = 101273760000 := by
  simp [Storage.commit, commitBytes]; norm_num

/-- **`\WGBOneEighty = 182`**: 180 validators keep 182.29 GB over 21 days. -/
theorem retention_180 : Storage.commit 180 * 302400 = 182292768000 := by
  simp [Storage.commit, commitBytes]; norm_num

/-- **`\WGBTenK = 10127`**: `10^4` validators keep 10,127.38 GB over 21 days. -/
theorem retention_tenK : Storage.commit 10000 * 302400 = 10127376000000 := by
  simp [Storage.commit, commitBytes]; norm_num

/-- The three retention figures round to `101`, `182`, `10127` GB. -/
theorem retention_round :
    |Storage.commit 100 * 302400 / 10 ^ 9 - 101| < 1 / 2 ∧
      |Storage.commit 180 * 302400 / 10 ^ 9 - 182| < 1 / 2 ∧
      |Storage.commit 10000 * 302400 / 10 ^ 9 - 10127| < 1 / 2 := by
  rw [retention_100, retention_180, retention_tenK]
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- **About 0.48 TB a day** of commit signatures at `10^4` validators and 14,400 six-second blocks
(`sec:storage`): `33,490,000 · 14,400 = 482,256,000,000` bytes. -/
theorem daily_tenK : Storage.commit 10000 * (24 * 3600 / 6) = 482256000000 := by
  simp [Storage.commit, commitBytes]; norm_num

end CertTowers.AlgFigures
