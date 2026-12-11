import Mathlib
import CertTowers.Numbers

/-!
# ML-DSA-65 parameter arithmetic for `sec-minent`, `sec-keysetup`, `sec-cascade` and `paper.tex`

Exact arithmetic only. Large integer comparisons are kernel-evaluated (`decide +kernel`) in `ℕ`
and then cast to `ℝ`; decimal exponents `2^{x}` are reduced to integer powers by raising both
sides to a natural power (`le_two_rpow_iff`, `two_rpow_le_iff`).

ML-DSA-65: `q = 8380417`, `(k, ℓ) = (6, 5)`, `η = 4`, `τ = 49`, `β = 196`, `γ₁ = 2^19`,
`γ₂ = (q − 1)/32 = 261888`, so `2γ₁ = 2^20 = 1048576`, `2γ₂ + 1 = 523777`, `n_z = 256ℓ = 1280`,
`2(γ₁ − β) − 1 = 1048183`.
-/

namespace CertTowers.Params

open Real

/-! ## Decimal exponents -/

theorem two_rpow_div_pow (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    ((2 : ℝ) ^ ((m : ℝ) / n)) ^ n = (2 : ℝ) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    div_mul_cancel₀ _ (by exact_mod_cast hn), Real.rpow_intCast]

/-- `x ≤ 2^{m/n}` iff `x^n ≤ 2^m`, for `x ≥ 0`. -/
theorem le_two_rpow_iff {x : ℝ} (hx : 0 ≤ x) (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    x ≤ (2 : ℝ) ^ ((m : ℝ) / n) ↔ x ^ n ≤ (2 : ℝ) ^ m := by
  rw [← two_rpow_div_pow m hn, pow_le_pow_iff_left₀ hx (by positivity) hn]

/-- `2^{m/n} ≤ x` iff `2^m ≤ x^n`, for `x ≥ 0`. -/
theorem two_rpow_le_iff {x : ℝ} (hx : 0 ≤ x) (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (2 : ℝ) ^ ((m : ℝ) / n) ≤ x ↔ (2 : ℝ) ^ m ≤ x ^ n := by
  rw [← two_rpow_div_pow m hn, pow_le_pow_iff_left₀ (by positivity) hx hn]

/-- `2^{m/n} < x` iff `2^m < x^n`, for `x ≥ 0`. -/
theorem two_rpow_lt_iff {x : ℝ} (hx : 0 ≤ x) (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (2 : ℝ) ^ ((m : ℝ) / n) < x ↔ (2 : ℝ) ^ m < x ^ n := by
  rw [← two_rpow_div_pow m hn, pow_lt_pow_iff_left₀ (by positivity) hx hn]

/-! ## Lemma `lem:minent`: the min-entropy formula -/

/-- The probability bound of `lem:minent`(b): at most `(2γ₂+1)^{256ℓ}` HighBits preimages `v`,
each coset meeting the box in at most `(2γ₁)^d` points, divided by `|B| = (2γ₁)^{256ℓ}`. -/
noncomputable def minentBound (γ₁ γ₂ : ℝ) (ℓ d : ℕ) : ℝ :=
  (2 * γ₂ + 1) ^ (256 * ℓ) * (2 * γ₁) ^ d / (2 * γ₁) ^ (256 * ℓ)

/-- `H_∞ = 256ℓ log₂(2γ₁/(2γ₂+1)) − d log₂(2γ₁)` (`lem:minent`(b); `d = 0` and `ℓ = 1` give the
one-row value of (a)). -/
noncomputable def Hinf (γ₁ γ₂ : ℝ) (ℓ d : ℕ) : ℝ :=
  256 * ℓ * Real.logb 2 (2 * γ₁ / (2 * γ₂ + 1)) - d * Real.logb 2 (2 * γ₁)

/-- **`lem:minent`, the formula.** The probability bound of the proof is exactly `2^{-H_∞}`. -/
theorem minentBound_eq (γ₁ γ₂ : ℝ) (h₁ : 0 < γ₁) (h₂ : 0 ≤ γ₂) (ℓ d : ℕ) :
    minentBound γ₁ γ₂ ℓ d = (2 : ℝ) ^ (-Hinf γ₁ γ₂ ℓ d) := by
  have ha : 0 < 2 * γ₁ := by linarith
  have hb : 0 < 2 * γ₂ + 1 := by linarith
  have e1 : (2 : ℝ) ^ (Real.logb 2 (2 * γ₁) * (d : ℝ)) = (2 * γ₁) ^ d := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha,
      Real.rpow_natCast]
  have e2 : (2 : ℝ) ^ (Real.logb 2 (2 * γ₁ / (2 * γ₂ + 1)) * ((256 * ℓ : ℕ) : ℝ)) =
      (2 * γ₁ / (2 * γ₂ + 1)) ^ (256 * ℓ) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (div_pos ha hb),
      Real.rpow_natCast]
  unfold Hinf minentBound
  rw [neg_sub, Real.rpow_sub (by norm_num),
    show (d : ℝ) * Real.logb 2 (2 * γ₁) = Real.logb 2 (2 * γ₁) * (d : ℝ) by ring,
    show (256 : ℝ) * ℓ * Real.logb 2 (2 * γ₁ / (2 * γ₂ + 1)) =
      Real.logb 2 (2 * γ₁ / (2 * γ₂ + 1)) * ((256 * ℓ : ℕ) : ℝ) by push_cast; ring,
    e1, e2, div_pow]
  field_simp

theorem logb_two_pow_twenty : Real.logb 2 (2 ^ 20 : ℝ) = 20 := by
  rw [show ((2 : ℝ) ^ 20) = (2 : ℝ) ^ (20 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]

/-- `523777^{6400} · 2^{6409} ≤ 2^{128000}`: the integer core of `H_∞ ≥ 1281.8` at `d = 0`. -/
theorem core_1281_8 : 523777 ^ 6400 * 2 ^ 6409 ≤ 2 ^ 128000 := by decide +kernel

/-- `2^{128000} < 523777^{6400} · 2^{6410}`: the integer core of `H_∞ < 1282`. -/
theorem core_1282 : 2 ^ 128000 < 523777 ^ 6400 * 2 ^ 6410 := by decide +kernel

/-- `log₂(2^{20}/523777) ≥ 6409/6400`. -/
theorem logb_ratio_ge : (6409 / 6400 : ℝ) ≤ Real.logb 2 (2 ^ 20 / 523777) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have h := (two_rpow_le_iff (x := (2 ^ 20 / 523777 : ℝ)) (by positivity) 6409
    (n := 6400) (by norm_num)).2 (by
      have h : ((523777 ^ 6400 * 2 ^ 6409 : ℕ) : ℝ) ≤ ((2 ^ 128000 : ℕ) : ℝ) :=
        Nat.cast_le.mpr core_1281_8
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_ofNat] at h
      rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, mul_comm,
        show 20 * 6400 = 128000 from rfl]
      exact h)
  convert h using 2

/-- `log₂(2^{20}/523777) < 6410/6400`. -/
theorem logb_ratio_lt : Real.logb 2 (2 ^ 20 / 523777) < (6410 / 6400 : ℝ) := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  have h : ((2 : ℝ) ^ 20 / 523777) ^ 6400 < (2 : ℝ) ^ (6410 : ℤ) := by
    have h : ((2 ^ 128000 : ℕ) : ℝ) < ((523777 ^ 6400 * 2 ^ 6410 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr core_1282
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat] at h
    rw [div_pow, div_lt_iff₀ (by positivity), ← pow_mul, show 20 * 6400 = 128000 from rfl]
    rw [mul_comm] at h
    exact h
  have h' := two_rpow_div_pow 6410 (n := 6400) (by norm_num)
  rw [← h', pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)] at h
  convert h using 2

/-- **`lem:minent`(b) for ML-DSA-65: `H_∞ = 1281.8 − 20 d_I`**, in the exact form
`1281.8 − 20d ≤ H_∞ < 1282 − 20d` for every `d`. In particular `H_∞ ≥ 1061.8` at `d = 11`. -/
theorem Hinf_mldsa65 (d : ℕ) :
    1281.8 - 20 * (d : ℝ) ≤ Hinf (2 ^ 19) 261888 5 d ∧ Hinf (2 ^ 19) 261888 5 d < 1282 - 20 * (d : ℝ) := by
  unfold Hinf
  have e : (2 * (2 : ℝ) ^ 19 / (2 * 261888 + 1)) = 2 ^ 20 / 523777 := by norm_num
  have e2 : (2 * (2 : ℝ) ^ 19) = 2 ^ 20 := by norm_num
  rw [e, e2, logb_two_pow_twenty]
  have h1 := logb_ratio_ge
  have h2 := logb_ratio_lt
  constructor <;> push_cast <;> nlinarith

/-- **`lem:minent`(a) for ML-DSA-65: one row gives `H_∞ = 256 log₂(2γ₁/(2γ₂+1)) ∈ [256.36, 256.4)`.**
The paper's "about 256.4" rounds up; the bound valid as `Pr ≤ 2^{-H_∞}` is `256.36`. -/
theorem Hinf_mldsa65_onerow :
    256.36 ≤ Hinf (2 ^ 19) 261888 1 0 ∧ Hinf (2 ^ 19) 261888 1 0 < 256.4 := by
  unfold Hinf
  have e : (2 * (2 : ℝ) ^ 19 / (2 * 261888 + 1)) = 2 ^ 20 / 523777 := by norm_num
  rw [e]
  have h1 := logb_ratio_ge
  have h2 := logb_ratio_lt
  constructor <;> push_cast <;> nlinarith

/-- The `d = 0` bound as a rational: `((2γ₂+1)/(2γ₁))^{1280} = 523777^{1280}/2^{25600}`. -/
theorem minentBound_mldsa65_d0 :
    minentBound (2 ^ 19) 261888 5 0 = (523777 : ℝ) ^ 1280 / 2 ^ 25600 := by
  unfold minentBound
  rw [show (2 : ℝ) * 2 ^ 19 = 2 ^ 20 by norm_num, show (2 : ℝ) * 261888 + 1 = 523777 by norm_num,
    pow_zero, mul_one, ← pow_mul]

/-! ## The `z`-check and `p₀` -/

/-- The `z`-check acceptance `((2(γ₁−β)−1)/2γ₁)^{n_z}` for ML-DSA-65. -/
noncomputable def pz : ℝ := ((2 * ((2 : ℝ) ^ 19 - 196) - 1) / 2 ^ 20) ^ 1280

theorem core_pz_le : 1048183 ^ 1280 * 10000 ≤ 6189 * 1048576 ^ 1280 := by decide +kernel
theorem core_pz_ge : 6188 * 1048576 ^ 1280 ≤ 1048183 ^ 1280 * 10000 := by decide +kernel

/-- **`PzExact = 0.6189`**: `0.6188 ≤ ((2(γ₁−β)−1)/2γ₁)^{1280} ≤ 0.6189`. -/
theorem pz_bounds : (0.6188 : ℝ) ≤ pz ∧ pz ≤ 0.6189 := by
  have e : pz = (1048183 : ℝ) ^ 1280 / 1048576 ^ 1280 := by
    unfold pz; rw [← div_pow]; norm_num
  have h1 : ((1048183 ^ 1280 * 10000 : ℕ) : ℝ) ≤ ((6189 * 1048576 ^ 1280 : ℕ) : ℝ) :=
    Nat.cast_le.mpr core_pz_le
  have h2 : ((6188 * 1048576 ^ 1280 : ℕ) : ℝ) ≤ ((1048183 ^ 1280 * 10000 : ℕ) : ℝ) :=
    Nat.cast_le.mpr core_pz_ge
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_ofNat, Nat.cast_ofNat] at h1 h2
  rw [e]
  generalize (1048183 : ℝ) ^ 1280 = X at *
  generalize hY : (1048576 : ℝ) ^ 1280 = Y at *
  have hYp : 0 < Y := by rw [← hY]; positivity
  constructor
  · rw [le_div_iff₀ hYp]; linarith
  · rw [div_le_iff₀ hYp]; linarith

/-- **`p₀ = 1 − ((2(γ₁−β)−1)/2γ₁)^{1280} ≥ 0.381 > 1/3`** (`thm:rej`, `thm:qrej`), so
conditioning on rejection costs a factor `1/p₀ < 3`. -/
theorem p0_bounds : (0.381 : ℝ) ≤ 1 - pz ∧ (1 : ℝ) / 3 < 1 - pz ∧ 1 / (1 - pz) < 3 := by
  obtain ⟨_, h2⟩ := pz_bounds
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith)]; linarith

/-! ## Hybrid accounting of `thm:rej` and `cor:batch` -/

/-- **`thm:rej`, the hybrid sum.** `G₀→G₁` costs `A(q+A)ε`. `G₁→G₂` costs `ε/p₀` per pair of a
query and an attempt and per pair of attempts, `qA + C(A,2)` pairs; with `p₀ > 1/3` this is at most
`(3q + 3A/2)Aε`. The total `A(4q + 5A/2)ε` is at most `5A(q+A)ε`. -/
theorem rej_hybrid_sum (A q : ℕ) (ε p₀ : ℝ) (hε : 0 ≤ ε) (hp : 1 / 3 < p₀) :
    (A * (q + A) * ε + ((q * A + A.choose 2 : ℕ) : ℝ) * (ε / p₀)
        ≤ A * (4 * q + 5 / 2 * A) * ε) ∧
      (A : ℝ) * (4 * q + 5 / 2 * A) * ε ≤ 5 * A * (q + A) * ε := by
  have hp0 : 0 < p₀ := by linarith
  have hεp : ε / p₀ ≤ 3 * ε := by
    rw [div_le_iff₀ hp0]; nlinarith
  have hch : ((A.choose 2 : ℕ) : ℝ) ≤ (A : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpair : ((q * A + A.choose 2 : ℕ) : ℝ) * (ε / p₀) ≤ ((q : ℝ) * A + A ^ 2 / 2) * (3 * ε) := by
    push_cast
    exact mul_le_mul (by linarith) hεp (div_nonneg hε hp0.le) (by positivity)
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (mul_nonneg hA hq) hε, mul_nonneg (mul_nonneg hA hA) hε]

/-- **`cor:batch`, the sum.** Attempts after the first accepted one cost at most `2A(q+A)ε` more,
and `A(4q + 5A/2)ε + 2A(q+A)ε ≤ 6A(q+A)ε`. -/
theorem batch_hybrid_sum (A q ε : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q) (hε : 0 ≤ ε) :
    A * (4 * q + 5 / 2 * A) * ε + 2 * A * (q + A) * ε ≤ 6 * A * (q + A) * ε := by
  nlinarith [mul_nonneg (mul_nonneg hA hA) hε]

/-- `6 · 2^{129} · 523777^{1280} < 2^{25600 − 1150}`, the integer core of `ε_sim < 2^{-1150}`. -/
theorem core_eps_sim : 6 * 2 ^ 129 * 523777 ^ 1280 * 2 ^ 1150 < 2 ^ 25600 := by decide +kernel

/-- **`ε_sim < 2^{-1150}`** (after `cor:batch`): with `A_all, q_H ≤ 2^{64}` and the `d = 0`
min-entropy bound `ε = ((2γ₂+1)/2γ₁)^{1280}`, `6 A (q + A) ε < 2^{-1150}`. -/
theorem eps_sim_lt (A q : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ 2 ^ 64) (hq0 : 0 ≤ q) (hq : q ≤ 2 ^ 64) :
    6 * A * (q + A) * minentBound (2 ^ 19) 261888 5 0 < 1 / 2 ^ 1150 := by
  rw [minentBound_mldsa65_d0]
  have hc : ((6 * 2 ^ 129 * 523777 ^ 1280 * 2 ^ 1150 : ℕ) : ℝ) < ((2 ^ 25600 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr core_eps_sim
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hc
  have hAq : A * (q + A) ≤ 2 ^ 64 * 2 ^ 65 := by
    have : q + A ≤ 2 ^ 65 := by linarith
    exact mul_le_mul hA this (by linarith) (by positivity)
  calc 6 * A * (q + A) * ((523777 : ℝ) ^ 1280 / 2 ^ 25600)
      = 6 * (A * (q + A)) * ((523777 : ℝ) ^ 1280 / 2 ^ 25600) := by ring
    _ ≤ 6 * (2 ^ 64 * 2 ^ 65) * ((523777 : ℝ) ^ 1280 / 2 ^ 25600) := by gcongr
    _ < 1 / 2 ^ 1150 := by
        rw [← pow_add, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
        generalize (523777 : ℝ) ^ 1280 = X at *
        generalize (2 : ℝ) ^ 25600 = Y at *
        rw [show 64 + 65 = 129 from rfl]
        exact hc

/-! ## `thm:qrej` at the ML-DSA-65 parameters -/

theorem core_qrom_eps : 17 * 2 ^ 1281 * 523777 ^ 1280 ≤ 10 * 2 ^ 25600 := by decide +kernel

/-- **`thm:qrej` for ML-DSA-65, `d = 0`**: the hypotheses `ε ≤ 10/(17·2^{1281})` and `p₀ ≥ 19/50` of
`qrom_rej_le` are discharged by the exact min-entropy bound `ε = ((2γ₂+1)/2γ₁)^{1280}` and the exact
`p₀ = 1 − ((2(γ₁−β)−1)/2γ₁)^{1280}`. For `A_all, q_H ≤ 2^{64}` the bound is below `2^{-542}`. -/
theorem qrom_rej_mldsa65 (A q : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ 2 ^ 64) (hq0 : 0 ≤ q)
    (hq : q ≤ 2 ^ 64) :
    A * (Real.sqrt ((q + A) * minentBound (2 ^ 19) 261888 5 0)
        + (q + A) * minentBound (2 ^ 19) 261888 5 0 / 2)
      + 2 * q * Real.sqrt (A * minentBound (2 ^ 19) 261888 5 0 / (1 - pz)) ≤ 1 / 2 ^ 542 := by
  have hε : minentBound (2 ^ 19) 261888 5 0 ≤ 10 / (17 * 2 ^ 1281) := by
    rw [minentBound_mldsa65_d0]
    have h : ((17 * 2 ^ 1281 * 523777 ^ 1280 : ℕ) : ℝ) ≤ ((10 * 2 ^ 25600 : ℕ) : ℝ) :=
      Nat.cast_le.mpr core_qrom_eps
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    generalize (523777 : ℝ) ^ 1280 = X at *
    generalize (2 : ℝ) ^ 25600 = Y at *
    linarith
  have hε0 : 0 ≤ minentBound (2 ^ 19) 261888 5 0 := by
    rw [minentBound_mldsa65_d0]; positivity
  have hp : (19 / 50 : ℝ) ≤ 1 - pz := by linarith [p0_bounds.1]
  exact CertTowers.qrom_rej_le A q _ _ hA0 hA hq0 hq hε0 hε hp

/-! ## `prop:deadline` -/

/-- The per-iteration miss probability with phase-`a` aborts: `a + (1−a)x` is monotone in `a` and
in `x ≤ 1`. -/
theorem abort_mono {a a₀ x x₀ : ℝ} (ha : 0 ≤ a) (haa : a ≤ a₀) (ha₀ : a₀ ≤ 1) (hx : 0 ≤ x)
    (hxx : x ≤ x₀) (hx₀ : x₀ ≤ 1) : a + (1 - a) * x ≤ a₀ + (1 - a₀) * x₀ := by
  nlinarith

/-- The second term `2^{-H_∞}/(1−β)^3` for `β ≤ 173/200` and `2^{-H_∞} ≤ 2^{-1281}`. -/
theorem deadline_second_term {β ε : ℝ} (hβ : β ≤ 173 / 200) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 1281) :
    ε / (1 - β) ^ 3 ≤ (1 / 2 ^ 1281) / (27 / 200) ^ 3 := by
  have h1 : (27 / 200 : ℝ) ^ 3 ≤ (1 - β) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  exact div_le_div₀ (by positivity) hε (by positivity) h1

set_option exponentiation.threshold 2000 in
/-- **`prop:deadline`, `S = 8`, `J = 7`, `β ≤ 1 − 0.135`: `j = 14` iterations reach `2^{-20}`**,
second term included, so `κ_max ≥ S j = 112` (`\DeadlineCap`). -/
theorem deadline_j14 (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 173 / 200) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2 ^ 1281) :
    7 * (β ^ (8 * 14) + ε / (1 - β) ^ 3) ≤ 1 / 2 ^ 20 := by
  have h1 : β ^ (8 * 14) ≤ (173 / 200 : ℝ) ^ (8 * 14) := pow_le_pow_left₀ hβ0 hβ _
  have h2 := deadline_second_term hβ hε0 hε
  calc 7 * (β ^ (8 * 14) + ε / (1 - β) ^ 3)
      ≤ 7 * ((173 / 200 : ℝ) ^ (8 * 14) + (1 / 2 ^ 1281) / (27 / 200) ^ 3) := by gcongr
    _ ≤ 1 / 2 ^ 20 := by norm_num

set_option exponentiation.threshold 2000 in
/-- **`prop:deadline`: `j = 14` is the least.** At `β = 1 − 0.135`, every `j ≤ 13` misses `2^{-20}`,
whatever the (nonnegative) second term. -/
theorem deadline_j13_fails (j : ℕ) (hj : j ≤ 13) (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ^ 20 < 7 * ((173 / 200 : ℝ) ^ (8 * j) + t) := by
  have h1 : (173 / 200 : ℝ) ^ (8 * 13) ≤ (173 / 200 : ℝ) ^ (8 * j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : 1 / 2 ^ 20 < 7 * (173 / 200 : ℝ) ^ (8 * 13) := by norm_num
  linarith

set_option exponentiation.threshold 2000 in
/-- **`prop:deadline` with aborts, `a = 0.2`: `j = 20`, `κ_max ≥ 160`.** Replacing `β^S` by
`a + (1−a)β^S`, for `a ≤ 1/5` and `β ≤ 173/200`. -/
theorem deadline_abort_j20 (a β ε : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 5) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 173 / 200) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 1281) :
    7 * ((a + (1 - a) * β ^ 8) ^ 20 + ε / (1 - β) ^ 3) ≤ 1 / 2 ^ 20 := by
  have hx : β ^ 8 ≤ (173 / 200 : ℝ) ^ 8 := pow_le_pow_left₀ hβ0 hβ _
  have hm := abort_mono ha ha' (by norm_num) (by positivity) hx (by norm_num)
  have h1 : (a + (1 - a) * β ^ 8) ^ 20 ≤ (1 / 5 + (1 - 1 / 5) * (173 / 200 : ℝ) ^ 8) ^ 20 :=
    pow_le_pow_left₀ (by nlinarith [pow_nonneg hβ0 8, pow_le_one₀ hβ0 (by linarith : β ≤ 1) (n := 8)]) hm _
  have h2 := deadline_second_term hβ hε0 hε
  calc 7 * ((a + (1 - a) * β ^ 8) ^ 20 + ε / (1 - β) ^ 3)
      ≤ 7 * ((1 / 5 + (1 - 1 / 5) * (173 / 200 : ℝ) ^ 8) ^ 20 + (1 / 2 ^ 1281) / (27 / 200) ^ 3) := by
        gcongr
    _ ≤ 1 / 2 ^ 20 := by norm_num

set_option exponentiation.threshold 2000 in
/-- At `a = 1/5`, `β = 173/200`, `j = 19` misses `2^{-20}`, so `j = 20` is the least. -/
theorem deadline_abort_j19_fails (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ^ 20 < 7 * ((1 / 5 + (1 - 1 / 5) * (173 / 200 : ℝ) ^ 8) ^ 19 + t) := by
  have : 1 / 2 ^ 20 < 7 * (1 / 5 + (1 - 1 / 5) * (173 / 200 : ℝ) ^ 8) ^ 19 := by norm_num
  linarith

set_option exponentiation.threshold 2000 in
/-- **`prop:deadline` with aborts, `a = 21/51` (gate4): `j = 31`, `κ_max ≥ 248`.** -/
theorem deadline_abort_j31 (a β ε : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 21 / 51) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 173 / 200) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 1281) :
    7 * ((a + (1 - a) * β ^ 8) ^ 31 + ε / (1 - β) ^ 3) ≤ 1 / 2 ^ 20 := by
  have hx : β ^ 8 ≤ (173 / 200 : ℝ) ^ 8 := pow_le_pow_left₀ hβ0 hβ _
  have hm := abort_mono ha ha' (by norm_num) (by positivity) hx (by norm_num)
  have h1 : (a + (1 - a) * β ^ 8) ^ 31 ≤ (21 / 51 + (1 - 21 / 51) * (173 / 200 : ℝ) ^ 8) ^ 31 :=
    pow_le_pow_left₀ (by nlinarith [pow_nonneg hβ0 8, pow_le_one₀ hβ0 (by linarith : β ≤ 1) (n := 8)]) hm _
  have h2 := deadline_second_term hβ hε0 hε
  calc 7 * ((a + (1 - a) * β ^ 8) ^ 31 + ε / (1 - β) ^ 3)
      ≤ 7 * ((21 / 51 + (1 - 21 / 51) * (173 / 200 : ℝ) ^ 8) ^ 31 + (1 / 2 ^ 1281) / (27 / 200) ^ 3) := by
        gcongr
    _ ≤ 1 / 2 ^ 20 := by norm_num

set_option exponentiation.threshold 2000 in
/-- At `a = 21/51`, `β = 173/200`, `j = 30` misses `2^{-20}`, so `j = 31` is the least. -/
theorem deadline_abort_j30_fails (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ^ 20 < 7 * ((21 / 51 + (1 - 21 / 51) * (173 / 200 : ℝ) ^ 8) ^ 30 + t) := by
  have : 1 / 2 ^ 20 < 7 * (21 / 51 + (1 - 21 / 51) * (173 / 200 : ℝ) ^ 8) ^ 30 := by norm_num
  linarith

/-- **`prop:deadline`, the union bound** over `J` signatures, each missing with probability `≤ p`. -/
theorem deadline_union {ι : Type*} (s : Finset ι) (miss : ι → ℝ) (p : ℝ) (h : ∀ i ∈ s, miss i ≤ p) :
    ∑ i ∈ s, miss i ≤ s.card * p := by
  simpa using Finset.sum_le_sum h

/-! ## `prop:kp`(2): the Kahane–Peyrière fan-in thresholds -/

/-- If the condition holds at `M₀` and fails at `M₀ − 1`, then `M₀` is the least fan-in. -/
theorem kp_least {p M₀ : ℕ} (hM₀ : 1 ≤ M₀) (hyes : (2 * p - 1).doubleFactorial < M₀ ^ (p - 1))
    (hno : ¬ (2 * p - 1).doubleFactorial < (M₀ - 1) ^ (p - 1)) (M : ℕ) :
    (2 * p - 1).doubleFactorial < M ^ (p - 1) ↔ M₀ ≤ M := by
  constructor
  · intro h
    by_contra hM
    exact hno (lt_of_lt_of_le h (Nat.pow_le_pow_left (by omega) _))
  · intro h
    exact lt_of_lt_of_le hyes (Nat.pow_le_pow_left h _)

/-- **`prop:kp`(2): "the smallest fan-ins are `M ≥ 4, 8, 19, 27` for `p = 2, 8, 21, 32`"** —
`(2p−1)!! < M^{p−1}` holds exactly for `M ≥ 4, 8, 19, 27`. (The equivalence with
`sup_ℓ E Z_ℓ^p < ∞` is imported from Kahane–Peyrière, not checked here.) -/
theorem kp_thresholds (M : ℕ) :
    ((2 * 2 - 1).doubleFactorial < M ^ (2 - 1) ↔ 4 ≤ M) ∧
    ((2 * 8 - 1).doubleFactorial < M ^ (8 - 1) ↔ 8 ≤ M) ∧
    ((2 * 21 - 1).doubleFactorial < M ^ (21 - 1) ↔ 19 ≤ M) ∧
    ((2 * 32 - 1).doubleFactorial < M ^ (32 - 1) ↔ 27 ≤ M) :=
  ⟨kp_least (by norm_num) (by decide +kernel) (by decide +kernel) M,
   kp_least (by norm_num) (by decide +kernel) (by decide +kernel) M,
   kp_least (by norm_num) (by decide +kernel) (by decide +kernel) M,
   kp_least (by norm_num) (by decide +kernel) (by decide +kernel) M⟩

/-! ## `thm:minority` -/

/-- **`thm:minority`: the listed thresholds.** `n = 2t + 1` for
`(n, t) = (63, 31), (95, 47), (127, 63), (191, 95), (255, 127), (1447, 723)`. -/
theorem minority_thresholds :
    63 = 2 * 31 + 1 ∧ 95 = 2 * 47 + 1 ∧ 127 = 2 * 63 + 1 ∧ 191 = 2 * 95 + 1 ∧
      255 = 2 * 127 + 1 ∧ 1447 = 2 * 723 + 1 := by decide

/-- **`thm:minority`(c), the final arithmetic.** If the forging probability satisfies
`ε ≤ ε_MPC + ε_sim + R·Adv` (the hybrids plus the guessing step), then
`Adv ≥ (ε − ε_MPC − ε_sim)/R`. -/
theorem minority_adv (ε εM εs R adv : ℝ) (hR : 0 < R) (h : ε ≤ εM + εs + R * adv) :
    (ε - εM - εs) / R ≤ adv := by
  rw [div_le_iff₀ hR]; linarith

/-! ## `thm:hidden`(b): the `(q + 4N)^2 2^{-256}` term -/

/-- A binary Merkle tree over `N ≥ 1` leaves, padded to `P = 2^{⌈log₂ N⌉}` leaves, has
`2P − 1 < 4N` nodes: the challenger computes fewer than `4N` digests. -/
theorem padded_digests_lt (N : ℕ) (hN : 1 ≤ N) : 2 * 2 ^ Nat.clog 2 N - 1 < 4 * N := by
  rcases Nat.lt_or_ge 1 N with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    simp only [Nat.pred_eq_sub_one] at h1
    have h2 : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) h
    have : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · have : N = 1 := by omega
    subst this; simp

/-- **`thm:hidden`(b), the counting.** With `q` queries and `D ≤ 4N` challenger digests, the
guessing events (`q·D` query/digest pairs) and the collisions among the `q + D` oracle outputs
(`C(q+D, 2)` pairs) number at most `(q + 4N)^2`, so each costing `2^{-256}` gives the
`(q+4N)^2 2^{-256}` term. -/
theorem hidden_pairs (q D N : ℕ) (hD : D ≤ 4 * N) : q * D + (q + D).choose 2 ≤ (q + 4 * N) ^ 2 := by
  have h1 : (q + D).choose 2 ≤ (q + D) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_div_right (by nlinarith [Nat.sub_le (q + D) 1])
  have h2 : 2 * (q * D) ≤ (q + D) ^ 2 := by nlinarith [sq_nonneg ((q : ℤ) - D)]
  have h3 : (q + D) ^ 2 ≤ (q + 4 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-! ## The one-row figure after `cor:batch` -/

/-- **One-row `ε_sim` at `A_all, q_H ≤ 2^{64}`: `6 · 2^{129} · ((2γ₂+1)/2γ₁)^{256}` lies strictly
between `2^{-124.8}` and `2^{-124.7}`**, as `2^{-624} < x^5` and `x^{10} ≤ 2^{-1247}` in integers.
The paper's "only `2^{-124.8}`" is therefore a rounding (exact `≈ 2^{-124.78}`), not an upper
bound. -/
theorem onerow_eps_sim_bracket :
    2 ^ 25600 < 6 ^ 5 * 2 ^ 645 * 523777 ^ 1280 * 2 ^ 624 ∧
      6 ^ 10 * 2 ^ 1290 * 523777 ^ 2560 * 2 ^ 1247 ≤ 2 ^ 51200 := by
  decide +kernel

end CertTowers.Params
