import Mathlib

/-!
# Machine-checked numbers

Storage ledger (bytes, exact rationals) and committee trust-model failure
probabilities (exact integers). Kernel evaluation only (`decide +kernel`), no
`native_decide`.
-/

namespace CertTowers

/-! ## Storage -/

/-- Commit bytes per block: a fraction `s` of `N` validators, each a signature
plus framing. -/
def commitBytes (N s sig framing : ℚ) : ℚ := s * N * (sig + framing)

/-- Permanent certificate bytes per block: one certificate every `K` blocks and one
rotation every `E` blocks. -/
def permBytes (K E cert rot : ℚ) : ℚ := cert / K + rot / E

/-- ML-DSA-65: signature 3,309 B; framing 40 B; certificate v2 3,475 B; rotation
5,358 B; one-hour epochs of 600 blocks. With at least 11 validators all signing,
certificates are at least 10 times smaller than commits for every cadence `K ≥ 1`. -/
theorem tenfold_all_signing (N K : ℚ) (hN : 11 ≤ N) (hK : 1 ≤ K) :
    10 * permBytes K 600 3475 5358 ≤ commitBytes N 1 3309 40 := by
  unfold permBytes commitBytes
  have : 3475 / K ≤ 3475 := div_le_self (by norm_num) hK
  nlinarith

/-- The same with only the minimum two thirds signing: 16 validators suffice. -/
theorem tenfold_two_thirds (N K : ℚ) (hN : 16 ≤ N) (hK : 1 ≤ K) :
    10 * permBytes K 600 3475 5358 ≤ commitBytes N (2 / 3) 3309 40 := by
  unfold permBytes commitBytes
  have : 3475 / K ≤ 3475 := div_le_self (by norm_num) hK
  nlinarith

/-- 180 validators, ML-DSA-65, a certificate every 100 blocks: ratio above 13,800. -/
theorem ratio_180_k100 :
    13800 * permBytes 100 600 3475 5358 ≤ commitBytes 180 1 3309 40 := by
  unfold permBytes commitBytes; norm_num

/-- 10,000 validators, ML-DSA-65, every 100 blocks: ratio above 766,000. -/
theorem ratio_10000_k100 :
    766000 * permBytes 100 600 3475 5358 ≤ commitBytes 10000 1 3309 40 := by
  unfold permBytes commitBytes; norm_num

/-- Witness pruning gives a tenfold reduction of transaction bytes exactly when the
payload is at most 367 bytes (signature only) or 584 bytes (signature and key). -/
theorem witness_tenfold_iff (p : ℕ) (hp : 0 < p) : 10 * p ≤ p + 3309 ↔ p ≤ 367 := by
  omega

theorem witness_tenfold_pk_iff (p : ℕ) (hp : 0 < p) : 10 * p ≤ p + 3309 + 1952 ↔ p ≤ 584 := by
  omega

/-! ## Committee trust model

`tailNum c m = Σ_{j ≥ m} C(c, j) 2^(c-j)`, so `Pr[Bin(c, 1/3) ≥ m] = tailNum c m / 3^c`.
Binomial coefficients through `descFactorial` so that the kernel evaluates them
directly. -/

def chooseD (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseD_eq (n k : ℕ) : chooseD n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def tailNum (c m : ℕ) : ℕ :=
  ((List.range (c + 1 - m)).map (fun i => chooseD c (m + i) * 2 ^ (c - (m + i)))).sum

/-- A sampled 63-member honest-majority committee at f = 1/3 fails with probability
between 2^-9 and 2^-8 (8.3 bits). -/
theorem committee63 : 2 ^ 8 * tailNum 63 32 < 3 ^ 63 ∧ 3 ^ 63 < 2 ^ 9 * tailNum 63 32 := by
  decide +kernel

/-- At 255 members: between 2^-26 and 2^-25 (25.5 bits). -/
theorem committee255 : 2 ^ 25 * tailNum 255 128 < 3 ^ 255 ∧ 3 ^ 255 < 2 ^ 26 * tailNum 255 128 := by
  decide +kernel

/-- At 1,447 members (the honest-majority size at 2^-128, Lemma sampled): between
2^-129 and 2^-128. -/
theorem committee1447 :
    2 ^ 128 * tailNum 1447 724 < 3 ^ 1447 ∧ 3 ^ 1447 < 2 ^ 129 * tailNum 1447 724 := by
  decide +kernel

/-! ## Rejected attempts in the QROM -/

set_option exponentiation.threshold 1400 in
/-- The QROM rejected-attempt bound (`thm:qrej`) at `A, q ≤ 2^64`, for ML-DSA-65 with
`d = 0`: `ε ≤ 2^-1281.8` (relaxed to `10/(17·2^1281)`, since `2^0.8 > 1.7`) and a
rejection probability `p₀ ≥ 0.38` given any challenge. The bound is below `2^-542`. -/
theorem qrom_rej_le (A q ε p₀ : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ 2 ^ 64) (hq0 : 0 ≤ q)
    (hq : q ≤ 2 ^ 64) (hε0 : 0 ≤ ε) (hε : ε ≤ 10 / (17 * 2 ^ 1281)) (hp : 19 / 50 ≤ p₀) :
    A * (Real.sqrt ((q + A) * ε) + (q + A) * ε / 2) + 2 * q * Real.sqrt (A * ε / p₀)
      ≤ 1 / 2 ^ 542 := by
  have hp0 : 0 < p₀ := lt_of_lt_of_le (by norm_num) hp
  have hqA : (q + A) * ε ≤ 2 ^ 65 * (10 / (17 * 2 ^ 1281)) :=
    mul_le_mul (by linarith) hε hε0 (by positivity)
  have h1 : Real.sqrt ((q + A) * ε) ≤ 11 / 10 / 2 ^ 608 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hqA.trans (by norm_num)⟩
  have hAe : A * ε / p₀ ≤ 2 ^ 64 * (10 / (17 * 2 ^ 1281)) * (50 / 19) := by
    rw [div_le_iff₀ hp0]
    have hAε : A * ε ≤ 2 ^ 64 * (10 / (17 * 2 ^ 1281)) := mul_le_mul hA hε hε0 (by positivity)
    calc A * ε ≤ 2 ^ 64 * (10 / (17 * 2 ^ 1281)) := hAε
      _ = 2 ^ 64 * (10 / (17 * 2 ^ 1281)) * (50 / 19) * (19 / 50) := by norm_num
      _ ≤ 2 ^ 64 * (10 / (17 * 2 ^ 1281)) * (50 / 19) * p₀ := by gcongr
  have h2 : Real.sqrt (A * ε / p₀) ≤ 9 / 10 / 2 ^ 608 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hAe.trans (by norm_num)⟩
  have h3 : (q + A) * ε / 2 ≤ 2 ^ 65 * (10 / (17 * 2 ^ 1281)) / 2 := by linarith
  have hs1 : 0 ≤ Real.sqrt ((q + A) * ε) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt (A * ε / p₀) := Real.sqrt_nonneg _
  calc A * (Real.sqrt ((q + A) * ε) + (q + A) * ε / 2) + 2 * q * Real.sqrt (A * ε / p₀)
      ≤ 2 ^ 64 * (11 / 10 / 2 ^ 608 + 2 ^ 65 * (10 / (17 * 2 ^ 1281)) / 2)
        + 2 * 2 ^ 64 * (9 / 10 / 2 ^ 608) := by
        gcongr
    _ ≤ 1 / 2 ^ 542 := by norm_num

/-! ## Data availability sampling and epoch cadence -/

set_option exponentiation.threshold 6000 in
/-- 2D Reed-Solomon sampling at `10^4` validators (`k = 266`, each vote in 7 adjacent
512-byte shares of one row): a sample misses every withheld share with probability at
most `1 - 267²/532² = 211735/283024`, and 306 samples bring the miss probability below
`2^-128`, while 305 do not. -/
theorem das_samples_tenK :
    (211735 / 283024 : ℚ) ^ 306 < 1 / 2 ^ 128 ∧ 1 / 2 ^ 128 ≤ (211735 / 283024 : ℚ) ^ 305 := by
  constructor <;> norm_num

set_option exponentiation.threshold 6000 in
/-- The same at 180 validators (`k = 36`): miss probability `3815/5184`, 290 samples. -/
theorem das_samples_180 :
    (3815 / 5184 : ℚ) ^ 290 < 1 / 2 ^ 128 ∧ 1 / 2 ^ 128 ≤ (3815 / 5184 : ℚ) ^ 289 := by
  constructor <;> norm_num

/-- Epoch cadence (one certificate and one rotation per 600 blocks): at 180 validators,
all signing, permanent bytes are more than 40,000 times smaller than commits. -/
theorem ratio_180_epoch :
    40000 * permBytes 600 600 3475 5358 ≤ commitBytes 180 1 3309 40 := by
  unfold permBytes commitBytes; norm_num

end CertTowers
