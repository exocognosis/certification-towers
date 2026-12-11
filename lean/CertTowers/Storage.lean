import CertTowers.Numbers

/-!
# Printed storage, DAS and committee figures, as exact rationals

* `tab:storage` and `sec:epoch` (`sec-twospeed.tex`): every printed ratio, commit size, TB/yr,
  permanent MB/yr and permanent bytes per block is the exact rational value rounded to the printed
  precision (`|exact − printed| ≤ half a unit in the last printed place`). A year is
  `600 · 24 · 365` blocks (600 blocks per hourly epoch, 365 days); KB, MB, TB are decimal.
* `sec:das`: the per-block sampling cost `s (512 + 32 ⌈log₂ 2k⌉) + 2 · 2k · 32` bytes is
  288,640 B (about 289 KB) at `10^4` validators and 218,048 B (about 218 KB) at 180.
* `lem:sampled`: the binomial failure probabilities `p = tailNum c (⌊c/2⌋+1) / 3^c` satisfy
  `2^{-167} ≤ p^{20} ≤ 2^{-165}` at `c = 63`, `2^{-511} ≤ p^{20} ≤ 2^{-509}` at `c = 255`,
  `2^{-2561} ≤ p^{20} ≤ 2^{-2559}` at `c = 1447`, i.e. `p = 2^{-x}` with `x` within `0.05` of the
  printed 8.3, 25.5 and 128.0.
-/

namespace CertTowers.Storage

open CertTowers

/-- Blocks per year: 600 per hourly epoch, 365 days. -/
def blocksPerYear : ℚ := 600 * 24 * 365

/-- ML-DSA-65 commit bytes per block, all `N` validators signing. -/
def commit (N : ℚ) : ℚ := commitBytes N 1 3309 40

/-- Permanent bytes per block at certificate cadence `K`, hourly rotation. -/
def perm (K : ℚ) : ℚ := permBytes K 600 3475 5358

/-- Commit-to-permanent ratio. -/
def ratio (N K : ℚ) : ℚ := commit N / perm K

/-- `|x − y| ≤ e`, stated without `abs`. -/
def near (x y e : ℚ) : Prop := y - e ≤ x ∧ x ≤ y + e

/-- **`tab:storage`, permanent bytes:** `43.68 ≈ 43.7` B/block at `K = 100` (`\PermBytesK`),
`14.72 ≈ 14.7` at `K = E = 600` (`\PermBytesEpoch`); `229.6 ≈ 230` and `77.4 ≈ 77` MB/yr. -/
theorem perm_rows :
    perm 100 = 4368 / 100 ∧ near (perm 100) 43.7 0.05 ∧ near (perm 600) 14.7 0.05 ∧
      near (perm 100 * blocksPerYear / 10 ^ 6) 230 0.5 ∧
      near (perm 600 * blocksPerYear / 10 ^ 6) 77 0.5 := by
  unfold perm permBytes near blocksPerYear; norm_num

/-- **`tab:storage`, row `N = 100`, `K = 100`:** commit `334.9 ≈ 335` KB, `1.7602 ≈ 1.76` TB/yr,
ratio `7667.12 ≈ 7,667`. -/
theorem row_100 :
    near (commit 100 / 1000) 335 0.5 ∧ near (commit 100 * blocksPerYear / 10 ^ 12) 1.76 0.005 ∧
      near (ratio 100 100) 7667 0.5 := by
  unfold ratio commit perm commitBytes permBytes near blocksPerYear; norm_num

/-- **`tab:storage`, rows `N = 180`:** commit `602.82 ≈ 603` KB, `3.168 ≈ 3.17` TB/yr; ratio
`13800.82 ≈ 13,801` at `K = 100` and `40947.81 ≈ 40,948` at `K = 600`. -/
theorem row_180 :
    near (commit 180 / 1000) 603 0.5 ∧ near (commit 180 * blocksPerYear / 10 ^ 12) 3.17 0.005 ∧
      near (ratio 180 100) 13801 0.5 ∧ near (ratio 180 600) 40948 0.5 := by
  unfold ratio commit perm commitBytes permBytes near blocksPerYear; norm_num

/-- **`tab:storage`, row `N = 1,000`:** commit `3.349 ≈ 3.35` MB, `17.60 ≈ 17.6` TB/yr, ratio
`76671.25 ≈ 76,671`. -/
theorem row_1000 :
    near (commit 1000 / 10 ^ 6) 3.35 0.005 ∧ near (commit 1000 * blocksPerYear / 10 ^ 12) 17.6 0.05 ∧
      near (ratio 1000 100) 76671 0.5 := by
  unfold ratio commit perm commitBytes permBytes near blocksPerYear; norm_num

/-- **`tab:storage`, row `N = 10,000`, and `sec:epoch`:** commit `33.49 ≈ 33.5` MB (`\DasMBTenK`
33.49), `176.02` TB/yr (`\TByrTenK`), ratio `766712.45 ≈ 766,712` at `K = 100`, and exactly
`20094000000/8833 ≈ 2,274,878` at `K = E = 600` (`\RatioEpochTenK`). -/
theorem row_10000 :
    near (commit 10000 / 10 ^ 6) 33.5 0.05 ∧ near (commit 10000 / 10 ^ 6) 33.49 0.005 ∧
      near (commit 10000 * blocksPerYear / 10 ^ 12) 176.02 0.005 ∧
      near (ratio 10000 100) 766712 0.5 ∧
      ratio 10000 600 = 20094000000 / 8833 ∧ near (ratio 10000 600) 2274878 0.5 := by
  unfold ratio commit perm commitBytes permBytes near blocksPerYear; norm_num

/-! ## `sec:das`: per-block sampling bandwidth -/

/-- Bytes a sampling node downloads per block: the `2·(2k)` row and column roots once, then `s`
samples of a 512-byte share with a path of `⌈log₂ 2k⌉` 32-byte digests. -/
def dasBytes (s k : ℕ) : ℕ := s * (512 + 32 * Nat.clog 2 (2 * k)) + 2 * (2 * k) * 32

/-- **`sec:das`, `10^4` validators (`k = 266`, 306 samples): 288,640 B, "about 289 KB".** -/
theorem das_bytes_tenK : Nat.clog 2 (2 * 266) = 10 ∧ dasBytes 306 266 = 288640 := by
  constructor <;> decide +kernel

/-- **`sec:das`, 180 validators (`k = 36`, 290 samples): 218,048 B, "about 218 KB".** -/
theorem das_bytes_180 : Nat.clog 2 (2 * 36) = 7 ∧ dasBytes 290 36 = 218048 := by
  constructor <;> decide +kernel

/-! ## `lem:sampled`: the printed bit values -/

/-- **`lem:sampled`, `c = 63`: `p = 2^{-8.3 ± 0.05}`**, as `2^{-167} ≤ p^{20} ≤ 2^{-165}` with
`p = tailNum 63 32 / 3^{63}` (the binomial tail `Pr[Bin(63, 1/3) ≥ 32]`). -/
theorem committee63_bits :
    tailNum 63 32 ^ 20 * 2 ^ 165 ≤ 3 ^ (20 * 63) ∧ 3 ^ (20 * 63) ≤ tailNum 63 32 ^ 20 * 2 ^ 167 := by
  decide +kernel

/-- **`lem:sampled`, `c = 255`: `p = 2^{-25.5 ± 0.05}`.** -/
theorem committee255_bits :
    tailNum 255 128 ^ 20 * 2 ^ 509 ≤ 3 ^ (20 * 255) ∧
      3 ^ (20 * 255) ≤ tailNum 255 128 ^ 20 * 2 ^ 511 := by
  decide +kernel

/-- **`lem:sampled`, `c = 1447`: `p = 2^{-128.0 ± 0.05}`.** -/
theorem committee1447_bits :
    tailNum 1447 724 ^ 20 * 2 ^ 2559 ≤ 3 ^ (20 * 1447) ∧
      3 ^ (20 * 1447) ≤ tailNum 1447 724 ^ 20 * 2 ^ 2561 := by
  decide +kernel

end CertTowers.Storage
