import Mathlib

/-!
# Lemma `lem:keydist`: the sampler's abort probability

Phase `keygen` draws `5800` half-bytes and aborts when fewer than `2816 = (ℓ + k)·256` are valid,
each valid with probability `9/16` independently. The abort probability is
`Pr[Bin(5800, 9/16) < 2816] = Σ_{j < 2816} C(5800, j) 9^j 7^{5800−j} / 16^{5800}`.

`binTail` computes the numerator with an incremental binomial coefficient (`binTail_eq` proves it
equal to the binomial sum), so that the kernel evaluates it directly; `keygen_abort_bits` checks
`2^{-104.985} ≤ p ≤ 2^{-104.975}` as `2^{-20997} ≤ p^{200} ≤ 2^{-20995}`, which backs the printed
`2^{-104.98}`.
-/

open Finset

namespace CertTowers.KeyGen

/-- `(C(n, k), Σ_{j<k} C(n, j) a^j b^{n−j})`, computed incrementally. -/
def binTail (n a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let r := binTail n a b k
    (r.1 * (n - k) / (k + 1), r.2 + r.1 * a ^ k * b ^ (n - k))

theorem binTail_eq (n a b : ℕ) :
    ∀ k, binTail n a b k = (n.choose k, ∑ j ∈ range k, n.choose j * a ^ j * b ^ (n - j)) := by
  intro k
  induction k with
  | zero => simp [binTail]
  | succ k ih =>
    simp only [binTail, ih, sum_range_succ, Prod.mk.injEq, and_true]
    rw [← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

/-- **`lem:keydist`: `Pr[Bin(5800, 9/16) < 2816] = 2^{-104.98}`**, as
`2^{-20997} ≤ p^{200} ≤ 2^{-20995}` with `p = (binTail 5800 9 7 2816).2 / 16^{5800}`. -/
theorem keygen_abort_bits :
    (binTail 5800 9 7 2816).2 ^ 200 * 2 ^ 20995 ≤ 16 ^ (200 * 5800) ∧
      16 ^ (200 * 5800) ≤ (binTail 5800 9 7 2816).2 ^ 200 * 2 ^ 20997 := by
  decide +kernel

/-- The same as a statement about the binomial sum. -/
theorem keygen_abort_bits' :
    (∑ j ∈ range 2816, Nat.choose 5800 j * 9 ^ j * 7 ^ (5800 - j)) ^ 200 * 2 ^ 20995 ≤
        16 ^ (200 * 5800) ∧
      16 ^ (200 * 5800) ≤
        (∑ j ∈ range 2816, Nat.choose 5800 j * 9 ^ j * 7 ^ (5800 - j)) ^ 200 * 2 ^ 20997 := by
  have h := binTail_eq 5800 9 7 2816
  have h2 : (binTail 5800 9 7 2816).2 = ∑ j ∈ range 2816, Nat.choose 5800 j * 9 ^ j * 7 ^ (5800 - j) := by
    rw [h]
  rw [← h2]; exact keygen_abort_bits

end CertTowers.KeyGen
