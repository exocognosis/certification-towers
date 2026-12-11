import Mathlib
import CertTowers.Custody

/-!
# `thm:minority`(a) for the whole key vector

Every coefficient `c ∈ ι` of the key `(s₁, s₂)` (`ι` indexes its coefficients, `|ι| = 2816` for
ML-DSA-65) is held as its own degree-`(s + r)` Shamir sharing, with its own uniform randomness
`a c : Fin (s + r) → F`. A coalition of `s` seats at distinct nonzero points sees, for every
coefficient, its `s` shares.

* `shamir_privacy_key`: for every key and every view `z : ι → Fin s → F`, exactly
  `(|F|^r)^|ι|` randomness tuples produce it (`r = t − s`; one coefficient is
  `shamir_privacy_minority`).
* `shamir_key_independent`: hence the count does not depend on the key.
* `key_view_indep`: for any distribution `μ` of the key and any event `E` on keys (for instance
  an event on the public `t = A s₁ + s₂`, a function of the key), with uniform randomness,
  `Pr[key ∈ E ∧ view = z] = Pr[key ∈ E] · |F|^{−s|ι|}`: the view is uniform and independent of
  the key and of everything computed from it.
-/

open Finset

namespace CertTowers.MinorityKey

open CertTowers.Shamir CertTowers.Custody

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coalition's view of the key: for every coefficient `c`, its shares at the `s` points `x`
of the sharing with secret `sec c` and randomness `a c`. -/
def view {s r : ℕ} (x : Fin s → F) (sec : ι → F) (a : ι → Fin (s + r) → F) : ι → Fin s → F :=
  fun c i => share (Fin.cons (sec c) (a c) : Fin (s + r + 1) → F) (x i)

/-- **`thm:minority`(a), key vector.** With independent sharings per coefficient, for every key
`sec` and every view `z` of a coalition of `s` seats at distinct nonzero points, exactly
`(|F|^r)^|ι|` randomness tuples produce `z`. -/
theorem shamir_privacy_key {s r : ℕ} {x : Fin s → F} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (sec : ι → F) (z : ι → Fin s → F) :
    (univ.filter fun a : ι → Fin (s + r) → F => view x sec a = z).card =
      (Fintype.card F ^ r) ^ Fintype.card ι := by
  have heq : (univ.filter fun a : ι → Fin (s + r) → F => view x sec a = z) =
      Fintype.piFinset fun c => univ.filter fun b : Fin (s + r) → F =>
        (fun i => share (Fin.cons (sec c) b : Fin (s + r + 1) → F) (x i)) = z c := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact funext_iff
  rw [heq, Fintype.card_piFinset]
  simp only [shamir_privacy_minority hx h0, prod_const, card_univ]

/-- **`thm:minority`(a), key vector: independence of the key.** -/
theorem shamir_key_independent {s r : ℕ} {x : Fin s → F} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (sec sec' : ι → F) (z : ι → Fin s → F) :
    (univ.filter fun a : ι → Fin (s + r) → F => view x sec a = z).card =
      (univ.filter fun a : ι → Fin (s + r) → F => view x sec' a = z).card := by
  rw [shamir_privacy_key hx h0, shamir_privacy_key hx h0]

/-- **`thm:minority`(a), key vector, as a probability statement.** Let the key have any weights
`μ` and the randomness be uniform. For every event `E` on keys and every view `z`,
`Pr[key ∈ E ∧ view = z] = Pr[key ∈ E] · |F|^{−s|ι|}`. Taking `E` the preimage of a set of
public keys `t = A s₁ + s₂` gives independence from `t` as well. -/
theorem key_view_indep {s r : ℕ} {x : Fin s → F} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (μ : (ι → F) → ℝ) (E : Finset (ι → F)) (z : ι → Fin s → F) :
    ∑ sec ∈ E, μ sec *
        ((univ.filter fun a : ι → Fin (s + r) → F => view x sec a = z).card /
          (Fintype.card F : ℝ) ^ ((s + r) * Fintype.card ι)) =
      (∑ sec ∈ E, μ sec) * (1 / (Fintype.card F : ℝ) ^ (s * Fintype.card ι)) := by
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_mul]
  refine sum_congr rfl fun sec _ => ?_
  rw [shamir_privacy_key hx h0]
  congr 1
  push_cast
  rw [← pow_mul, add_mul, pow_add]
  field_simp
