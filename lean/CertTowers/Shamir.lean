import Mathlib

/-!
# Shamir sharing: a minority learns nothing, a majority reconstructs

A degree-`t` sharing of a secret `s` over a field `F` is a coefficient vector
`c : Fin (t+1) → F` with `c 0 = s`; seat `i` holds `share c (x i)` at a public point
`x i`. A committee of `n = 2t+1` seats uses distinct nonzero points (`n < |F|`).

* `share_unique`: two sharings that agree at `t+1` distinct points are equal, so any
  `t+1` seats determine the secret (the threshold is tight).
* `shamir_bijective`: for every secret, the map from the `t` random coefficients to the
  shares of `t` seats at distinct nonzero points is a bijection.
* `shamir_privacy`: hence, for uniform coefficients, every vector of `t` shares arises
  from exactly one coefficient vector *whatever the secret*: the shares of any `t` seats
  are uniform and independent of the secret.

This is the key at rest. The coalition's view of the signing protocol (opened values,
rejected attempts) is not modelled here.
-/

namespace CertTowers.Shamir

open Finset Polynomial

variable {F : Type*} [Field F]

/-- The share at point `x` of the sharing with coefficients `c`. -/
def share {m : ℕ} (c : Fin m → F) (x : F) : F := ∑ j, c j * x ^ (j : ℕ)

/-- The sharing polynomial. -/
noncomputable def sharePoly {m : ℕ} (c : Fin m → F) : F[X] := ∑ j : Fin m, C (c j) * X ^ (j : ℕ)

theorem eval_sharePoly {m : ℕ} (c : Fin m → F) (x : F) : (sharePoly c).eval x = share c x := by
  simp [sharePoly, share, eval_finsetSum]

theorem coeff_sharePoly {m : ℕ} (c : Fin m → F) (j : Fin m) : (sharePoly c).coeff j = c j := by
  simp only [sharePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : (j : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h).symm
    simp [this]
  · simp

/-- The secret is the share at `0`. -/
theorem share_zero {t : ℕ} (c : Fin (t + 1) → F) : share c 0 = c 0 := by
  simp [share, Fin.sum_univ_succ]

/-- **Reconstruction (tightness).** Sharings of degree `t` that agree at `t+1` distinct
points are equal; in particular they share the same secret. -/
theorem share_unique {t : ℕ} {x : Fin (t + 1) → F} (hx : Function.Injective x)
    {c d : Fin (t + 1) → F} (h : ∀ i, share c (x i) = share d (x i)) : c = d := by
  have hp : sharePoly c = sharePoly d := by
    refine eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin (t + 1))) hx.injOn ?_ ?_ ?_
    · simpa [sharePoly] using degree_sum_fin_lt c
    · simpa [sharePoly] using degree_sum_fin_lt d
    · intro i _
      rw [eval_sharePoly, eval_sharePoly, h i]
  funext j
  rw [← coeff_sharePoly c j, ← coeff_sharePoly d j, hp]

/-- The shares of the seats at points `x`, for secret `s` and random coefficients `a`. -/
def shares {t : ℕ} (x : Fin t → F) (s : F) (a : Fin t → F) : Fin t → F :=
  fun i => share (Fin.cons s a : Fin (t + 1) → F) (x i)

/-- For every secret, random coefficients and the shares of `t` seats at distinct nonzero
points are in bijection. -/
theorem shamir_bijective [Finite F] {t : ℕ} {x : Fin t → F} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (s : F) : Function.Bijective (shares x s) := by
  refine Finite.injective_iff_bijective.1 ?_
  intro a b hab
  let y : Fin (t + 1) → F := Fin.cons 0 x
  have hy : Function.Injective y := by
    refine Fin.cons_injective_iff.2 ⟨?_, hx⟩
    rintro ⟨i, hi⟩
    exact h0 i hi
  have hagree : ∀ i, share (Fin.cons s a : Fin (t + 1) → F) (y i) =
      share (Fin.cons s b : Fin (t + 1) → F) (y i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [y, Fin.cons_zero, share_zero]
    · simp only [y, Fin.cons_succ]
      exact congrFun hab i
  have := share_unique hy hagree
  exact (Fin.cons_inj.1 this).2

/-- **Privacy.** With uniform coefficients, every vector of `t` shares is produced by
exactly one coefficient vector, for every secret: the shares of `t` seats are uniform and
independent of the secret. -/
theorem shamir_privacy [Fintype F] [DecidableEq F] {t : ℕ} {x : Fin t → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (s : F) (z : Fin t → F) :
    (univ.filter fun a => shares x s a = z).card = 1 := by
  obtain ⟨a, ha⟩ := (shamir_bijective hx h0 s).2 z
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hb
    exact (shamir_bijective hx h0 s).1 (hb.trans ha.symm)
  · rintro rfl
    exact ha

/-- The number of share vectors consistent with a coalition's view does not depend on the
secret. -/
theorem shamir_secret_independent [Fintype F] [DecidableEq F] {t : ℕ} {x : Fin t → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (s s' : F) (z : Fin t → F) :
    (univ.filter fun a => shares x s a = z).card =
      (univ.filter fun a => shares x s' a = z).card := by
  rw [shamir_privacy hx h0 s z, shamir_privacy hx h0 s' z]

end CertTowers.Shamir
