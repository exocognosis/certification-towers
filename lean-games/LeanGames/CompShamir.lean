import LeanGames.CompH3
import Mathlib.LinearAlgebra.Lagrange

/-!
# `thm:minority`(a): Shamir sharing is a perfect scheme (`PerfPriv`)

Restated from `CertTowers.Shamir` / `CertTowers.Custody` (a different Mathlib; not importable):

* `share_unique`: degree-`t` sharings agreeing at `t+1` distinct points are equal;
* `shamir_bijective`: for every secret, the `t` random coefficients and the shares of `t` seats at
  distinct nonzero points are in bijection (`shamir_privacy` of `CertTowers`);
* `perfPriv_shamir`: degree-`t` Shamir over `n ≥ t` seats, authorized = more than `t` seats, is a
  perfect scheme in the sense of `PerfPriv` (the view of at most `t` seats is independent of the
  secret: `shamir_privacy_minority`, `shamir_secret_independent_minority`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp Finset Polynomial
open scoped ENNReal

namespace LeanGames.Comp.Shamir

variable {F : Type} [Field F]

/-- The share at point `y` of the sharing with coefficients `c`. -/
def share {m : ℕ} (c : Fin m → F) (y : F) : F := ∑ j, c j * y ^ (j : ℕ)

/-- The sharing polynomial. -/
noncomputable def sharePoly {m : ℕ} (c : Fin m → F) : F[X] := ∑ j : Fin m, C (c j) * X ^ (j : ℕ)

lemma eval_sharePoly {m : ℕ} (c : Fin m → F) (y : F) : (sharePoly c).eval y = share c y := by
  simp [sharePoly, share, eval_finsetSum]

lemma coeff_sharePoly {m : ℕ} (c : Fin m → F) (j : Fin m) : (sharePoly c).coeff j = c j := by
  simp only [sharePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : (j : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h).symm
    simp [this]
  · simp

lemma share_zero {t : ℕ} (c : Fin (t + 1) → F) : share c 0 = c 0 := by
  simp [share, Fin.sum_univ_succ]

/-- **Reconstruction.** Degree-`t` sharings agreeing at `t+1` distinct points are equal. -/
theorem share_unique {t : ℕ} {y : Fin (t + 1) → F} (hy : Function.Injective y)
    {c d : Fin (t + 1) → F} (h : ∀ i, share c (y i) = share d (y i)) : c = d := by
  have hp : sharePoly c = sharePoly d := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin (t + 1))) hy.injOn ?_ ?_ ?_
    · simpa [sharePoly] using degree_sum_fin_lt c
    · simpa [sharePoly] using degree_sum_fin_lt d
    · intro i _
      rw [eval_sharePoly, eval_sharePoly, h i]
  funext j
  rw [← coeff_sharePoly c j, ← coeff_sharePoly d j, hp]

/-- The shares at points `y` of secret `s` with random coefficients `a`. -/
def shares {t : ℕ} (y : Fin t → F) (s : F) (a : Fin t → F) : Fin t → F :=
  fun i => share (Fin.cons s a : Fin (t + 1) → F) (y i)

/-- **`shamir_privacy` (`thm:minority`(a)).** For every secret, the coefficients and the shares of
`t` seats at distinct nonzero points are in bijection. -/
theorem shamir_bijective [Finite F] {t : ℕ} {y : Fin t → F} (hy : Function.Injective y)
    (h0 : ∀ i, y i ≠ 0) (s : F) : Function.Bijective (shares y s) := by
  refine Finite.injective_iff_bijective.1 ?_
  intro a b hab
  let y' : Fin (t + 1) → F := Fin.cons 0 y
  have hy' : Function.Injective y' := by
    refine Fin.cons_injective_iff.2 ⟨?_, hy⟩
    rintro ⟨i, hi⟩
    exact h0 i hi
  have hagree : ∀ i, share (Fin.cons s a : Fin (t + 1) → F) (y' i) =
      share (Fin.cons s b : Fin (t + 1) → F) (y' i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [y', Fin.cons_zero, share_zero]
    · simp only [y', Fin.cons_succ]
      exact congrFun hab i
  exact (Fin.cons_inj.1 (share_unique hy' hagree)).2

variable [Fintype F] [DecidableEq F] [SampleableType F]

/-- Degree-`t` Shamir dealing to `n` seats at points `x`. -/
def deal {n t : ℕ} (x : Fin n → F) (s : F) : ProbComp (Fin n → F) :=
  (fun a i => share (Fin.cons s a : Fin (t + 1) → F) (x i)) <$> ($ᵗ (Fin t → F))

/-- Authorized: more than `t` seats. -/
def auth {n : ℕ} (t : ℕ) (T : Finset (Fin n)) (_ : Fin n → F) : Bool := decide (t < #T)

/-- The corrupt seats' shares. -/
def see {n : ℕ} (T : Finset (Fin n)) (d : Fin n → F) : Fin n → Option F :=
  fun i => if i ∈ T then some (d i) else none

/-- **Shamir is a perfect scheme (`thm:minority`(a) for degree-`t` Shamir with at most `t` corrupt
seats).** For seats at distinct nonzero points and `t ≤ n`, the sharing `(deal, auth, see)` with
authorized = "more than `t` seats" satisfies `PerfPriv`.

Differences from the paper: one field element is shared (the key's sharing is coordinatewise with
independent coefficients, not modelled); seats stand for validators (each seat one validator). -/
theorem perfPriv_shamir {n t : ℕ} (x : Fin n → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (htn : t ≤ n) :
    PerfPriv (Sec := F) (deal (t := t) x) (auth t) see := by
  intro T s
  by_cases hT : t < #T
  · have hw : wview (auth (F := F) t) see T = fun _ => none := by
      funext d; simp [wview, auth, hT]
    rw [hw]
    exact (EvalDistEq.map_const _ _).trans (EvalDistEq.map_const _ _).symm
  · obtain ⟨T', hTT', -, hT'⟩ := Finset.exists_subsuperset_card_eq (subset_univ T)
      (not_lt.1 hT) (by simpa using htn)
    let e := T'.orderIsoOfFin hT'
    let y : Fin t → F := fun i => x (e i)
    have hy : Function.Injective y := fun i j h =>
      e.injective (Subtype.ext (hx h))
    have hy0 : ∀ i, y i ≠ 0 := fun i => h0 _
    let g : (Fin t → F) → Option (Fin n → Option F) := fun v => some fun i =>
      if h : i ∈ T then some (v (e.symm ⟨i, hTT' h⟩)) else none
    have hw : ∀ sec : F, wview (auth (F := F) t) see T <$> deal (t := t) x sec =
        g <$> (shares y sec <$> ($ᵗ (Fin t → F))) := by
      intro sec
      simp only [deal, Functor.map_map]
      congr 1
      funext a
      simp only [wview, auth, hT, decide_false, Bool.false_eq_true, ↓reduceIte, g,
        Option.some.injEq]
      funext i
      simp only [see, shares, y]
      split_ifs with hi
      · simp
      · rfl
    rw [hw s, hw 0]
    exact evalDistEq_map ((SampleableType.map_uniformSample_evalDistEq_of_bijective
      (shamir_bijective hy hy0 s)).trans (SampleableType.map_uniformSample_evalDistEq_of_bijective (shamir_bijective hy hy0 0)).symm) g

end LeanGames.Comp.Shamir
