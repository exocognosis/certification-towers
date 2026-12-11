/-
Lemma `lem:privacy` (subthreshold share privacy), LNCS preprint `paper.tex`.

A `(t, n)` Shamir sharing of `s` over a field `F` uses `f(X) = s + f_1 X + … + f_{t-1} X^{t-1}`.
For a corrupt set `C` of `k ≤ t − 1` parties we split the `t − 1` random coefficients into the
first `k` (`c`) and the remaining `r = t − 1 − k` (`d`), so `(c, d)` ranges over `F^{t-1}`.

* `gmap_bijective`: for `k` distinct NONZERO points, `c ↦ (∑_i c_i x_j^{i+1})_j` is bijective
  (matrix = `diag(x) · Vandermonde(x)`). Same argument as the leaf-replacement lemma of the
  custody-trees formalization, here for any `k`.
* `fiber_card`: **Lemma `lem:privacy`.** Over a finite field, for every secret `s` and every
  view `w ∈ F^k`, exactly `|F|^r` coefficient vectors produce it. Hence the view is uniform on
  `F^k` and independent of `s` (`privacy`). The paper states `|C| = t − 1` in the proof; any
  `|C| ≤ t − 1` is covered.
* `fiber_card_vec`: "the same holds coefficient-wise for `R_q`": a secret in `F^m` (e.g. the
  `256` coefficients of an `R_q` element, or `256ℓ` for a vector) shared by independent
  polynomials, one per coordinate, has every view hit by exactly `(|F|^r)^m` choices.
* `share_zero`: nonzero points are necessary: the share at `x = 0` is the secret itself.
* `xcoord`: the code's map `ValidatorId ↦ validator.0.wrapping_add(1)` (`src/backend/real.rs`,
  `src/crypto/feldman_vss.rs`). `xcoord_wrap`: `ValidatorId(65535)` gets point `0`.
  `xcoord_ok`: every other id gets a nonzero point, distinct ids get distinct points in
  `ZMod 8380417`, so `privacy_mldsa` applies to any corrupt set avoiding id `65535`.
-/
import Mathlib

open Finset

namespace LatticeAggregator.Shamir

variable {F : Type*} [Field F] {k r : ℕ}

/-- `f(x) = s + ∑_{i<k} c_i x^{i+1} + ∑_{j<r} d_j x^{k+j+1}`. -/
def share (s : F) (c : Fin k → F) (d : Fin r → F) (x : F) : F :=
  s + ∑ i, c i * x ^ ((i : ℕ) + 1) + ∑ j, d j * x ^ (k + (j : ℕ) + 1)

/-- The low part `c ↦ ∑_i c_i x^{i+1}`. -/
def low (c : Fin k → F) (x : F) : F := ∑ i, c i * x ^ ((i : ℕ) + 1)

theorem share_eq (s : F) (c : Fin k → F) (d : Fin r → F) (x : F) :
    share s c d x = low c x + (s + ∑ j, d j * x ^ (k + (j : ℕ) + 1)) := by
  simp only [share, low]; ring

/-- Nonzero points are necessary: the share at `0` is the secret. -/
theorem share_zero (s : F) (c : Fin k → F) (d : Fin r → F) : share s c d 0 = s := by
  simp [share]

/-- The matrix of `c ↦ (low c (x_j))_j`: entry `(j, i)` is `x_j^{i+1}`. -/
def gmat (xs : Fin k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun j i => xs j ^ ((i : ℕ) + 1)

theorem gmat_eq (xs : Fin k → F) :
    gmat xs = Matrix.diagonal xs * Matrix.vandermonde xs := by
  ext j i
  simp [gmat, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ]; ring

theorem gmat_mulVec (xs : Fin k → F) (c : Fin k → F) (j : Fin k) :
    (gmat xs).mulVec c j = low c (xs j) := by
  simp only [gmat, Matrix.mulVec, dotProduct, low, Matrix.of_apply]
  apply sum_congr rfl; intro i _; ring

theorem gmat_det_ne_zero (xs : Fin k → F) (hinj : Function.Injective xs)
    (hnz : ∀ j, xs j ≠ 0) : (gmat xs).det ≠ 0 := by
  rw [gmat_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr fun j _ => hnz j
  · apply prod_ne_zero_iff.mpr
    intro i _
    apply prod_ne_zero_iff.mpr
    intro j hj
    have hij : i < j := by simpa using hj
    exact sub_ne_zero.mpr fun h => (ne_of_lt hij) (hinj h).symm

/-- For `k` distinct nonzero points the low part `c ↦ (low c (x_j))_j` is bijective. -/
theorem gmap_bijective (xs : Fin k → F) (hinj : Function.Injective xs) (hnz : ∀ j, xs j ≠ 0) :
    Function.Bijective (fun c : Fin k → F => fun j => low c (xs j)) := by
  have hu : IsUnit (gmat xs) := by
    rw [Matrix.isUnit_iff_isUnit_det]; exact (gmat_det_ne_zero xs hinj hnz).isUnit
  have hfun : (fun c : Fin k → F => fun j => low c (xs j)) = (gmat xs).mulVec := by
    funext c j; rw [gmat_mulVec]
  rw [hfun]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

/-- **Lemma `lem:privacy`, counting form.** Over a finite field, for every secret `s`, every
`k ≤ t − 1` distinct nonzero points and every view `w ∈ F^k`, exactly `|F|^r` choices of the
`t − 1 = k + r` random coefficients produce the view `w`. -/
theorem fiber_card [Fintype F] [DecidableEq F] (s : F) (xs : Fin k → F)
    (hinj : Function.Injective xs) (hnz : ∀ j, xs j ≠ 0) (w : Fin k → F) :
    Fintype.card {p : (Fin k → F) × (Fin r → F) // ∀ j, share s p.1 p.2 (xs j) = w j}
      = Fintype.card F ^ r := by
  set G := Equiv.ofBijective _ (gmap_bijective xs hinj hnz) with hG
  let rest : (Fin r → F) → Fin k → F :=
    fun d j => w j - (s + ∑ i, d i * xs j ^ (k + (i : ℕ) + 1))
  let e : {p : (Fin k → F) × (Fin r → F) // ∀ j, share s p.1 p.2 (xs j) = w j} ≃ (Fin r → F) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(G.symm (rest d), d), by
        intro j
        have h := congrFun (G.apply_symm_apply (rest d)) j
        simp only [hG, Equiv.ofBijective_apply] at h
        rw [share_eq, h]; simp [rest]⟩
      left_inv := fun p => by
        obtain ⟨⟨c, d⟩, hp⟩ := p
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        apply G.injective
        rw [Equiv.apply_symm_apply]
        funext j
        have := hp j
        rw [share_eq] at this
        simp only [hG, Equiv.ofBijective_apply, rest]
        rw [← this]; ring
      right_inv := fun d => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- **Lemma `lem:privacy`.** The view of `k ≤ t − 1` parties is uniform and independent of the
secret: any two (secret, view) pairs have the same number of preimages. -/
theorem privacy [Fintype F] [DecidableEq F] (xs : Fin k → F) (hinj : Function.Injective xs)
    (hnz : ∀ j, xs j ≠ 0) (s s' : F) (w w' : Fin k → F) :
    Fintype.card {p : (Fin k → F) × (Fin r → F) // ∀ j, share s p.1 p.2 (xs j) = w j}
      = Fintype.card {p : (Fin k → F) × (Fin r → F) // ∀ j, share s' p.1 p.2 (xs j) = w' j} := by
  rw [fiber_card s xs hinj hnz w, fiber_card s' xs hinj hnz w']

/-- **Coefficient-wise version** (secrets in `F^m`, e.g. `R_q` elements or vectors of them,
each coordinate shared by its own polynomial): every view has exactly `(|F|^r)^m` preimages,
whatever the secret. -/
theorem fiber_card_vec [Fintype F] [DecidableEq F] {m : ℕ} (S : Fin m → F) (xs : Fin k → F)
    (hinj : Function.Injective xs) (hnz : ∀ j, xs j ≠ 0) (W : Fin m → Fin k → F) :
    Fintype.card {P : Fin m → (Fin k → F) × (Fin r → F) //
        ∀ l j, share (S l) (P l).1 (P l).2 (xs j) = W l j}
      = (Fintype.card F ^ r) ^ m := by
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun l (p : (Fin k → F) × (Fin r → F)) =>
    ∀ j, share (S l) p.1 p.2 (xs j) = W l j)), Fintype.card_pi]
  simp only [fiber_card (S _) xs hinj hnz (W _), prod_const, card_univ, Fintype.card_fin]

/-! ### The code's evaluation points -/

/-- `x_coordinate_for`: `validator.0.wrapping_add(1)` on `u16`. -/
def xcoord (id : ℕ) : ℕ := (id + 1) % 2 ^ 16

/-- **Finding.** `ValidatorId(65535)` is mapped to the evaluation point `0`, whose share is the
secret (`share_zero`). -/
theorem xcoord_wrap : xcoord 65535 = 0 := by decide

/-- The ML-DSA modulus `q = 8380417` is prime. -/
theorem q_prime : Nat.Prime 8380417 := by norm_num

instance : Fact (Nat.Prime 8380417) := ⟨q_prime⟩

/-- For ids `< 65535` the code's points are nonzero in `Z_q`. -/
theorem xcoord_ne_zero {id : ℕ} (h : id < 65535) : ((xcoord id : ℕ) : ZMod 8380417) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]  -- `q ∣ id + 1` is impossible for `0 < id + 1 < q`
  unfold xcoord
  rw [Nat.mod_eq_of_lt (by omega)]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- For ids `< 65535` the code's points are distinct in `Z_q`. -/
theorem xcoord_inj {a b : ℕ} (ha : a < 65535) (hb : b < 65535)
    (h : ((xcoord a : ℕ) : ZMod 8380417) = ((xcoord b : ℕ) : ZMod 8380417)) : a = b := by
  unfold xcoord at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- **Lemma `lem:privacy` at the code's points.** Over `Z_q`, the shares of any `k ≤ t − 1`
distinct validators, none with id `65535`, are uniform and independent of the secret. -/
theorem privacy_mldsa (ids : Fin k → ℕ) (hinj : Function.Injective ids)
    (hlt : ∀ j, ids j < 65535) (s s' : ZMod 8380417) (w w' : Fin k → ZMod 8380417) :
    Fintype.card {p : (Fin k → ZMod 8380417) × (Fin r → ZMod 8380417) //
        ∀ j, share s p.1 p.2 ((xcoord (ids j) : ℕ) : ZMod 8380417) = w j}
      = Fintype.card {p : (Fin k → ZMod 8380417) × (Fin r → ZMod 8380417) //
        ∀ j, share s' p.1 p.2 ((xcoord (ids j) : ℕ) : ZMod 8380417) = w' j} :=
  privacy (fun j => ((xcoord (ids j) : ℕ) : ZMod 8380417))
    (fun a b h => hinj (xcoord_inj (hlt a) (hlt b) h)) (fun j => xcoord_ne_zero (hlt j)) s s' w w'

end LatticeAggregator.Shamir
