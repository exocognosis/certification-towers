/-
Hyper-invertibility of the Lagrange extraction matrix, used by Lemmas 1 and 5 of
`docs/cryptography/malicious-committee-security.md`.

MP-SPDZ (`Protocols/Shamir.hpp`, `get_hyper`) extracts random sharings with the matrix
`M[i][j] = ∏_{k≠j} (n + i − k)/(j − k)`: the Lagrange basis on the nodes `0, …, n − 1`,
evaluated at the points `n + i`. The committee proofs need every square submatrix of it to be
invertible (Lemma 1 uses rows of corrupt kings against honest dealers' columns; Lemma 5 uses
`n − t` columns).

* `extract a b`: the matrix `L_j(b_i)` for nodes `a` and points `b`, over any field.
* `extract_apply`: its entries are `∏_{k≠j} (b_i − a_k)/(a_j − a_k)`, MP-SPDZ's formula.
* `submatrix_det_ne_zero`: **every square submatrix is invertible**, for distinct nodes, distinct
  points, and no point equal to a node. Proof: a kernel vector `w` of the submatrix on rows `R`
  and columns `C` extends by zeros to node values `r`; the interpolating polynomial of `r` has
  degree `< n` and vanishes at the `n − k` nodes outside `C` and at the `k` points `b ∘ R`, so it
  is zero, and so is `w`.
* `mpspdz_hyper_invertible`: the instance over `Z_q` with nodes `0, …, n − 1` and points
  `n, …, n + m − 1`, whenever `n + m ≤ q`.
* `labelled_hyper_invertible`: any injective labelling of the `n + m` nodes and points, over any
  field; the patched matrix over GF(2⁸) for binary circuits.
-/
import Mathlib

open Polynomial Finset

namespace LatticeAggregator.HyperInvertible

variable {F : Type*} [Field F] {n m : ℕ}

/-- `L_j(b_i)`: the Lagrange basis on the nodes `a`, evaluated at the points `b`. -/
noncomputable def extract (a : Fin n → F) (b : Fin m → F) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j => (Lagrange.basis univ a j).eval (b i)

/-- The entries are MP-SPDZ's `∏_{k≠j} (b_i − a_k) / (a_j − a_k)`. -/
theorem extract_apply (a : Fin n → F) (b : Fin m → F) (i : Fin m) (j : Fin n) :
    extract a b i j = ∏ k ∈ univ.erase j, (b i - a k) * (a j - a k)⁻¹ := by
  simp only [extract, Matrix.of_apply, Lagrange.basis, Lagrange.basisDivisor, eval_prod,
    eval_mul, eval_C, eval_sub, eval_X]
  apply prod_congr rfl
  intro k _
  ring

/-- The kernel of a square submatrix is trivial. -/
theorem submatrix_mulVec_eq_zero (a : Fin n → F) (ha : Function.Injective a) (b : Fin m → F)
    (hb : Function.Injective b) (hab : ∀ i j, b i ≠ a j) {k : ℕ} (R : Fin k → Fin m)
    (hR : Function.Injective R) (C : Fin k → Fin n) (hC : Function.Injective C)
    (w : Fin k → F) (hw : ((extract a b).submatrix R C).mulVec w = 0) : w = 0 := by
  classical
  -- extend `w` by zeros to the nodes
  let r : Fin n → F := fun j => ∑ l, if C l = j then w l else 0
  have hr_col : ∀ l, r (C l) = w l := by
    intro l
    simp only [r, hC.eq_iff]
    rw [sum_ite_eq']
    simp
  have hr_out : ∀ j, (∀ l, C l ≠ j) → r j = 0 := by
    intro j hj
    simp only [r]
    exact sum_eq_zero fun l _ => by simp [hj l]
  have hinj : Set.InjOn a (univ : Finset (Fin n)) := ha.injOn
  let p := Lagrange.interpolate univ a r
  have hdeg : p.degree < (univ : Finset (Fin n)).card := Lagrange.degree_interpolate_lt r hinj
  have hnode : ∀ j, p.eval (a j) = r j := fun j =>
    Lagrange.eval_interpolate_at_node r hinj (mem_univ j)
  have hpoint : ∀ i, p.eval (b (R i)) = 0 := by
    intro i
    have h := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at h
    simp only [p, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
    simp only [r, sum_mul]
    rw [sum_comm]
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro l _
    rw [sum_eq_single (C l)]
    · simp [extract, mul_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  -- the roots: nodes outside the columns, and the rows' points
  let out := univ.filter (fun j : Fin n => ∀ l, C l ≠ j)
  let S := out.image a ∪ univ.image (fun i => b (R i))
  have hkn : k ≤ n := by
    simpa using Fintype.card_le_of_injective C hC
  have hout : out.card = n - k := by
    have : out = univ \ univ.image C := by
      ext j; simp [out]
    rw [this, card_univ_sdiff, card_image_of_injective _ hC]
    simp
  have hdisj : Disjoint (out.image a) (univ.image (fun i => b (R i))) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx hx'
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨i, _, hi⟩ := hx'
    exact hab (R i) j hi
  have hcard : S.card = n := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ ha, hout,
      card_image_of_injective (f := fun i => b (R i)) _ (hb.comp hR)]
    simp
    omega
  have hp0 : p = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · rw [hcard]; simpa using hdeg
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        rw [hnode]
        exact hr_out j (mem_filter.mp hj).2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact hpoint i
  funext l
  rw [← hr_col l, ← hnode (C l), hp0]
  simp

/-- **Every square submatrix of the extraction matrix is invertible.** -/
theorem submatrix_det_ne_zero (a : Fin n → F) (ha : Function.Injective a) (b : Fin m → F)
    (hb : Function.Injective b) (hab : ∀ i j, b i ≠ a j) {k : ℕ} (R : Fin k → Fin m)
    (hR : Function.Injective R) (C : Fin k → Fin n) (hC : Function.Injective C) :
    ((extract a b).submatrix R C).det ≠ 0 := by
  classical
  have hinj : Function.Injective ((extract a b).submatrix R C).mulVec := by
    intro w w' h
    have h0 : ((extract a b).submatrix R C).mulVec (w - w') = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (submatrix_mulVec_eq_zero a ha b hb hab R hR C hC _ h0)
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero

/-- **MP-SPDZ's matrix over `Z_q`.** Nodes `0, …, n − 1`, points `n, …, n + m − 1`; every square
submatrix is invertible when `n + m ≤ q`. With `m = n` this is the `get_randoms(G, 0)` matrix of
Lemma 1, and with `m = n − t` the coin matrix of Lemma 5. -/
theorem mpspdz_hyper_invertible {q : ℕ} [Fact q.Prime] (hq : n + m ≤ q) {k : ℕ}
    (R : Fin k → Fin m) (hR : Function.Injective R) (C : Fin k → Fin n)
    (hC : Function.Injective C) :
    ((extract (fun j : Fin n => ((j : ℕ) : ZMod q))
        (fun i : Fin m => ((n + (i : ℕ) : ℕ) : ZMod q))).submatrix R C).det ≠ 0 := by
  have cast_inj : ∀ x y : ℕ, x < q → y < q → ((x : ZMod q) = y) → x = y := by
    intro x y hx hy h
    have := (ZMod.natCast_eq_natCast_iff' x y q).mp h
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  apply submatrix_det_ne_zero _ _ _ _ _ R hR C hC
  · intro x y h
    exact Fin.ext (cast_inj _ _ (by omega) (by omega) h)
  · intro x y h
    have := cast_inj _ _ (by omega) (by omega) h
    exact Fin.ext (by omega)
  · intro i j h
    have := cast_inj _ _ (by omega) (by omega) h
    omega

/-- **Any injective labelling of the points, over any field.** Nodes `ι 0, …, ι (n − 1)` and
points `ι n, …, ι (n + m − 1)`. This is the matrix of `mpc/mp-spdz-patches/shamir-hyper-field.patch`
(differences taken in the field, the `n + m` labels checked distinct at run time), with `ι` MP-SPDZ's
map from integers to the field: in particular over GF(2⁸) for binary circuits, where the unpatched
matrix (integer differences cast to the field) is not hyper-invertible. -/
theorem labelled_hyper_invertible (ι : Fin (n + m) → F) (hι : Function.Injective ι) {k : ℕ}
    (R : Fin k → Fin m) (hR : Function.Injective R) (C : Fin k → Fin n)
    (hC : Function.Injective C) :
    ((extract (fun j : Fin n => ι (Fin.castAdd m j))
        (fun i : Fin m => ι (Fin.natAdd n i))).submatrix R C).det ≠ 0 := by
  apply submatrix_det_ne_zero _ _ _ _ _ R hR C hC
  · intro x y h
    have := congrArg Fin.val (hι h)
    exact Fin.ext (by simpa using this)
  · intro x y h
    have := congrArg Fin.val (hι h)
    exact Fin.ext (by simpa using this)
  · intro i j h
    have := congrArg Fin.val (hι h)
    simp at this
    omega

end LatticeAggregator.HyperInvertible
