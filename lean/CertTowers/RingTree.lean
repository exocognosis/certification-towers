import CertTowers.Negacyclic
import CertTowers.Tree
import CertTowers.Tail

/-!
# Cascade domination for aggregation trees in `ℤ[X]/(X^d + 1)`

`tree_bound` is proved for an abstract signed-sum tree (`treeVal`): coefficient
`j` of a node is `Σ_c Σ_{t ∈ P_c} ε_{c,t} · sg(j,t) · Y_c[sh(j,t)]`.
`negacyclic_coeff` (step 1) shows that a product in `ℤ[X]/(X^d + 1)` has
coefficients of exactly that form. This file composes the two.

The ring tree. A leaf carries an integer polynomial of degree `< d`. A node at
height `h+1` computes the canonical representative of `Σ_c w_c · Y_c` modulo
`X^d + 1`, where `w_c = Σ_{t ∈ P_c} ±X^t` has support `P_c ⊆ {0,…,d-1}` of size
`α` and uniform signs: an element of `T_α`. `ring_tree_bound` is Theorem
`cascade domination` for these aggregates, with no abstract model in between:
for every height, every leaf assignment with coefficients bounded by `β`, and
every coefficient `j < d`,

  `E[Y[j]^{2p}] ≤ (2p-1)!! σ_{h+1}^{2p} E[Z^p]`.
-/

namespace CertTowers

open Polynomial Finset

/-- An integer sign. -/
def isgn (b : Bool) : ℤ := if b then 1 else -1

theorem isgn_cast (b : Bool) : ((isgn b : ℤ) : ℝ) = sgn b := by
  cases b <;> simp [isgn, sgn]

/-- The weight `Σ_{t ∈ S} ±X^t`, an element of `T_{|S|}`. -/
noncomputable def wpoly {d : ℕ} (S : Finset (Fin d)) (e : Fin d → Bool) : ℤ[X] :=
  ∑ t ∈ S, C (isgn (e t)) * X ^ (t : ℕ)

/-- The negacyclic modulus `X^d + 1`. -/
noncomputable abbrev negMod (d : ℕ) : ℤ[X] := X ^ d + C 1

theorem natDegree_lt_of_coeff {d : ℕ} (hd : 0 < d) {p : ℤ[X]}
    (h : ∀ m, d ≤ m → p.coeff m = 0) : p.natDegree < d := by
  have := (natDegree_le_iff_coeff_eq_zero (p := p) (n := d - 1)).2
    (fun N hN => h N (by omega))
  omega

theorem wpoly_coeff {d : ℕ} (S : Finset (Fin d)) (e : Fin d → Bool) (t : Fin d) :
    (wpoly S e).coeff t = if t ∈ S then isgn (e t) else 0 := by
  simp only [wpoly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
  rw [Finset.sum_ite_eq]

theorem wpoly_coeff_ge {d : ℕ} (S : Finset (Fin d)) (e : Fin d → Bool) (m : ℕ) (hm : d ≤ m) :
    (wpoly S e).coeff m = 0 := by
  simp only [wpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun t _ => by simp [show m ≠ (t : ℕ) by omega]

theorem wpoly_natDegree {d : ℕ} (hd : 0 < d) (S : Finset (Fin d)) (e : Fin d → Bool) :
    (wpoly S e).natDegree < d :=
  natDegree_lt_of_coeff hd (wpoly_coeff_ge S e)

theorem modByMonic_natDegree {d : ℕ} (hd : 0 < d) (p : ℤ[X]) :
    (p %ₘ negMod d).natDegree < d := by
  have hm : (negMod d).Monic := monic_X_pow_add_C 1 (by omega)
  have hdeg : (p %ₘ negMod d).degree < d := by
    have := degree_modByMonic_lt p hm
    rwa [negMod, degree_X_pow_add_C hd] at this
  exact natDegree_lt_of_coeff hd fun m hm' =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hm'))

theorem sum_modByMonic {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (q : ℤ[X]) :
    (∑ c ∈ s, f c) %ₘ q = ∑ c ∈ s, f c %ₘ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_modByMonic, ih]

variable {F : ℕ → ℕ} {ΩP : Type}

/-- The value of a ring aggregation tree of height `h`: a leaf is its input; a
node is `(Σ_c w_c · Y_c) mod (X^d + 1)`. Leaf inputs are indexed by path. -/
noncomputable def ringVal (d : ℕ) (P : ΩP → Finset (Fin d)) :
    (h : ℕ) → (List ℕ → ℤ[X]) → TreeΩ F ΩP (Fin d) h → ℤ[X]
  | 0, x, _ => x []
  | h + 1, x, ω =>
      (∑ c : Fin (F h),
        wpoly (P (ω.1 c).1) (fun t => ω.2 (c, t)) *
          ringVal d P h (fun path => x (c.val :: path)) (ω.1 c).2) %ₘ negMod d

/-- The shift and sign of the negacyclic wrap: `X^t · X^{(j-t) mod d}` is
`+X^j` if `t ≤ j` and `-X^j` otherwise. -/
def negSh {d : ℕ} (hd : 0 < d) (j t : Fin d) : Fin d :=
  ⟨((j : ℕ) + d - t) % d, Nat.mod_lt _ hd⟩

def negSg {d : ℕ} (j t : Fin d) : ℝ := if (t : ℕ) ≤ j then 1 else -1

theorem negSg_sq {d : ℕ} (j t : Fin d) : negSg j t ^ 2 = 1 := by
  unfold negSg; split_ifs <;> norm_num

theorem ringVal_natDegree (d : ℕ) (hd : 0 < d) (P : ΩP → Finset (Fin d)) :
    ∀ (h : ℕ) (x : List ℕ → ℤ[X]), (∀ path, (x path).natDegree < d) →
      ∀ ω, (ringVal (F := F) d P h x ω).natDegree < d
  | 0, _, hx, _ => hx []
  | _ + 1, _, _, _ => modByMonic_natDegree hd _

/-- **Composition of step 1 with the signed-sum model.** Every coefficient of a
ring aggregation tree is the `treeVal` of the same randomness, with the
negacyclic shift and sign. -/
theorem ringVal_coeff (d : ℕ) (hd : 0 < d) (P : ΩP → Finset (Fin d)) :
    ∀ (h : ℕ) (x : List ℕ → ℤ[X]), (∀ path, (x path).natDegree < d) →
      ∀ (ω : TreeΩ F ΩP (Fin d) h) (j : Fin d),
        (((ringVal d P h x ω).coeff j : ℤ) : ℝ) =
          treeVal P (negSh hd) negSg h (fun path i => (((x path).coeff i : ℤ) : ℝ)) ω j
  | 0, x, _, ω, j => by simp [ringVal, treeVal]
  | h + 1, x, hx, ω, j => by
    simp only [ringVal, treeVal]
    rw [sum_modByMonic, finsetSum_coeff, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    set S := P (ω.1 c).1
    set e : Fin d → Bool := fun t => ω.2 (c, t)
    set xc : List ℕ → ℤ[X] := fun path => x (c.val :: path)
    have hxc : ∀ path, (xc path).natDegree < d := fun path => hx _
    set Y := ringVal (F := F) d P h xc (ω.1 c).2
    have hY : Y.natDegree < d := ringVal_natDegree d hd P h xc hxc _
    have ih : ∀ i : Fin d, ((Y.coeff i : ℤ) : ℝ) =
        treeVal P (negSh hd) negSg h (fun path i => (((xc path).coeff i : ℤ) : ℝ)) (ω.1 c).2 i :=
      fun i => ringVal_coeff d hd P h xc hxc (ω.1 c).2 i
    rw [negacyclic_coeff d hd _ _ (wpoly_natDegree hd S e) hY j j.isLt,
      Finset.sum_range (fun t => (wpoly S e).coeff t *
        (if t ≤ (j : ℕ) then Y.coeff ((j : ℕ) - t) else -Y.coeff ((j : ℕ) + d - t)))]
    simp only [wpoly_coeff, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← ih (negSh hd j t)]
    have hsh : ((negSh hd j t : Fin d) : ℕ) =
        if (t : ℕ) ≤ j then (j : ℕ) - t else (j : ℕ) + d - t := by
      simp only [negSh]
      split_ifs with hle
      · rw [show (j : ℕ) + d - t = ((j : ℕ) - t) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hsh]
    simp only [negSg, e]
    split_ifs <;> push_cast [isgn_cast] <;> ring

/-- **Cascade domination for ring aggregation trees.** For a tree of height
`h+1` over `ℤ[X]/(X^d + 1)` with edge weights in `T_α` (support of size `α`
from `P`, uniform signs), leaf inputs of degree `< d` with coefficients bounded
by `β`, and every coefficient `j < d`:
`E[Y[j]^{2p}] ≤ (2p-1)!! σ_{h+1}^{2p} E[Z^p]`. This is `tree_bound` composed
with step 1 (`negacyclic_coeff`). -/
theorem ring_tree_bound (d : ℕ) (hd : 0 < d) [Fintype ΩP] [Nonempty ΩP]
    (hF : ∀ i, 0 < F i) (α : ℕ) (β : ℝ) (P : ΩP → Finset (Fin d))
    (hP : ∀ π, (P π).card = α)
    (h : ℕ) (x : List ℕ → ℤ[X]) (hxd : ∀ path, (x path).natDegree < d)
    (hxb : ∀ path (i : Fin d), |(((x path).coeff i : ℤ) : ℝ)| ≤ β) (j : Fin d) (p : ℕ) :
    uavg (fun ω : TreeΩ F ΩP (Fin d) (h + 1) =>
        (((ringVal d P (h + 1) x ω).coeff j : ℤ) : ℝ) ^ (2 * p))
      ≤ (odf p : ℝ) * treeScale F α β h ^ p * zMom (fun ℓ => F (ℓ + 1)) h p := by
  have hb := tree_bound (F := F) hF α β P hP (negSh hd) negSg negSg_sq h
    (fun path i => (((x path).coeff i : ℤ) : ℝ)) hxb j p
  refine le_of_eq_of_le ?_ hb
  congr 1
  funext ω
  rw [ringVal_coeff d hd P (h + 1) x hxd ω j]

/-- **Tail (Corollary 1) for ring aggregation trees.** For an aggregate with `m`
ring components, each the root of a ring tree of height `h+1` sharing the
tree's randomness, the probability that some coefficient exceeds `t σ_{h+1}` is
at most `m d (2p-1)!! E[Z^p] / t^{2p}`, for every `p`. -/
theorem ring_tree_tail (d : ℕ) (hd : 0 < d) [Fintype ΩP] [Nonempty ΩP]
    (hF : ∀ i, 0 < F i) (α : ℕ) (β : ℝ) (P : ΩP → Finset (Fin d))
    (hP : ∀ π, (P π).card = α) (h m : ℕ)
    (x : Fin m → List ℕ → ℤ[X]) (hxd : ∀ k path, (x k path).natDegree < d)
    (hxb : ∀ k path (i : Fin d), |(((x k path).coeff i : ℤ) : ℝ)| ≤ β)
    (t : ℝ) (ht : 0 < t) (hS : 0 < treeScale F α β h) (p : ℕ) :
    uavg (fun ω : TreeΩ F ΩP (Fin d) (h + 1) =>
        if ∃ k, ∃ j : Fin d, t * Real.sqrt (treeScale F α β h) <
            |(((ringVal d P (h + 1) (x k) ω).coeff j : ℤ) : ℝ)|
        then (1 : ℝ) else 0)
      ≤ m * d * ((odf p : ℝ) * zMom (fun ℓ => F (ℓ + 1)) h p) / t ^ (2 * p) := by
  have hb := cascade_tail F ΩP (Fin d) hF α β P hP (negSh hd) negSg negSg_sq h m
    (fun k path i => (((x k path).coeff i : ℤ) : ℝ)) hxb t ht hS p
  rw [Fintype.card_fin] at hb
  refine le_of_eq_of_le ?_ hb
  congr 1
  funext ω
  have hc : ∀ (k : Fin m) (j : Fin d), (((ringVal d P (h + 1) (x k) ω).coeff j : ℤ) : ℝ) =
      treeVal P (negSh hd) negSg (h + 1) (fun path i => (((x k path).coeff i : ℤ) : ℝ)) ω j :=
    fun k j => ringVal_coeff d hd P (h + 1) (x k) (hxd k) ω j
  simp only [hc]
  congr 1

end CertTowers
