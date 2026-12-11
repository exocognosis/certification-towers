import CertTowers.Tree

/-!
# Corollary `cor:tail`

`Pr[‖Y_root‖_∞ > t σ_h] ≤ m d (2p−1)!! E[Z_h^p] / t^{2p}` for every `p` (hence for the minimum over
`p`), for an aggregate of `m` ring components with `d = |T|` coefficients each, the components
sharing the tree's weights and having their own leaf inputs. Markov's inequality on the `2p`-th
moment (`markov_even`), a union bound over the `m d` coefficients, and `tree_bound`. Here
`σ_h² = treeScale` and `E[Z_h^p] = zMom`; the probability is the uniform average over the tree's
randomness, as in `tree_bound`.
-/

namespace CertTowers

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- Markov on an even moment, pointwise: `1[a < |y|] ≤ y^{2p}/a^{2p}` for `a > 0`. -/
theorem markov_even (a : ℝ) (ha : 0 < a) (p : ℕ) (y : ℝ) :
    (if a < |y| then (1 : ℝ) else 0) ≤ y ^ (2 * p) / a ^ (2 * p) := by
  have hev : |y| ^ (2 * p) = y ^ (2 * p) := Even.pow_abs ⟨p, by ring⟩ y
  have hnn : 0 ≤ y ^ (2 * p) := by rw [← hev]; positivity
  split_ifs with h
  · rw [le_div_iff₀ (by positivity), one_mul, ← hev]
    exact pow_le_pow_left₀ ha.le h.le _
  · positivity

variable (F : ℕ → ℕ) (ΩP T : Type)

/-- **`cor:tail`.** For `m` components with inputs bounded by `β`, every `t > 0` and every `p`, the
probability that some coefficient of some component exceeds `t σ_{h+1}` in absolute value is at
most `m |T| (2p−1)!! E[Z^p] / t^{2p}`. -/
theorem cascade_tail [Fintype ΩP] [Nonempty ΩP] [Fintype T] [DecidableEq T]
    (hF : ∀ i, 0 < F i) (α : ℕ) (β : ℝ) (P : ΩP → Finset T) (hP : ∀ π, (P π).card = α)
    (sh : T → T → T) (sg : T → T → ℝ) (hsg : ∀ j t, sg j t ^ 2 = 1) (h m : ℕ)
    (x : Fin m → List ℕ → T → ℝ) (hx : ∀ k path i, |x k path i| ≤ β)
    (t : ℝ) (ht : 0 < t) (hS : 0 < treeScale F α β h) (p : ℕ) :
    uavg (fun ω : TreeΩ F ΩP T (h + 1) =>
        if ∃ k j, t * Real.sqrt (treeScale F α β h) < |treeVal P sh sg (h + 1) (x k) ω j|
        then (1 : ℝ) else 0)
      ≤ m * Fintype.card T * ((odf p : ℝ) * zMom (fun ℓ => F (ℓ + 1)) h p) / t ^ (2 * p) := by
  classical
  set S := treeScale F α β h
  set a := t * Real.sqrt S
  have ha : 0 < a := mul_pos ht (Real.sqrt_pos.2 hS)
  have ha2 : a ^ (2 * p) = t ^ (2 * p) * S ^ p := by
    simp only [a, mul_pow, pow_mul, Real.sq_sqrt hS.le]
  set Y := fun (k : Fin m) (j : T) (ω : TreeΩ F ΩP T (h + 1)) => treeVal P sh sg (h + 1) (x k) ω j
  have hind : ∀ ω, (if ∃ k j, a < |Y k j ω| then (1 : ℝ) else 0) ≤
      ∑ kj : Fin m × T, (if a < |Y kj.1 kj.2 ω| then (1 : ℝ) else 0) := by
    intro ω
    split_ifs with hex
    · obtain ⟨k, j, hkj⟩ := hex
      have := single_le_sum (f := fun kj : Fin m × T => if a < |Y kj.1 kj.2 ω| then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ (k, j))
      simpa [hkj] using this
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hterm : ∀ kj : Fin m × T,
      uavg (fun ω => if a < |Y kj.1 kj.2 ω| then (1 : ℝ) else 0) ≤
        (odf p : ℝ) * zMom (fun ℓ => F (ℓ + 1)) h p / t ^ (2 * p) := by
    intro kj
    have hb := tree_bound (F := F) hF α β P hP sh sg hsg h (x kj.1) (hx kj.1) kj.2 p
    calc uavg (fun ω => if a < |Y kj.1 kj.2 ω| then (1 : ℝ) else 0)
        ≤ uavg (fun ω => (1 / a ^ (2 * p)) * Y kj.1 kj.2 ω ^ (2 * p)) :=
          uavg_mono fun ω => by rw [one_div_mul_eq_div]; exact markov_even a ha p _
      _ = (1 / a ^ (2 * p)) * uavg (fun ω => Y kj.1 kj.2 ω ^ (2 * p)) := uavg_const_mul _ _
      _ ≤ (1 / a ^ (2 * p)) * ((odf p : ℝ) * S ^ p * zMom (fun ℓ => F (ℓ + 1)) h p) := by
          gcongr
      _ = (odf p : ℝ) * zMom (fun ℓ => F (ℓ + 1)) h p / t ^ (2 * p) := by
          rw [ha2]; field_simp
  calc _ ≤ uavg (fun ω => ∑ kj : Fin m × T, (if a < |Y kj.1 kj.2 ω| then (1 : ℝ) else 0)) :=
        uavg_mono hind
    _ = ∑ kj : Fin m × T, uavg (fun ω => if a < |Y kj.1 kj.2 ω| then (1 : ℝ) else 0) :=
        uavg_sum _ _
    _ ≤ ∑ _kj : Fin m × T, (odf p : ℝ) * zMom (fun ℓ => F (ℓ + 1)) h p / t ^ (2 * p) :=
        sum_le_sum fun kj _ => hterm kj
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end CertTowers
