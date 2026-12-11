import CertTowers.Renormalization

/-!
# Theorem `thm:hints`: the path-weight induction and the whole-tree bound

The model of `sec:hints`: a tree whose leaves are all at depth `L` (here: height `d`), each node
reconstructing from its children with real weights `λ^{(v)}`, `‖λ^{(v)}‖² ≤ Λ²`. The path weight
`Λ_{v,h}` is the product of the weights from `v` down to the leaf `h`, and the node's value is
`s_v = Σ_h Λ_{v,h} x_h` (hidden part). Hidden leaf values are real (one coordinate; the paper applies
the bound coordinate-wise).

* `pathW_sq_le`: **the path-weight induction**, `Σ_h Λ_{v,h}² ≤ Λ^{2d}` at height `d` (level `L − d`).
* `val_sq_le`: per-node Cauchy–Schwarz, `s_v² ≤ (Σ_h Λ_{v,h}²)(Σ_h x_h²)`.
* `level_bound`: the nodes at depth `j` below `v` (they partition its leaves) satisfy
  `Σ_{u at depth j} s_u² ≤ Λ^{2(d−j)} Σ_h x_h²`.
* `hint_form_le`: **the quadratic form of `thm:hints` on the whole tree**:
  `B Σ_{j≤L} ρ^{−2(L−j)} Σ_{v at level j} s_v² ≤ B Σ_{j≤L} (Λ²/ρ²)^{L−j} ‖x‖²`, and
  `hint_form_le_geom`: `≤ B/(1 − Λ²/ρ²) ‖x‖²` for `ρ² > Λ²`, whatever the depth.

On paper: the step `Σ_i ‖C_{v,i} x‖² = s_v^* (Σ_i c_i^* c_i) s_v ≤ B ‖s_v‖²` (definition of the operator
norm `B`), and `‖𝓗‖ = sup_x x^*𝓗x/‖x‖²` for the positive semidefinite `𝓗`.
-/

namespace CertTowers.AlgHints

open Finset

/-- A weighted tree of height `d`: leaves carry a hidden real value; a node of height `d + 1` has
`k` children of height `d` with reconstruction weights `w`. -/
inductive WTree : ℕ → Type
  | leaf (x : ℝ) : WTree 0
  | node {d : ℕ} (k : ℕ) (w : Fin k → ℝ) (c : Fin k → WTree d) : WTree (d + 1)

namespace WTree

/-- The leaves below a node. -/
def Leaf : {d : ℕ} → WTree d → Type
  | _, leaf _ => Unit
  | _, node k _ c => Σ i : Fin k, Leaf (c i)

/-- `Σ_h f(h)` over the leaves below a node. -/
def sumL : {d : ℕ} → (t : WTree d) → (Leaf t → ℝ) → ℝ
  | _, leaf _, f => f ()
  | _, node _ _ c, f => ∑ i, sumL (c i) fun h => f (⟨i, h⟩ : Σ i, Leaf (c i))

/-- The path weight `Λ_{v,h}`: the product of the reconstruction weights from `v` down to `h`. -/
def pathW : {d : ℕ} → (t : WTree d) → Leaf t → ℝ
  | _, leaf _, _ => 1
  | _, node _ w c, h =>
    let h' : Σ i, Leaf (c i) := h
    w h'.1 * pathW (c h'.1) h'.2

/-- The hidden value `x_h` of a leaf. -/
def hidden : {d : ℕ} → (t : WTree d) → Leaf t → ℝ
  | _, leaf x, _ => x
  | _, node _ _ c, h =>
    let h' : Σ i, Leaf (c i) := h
    hidden (c h'.1) h'.2

/-- The node's hidden part `s_v = Σ_h Λ_{v,h} x_h`. -/
def val {d : ℕ} (t : WTree d) : ℝ := sumL t fun h => pathW t h * hidden t h

/-- `‖x‖² = Σ_h x_h²` below the node. -/
def leafSq {d : ℕ} (t : WTree d) : ℝ := sumL t fun h => hidden t h ^ 2

/-- Every node's weight vector has `‖λ^{(v)}‖² ≤ Λ²`. -/
def NodeBound (Λ2 : ℝ) : {d : ℕ} → WTree d → Prop
  | _, leaf _ => True
  | _, node _ w c => (∑ i, w i ^ 2) ≤ Λ2 ∧ ∀ i, NodeBound Λ2 (c i)

/-- `Σ_{u at depth j below v} s_u²`. -/
def levelSum : {d : ℕ} → WTree d → ℕ → ℝ
  | _, t, 0 => val t ^ 2
  | _, leaf _, _ + 1 => 0
  | _, node _ _ c, j + 1 => ∑ i, levelSum (c i) j

theorem sumL_nonneg : ∀ {d : ℕ} (t : WTree d) {f : Leaf t → ℝ}, (∀ h, 0 ≤ f h) → 0 ≤ sumL t f
  | _, leaf _, _, hf => hf ()
  | _, node _ _ c, _, hf => sum_nonneg fun i _ => sumL_nonneg (c i) fun h => hf (⟨i, h⟩ : Σ i, Leaf (c i))

theorem sumL_mul_left : ∀ {d : ℕ} (t : WTree d) (a : ℝ) (f : Leaf t → ℝ),
    sumL t (fun h => a * f h) = a * sumL t f
  | _, leaf _, _, _ => rfl
  | _, node _ _ c, a, f => by
    simp only [sumL]; rw [mul_sum]
    exact sum_congr rfl fun i _ => sumL_mul_left (c i) a _

/-- Cauchy–Schwarz for sums of sums: `A_i² ≤ B_i C_i` gives `(Σ A)² ≤ (Σ B)(Σ C)`. -/
theorem sq_sum_le {k : ℕ} (A B C : Fin k → ℝ) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i, A i ^ 2 ≤ B i * C i) : (∑ i, A i) ^ 2 ≤ (∑ i, B i) * ∑ i, C i := by
  have hA : ∀ i, |A i| ≤ Real.sqrt (B i) * Real.sqrt (C i) := by
    intro i
    rw [← Real.sqrt_mul (hB i), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i)
  have h1 : |∑ i, A i| ≤ ∑ i, Real.sqrt (B i) * Real.sqrt (C i) :=
    le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => hA i)
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (B i)) (fun i => Real.sqrt (C i))
  simp only [Real.sq_sqrt (hB _), Real.sq_sqrt (hC _)] at h2
  calc (∑ i, A i) ^ 2 = |∑ i, A i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, Real.sqrt (B i) * Real.sqrt (C i)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- Cauchy–Schwarz over the leaves below a node. -/
theorem sumL_cs : ∀ {d : ℕ} (t : WTree d) (a b : Leaf t → ℝ),
    (sumL t fun h => a h * b h) ^ 2 ≤ (sumL t fun h => a h ^ 2) * sumL t fun h => b h ^ 2
  | _, leaf _, a, b => by simp only [sumL]; rw [mul_pow]
  | _, node _ _ c, a, b => by
    simp only [sumL]
    exact sq_sum_le _ _ _ (fun i => sumL_nonneg _ fun h => sq_nonneg _)
      (fun i => sumL_nonneg _ fun h => sq_nonneg _)
      fun i => sumL_cs (c i) (fun h => a (⟨i, h⟩ : Σ i, Leaf (c i)))
        fun h => b (⟨i, h⟩ : Σ i, Leaf (c i))

/-- **`thm:hints`, the path-weight induction.** If every node has `‖λ^{(v)}‖² ≤ Λ²`, then a node
of height `d` has `Σ_h Λ_{v,h}² ≤ Λ^{2d}`. -/
theorem pathW_sq_le (Λ2 : ℝ) (hΛ : 0 ≤ Λ2) :
    ∀ {d : ℕ} (t : WTree d), NodeBound Λ2 t → (sumL t fun h => pathW t h ^ 2) ≤ Λ2 ^ d
  | _, leaf _, _ => by simp [sumL, pathW]
  | _, node (d := d) _ w c, ht => by
    obtain ⟨hw, hc⟩ : (∑ i, w i ^ 2) ≤ Λ2 ∧ ∀ i, NodeBound Λ2 (c i) := ht
    simp only [sumL, pathW]
    calc (∑ i, sumL (c i) fun h => (w i * pathW (c i) h) ^ 2)
        = ∑ i, w i ^ 2 * sumL (c i) fun h => pathW (c i) h ^ 2 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sumL_mul_left]; simp only [mul_pow]
      _ ≤ ∑ i, w i ^ 2 * Λ2 ^ d :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pathW_sq_le Λ2 hΛ (c i) (hc i))
            (sq_nonneg _)
      _ = (∑ i, w i ^ 2) * Λ2 ^ d := by rw [sum_mul]
      _ ≤ Λ2 * Λ2 ^ d := mul_le_mul_of_nonneg_right hw (pow_nonneg hΛ _)
      _ = Λ2 ^ (d + 1) := by ring

/-- Per-node Cauchy–Schwarz: `s_v² ≤ Λ^{2d} Σ_h x_h²`. -/
theorem val_sq_le (Λ2 : ℝ) (hΛ : 0 ≤ Λ2) {d : ℕ} (t : WTree d) (ht : NodeBound Λ2 t) :
    val t ^ 2 ≤ Λ2 ^ d * leafSq t :=
  le_trans (sumL_cs t _ _)
    (mul_le_mul_of_nonneg_right (pathW_sq_le Λ2 hΛ t ht) (sumL_nonneg t fun _ => sq_nonneg _))

/-- **One level.** The nodes at depth `j ≤ d` below `v` satisfy
`Σ_u s_u² ≤ Λ^{2(d−j)} Σ_h x_h²`. -/
theorem level_bound (Λ2 : ℝ) (hΛ : 0 ≤ Λ2) :
    ∀ {d : ℕ} (t : WTree d), NodeBound Λ2 t → ∀ j, j ≤ d → levelSum t j ≤ Λ2 ^ (d - j) * leafSq t
  | _, t, ht, 0, _ => by simpa [levelSum] using val_sq_le Λ2 hΛ t ht
  | _, leaf _, _, j + 1, hj => by omega
  | _, node (d := d) _ w c, ht, j + 1, hj => by
    obtain ⟨_, hc⟩ : (∑ i, w i ^ 2) ≤ Λ2 ∧ ∀ i, NodeBound Λ2 (c i) := ht
    simp only [levelSum, leafSq, sumL, hidden]
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := level_bound Λ2 hΛ (c i) (hc i) j (by omega)
    simpa [leafSq, Nat.add_sub_add_right] using this

/-- **`thm:hints` on the whole tree.** With weights `σ_L²/σ_j² = ρ^{−2(L−j)}` and the factor
`B = ‖Σ_i c_i c_i^*‖`, the hint form is at most `B Σ_{j≤L} (Λ²/ρ²)^{L−j} ‖x‖²`. -/
theorem hint_form_le (B ρ2 Λ2 : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ2) (hΛ : 0 ≤ Λ2) {L : ℕ} (t : WTree L)
    (ht : NodeBound Λ2 t) :
    B * ∑ j ∈ range (L + 1), (1 / ρ2) ^ (L - j) * levelSum t j ≤
      B * (∑ j ∈ range (L + 1), (Λ2 / ρ2) ^ (L - j)) * leafSq t := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hjL : j ≤ L := by simp only [mem_range] at hj; omega
  have := level_bound Λ2 hΛ t ht j hjL
  have hw : 0 ≤ (1 / ρ2) ^ (L - j) := pow_nonneg (by positivity) _
  calc (1 / ρ2) ^ (L - j) * levelSum t j ≤ (1 / ρ2) ^ (L - j) * (Λ2 ^ (L - j) * leafSq t) :=
        mul_le_mul_of_nonneg_left this hw
    _ = (Λ2 / ρ2) ^ (L - j) * leafSq t := by rw [div_pow, div_pow, one_pow]; ring

/-- **`thm:hints`, uniform in depth.** For `ρ² > Λ²` the hint form is at most
`B/(1 − Λ²/ρ²) ‖x‖²` (with `hint_operator_levels`). -/
theorem hint_form_le_geom (B ρ2 Λ2 : ℝ) (hB : 0 ≤ B) (hρ : 0 < ρ2) (hΛ : 0 ≤ Λ2) (hΛρ : Λ2 < ρ2)
    {L : ℕ} (t : WTree L) (ht : NodeBound Λ2 t) :
    B * ∑ j ∈ range (L + 1), (1 / ρ2) ^ (L - j) * levelSum t j ≤
      B * (1 / (1 - Λ2 / ρ2)) * leafSq t := by
  refine le_trans (hint_form_le B ρ2 Λ2 hB hρ hΛ t ht) ?_
  have hr0 : 0 ≤ Λ2 / ρ2 := div_nonneg hΛ hρ.le
  have hr1 : Λ2 / ρ2 < 1 := (div_lt_one hρ).2 hΛρ
  have hsum : ∑ j ∈ range (L + 1), (Λ2 / ρ2) ^ (L - j) = ∑ i ∈ range (L + 1), (Λ2 / ρ2) ^ i :=
    sum_range_reflect (fun i => (Λ2 / ρ2) ^ i) (L + 1)
  rw [hsum]
  have hx : 0 ≤ leafSq t := sumL_nonneg t fun _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (CertTowers.hint_operator_levels _ hr0 hr1 L) hB) hx

end WTree

end CertTowers.AlgHints
