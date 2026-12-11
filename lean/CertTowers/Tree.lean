import CertTowers.NodeStep

/-!
# Cascade domination for the whole tree

A recursive random tree. A leaf (height 0) carries a fixed input vector `x` with
`|x_i| ≤ β`. A node at height `h+1` has `F h` children. Each child has an
independent edge-weight support `P π` of size `α` and an independent subtree;
the node also has independent uniform edge signs. Coefficient `j` of the node is

  `Σ_c Σ_{t ∈ P_c} ε_{c,t} · s(j,t) · Y_c[sh(j,t)]`,

which is the signed-sum form of a negacyclic product (`negacyclic_coeff`), with
`sh(j,t) = (j - t) mod d` and `s(j,t) = ±1`. Leaf inputs may differ from leaf to
leaf: they are indexed by the path from the node.

`tree_bound` proves, for every height `h+1`, every input assignment and every
coefficient, `E[Y^{2p}] ≤ (2p-1)!! σ_{h+1}^{2p} E[Z^p]`, with
`σ_{h+1}² = α^{h+1} (F 0 ⋯ F h) β²` and `E[Z^p]` the cascade moment `zMom`. This
is Theorem `cascade domination` of the paper, by induction over the tree, from
`node_leaf_model` (height 1) and `node_step_model` (each further level).
-/

namespace CertTowers

open Finset

variable (F : ℕ → ℕ) (ΩP T : Type)

/-- The randomness of a subtree of height `h`. -/
def TreeΩ : ℕ → Type
  | 0 => Unit
  | h + 1 => (Fin (F h) → ΩP × TreeΩ h) × (Fin (F h) × T → Bool)

variable {F ΩP T}

noncomputable instance treeΩFintype [Fintype ΩP] [Fintype T] [DecidableEq T] :
    ∀ h, Fintype (TreeΩ F ΩP T h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 => by
    letI := treeΩFintype h
    exact inferInstanceAs (Fintype ((Fin (F h) → ΩP × TreeΩ F ΩP T h) × (Fin (F h) × T → Bool)))

instance treeΩNonempty [Nonempty ΩP] : ∀ h, Nonempty (TreeΩ F ΩP T h)
  | 0 => inferInstanceAs (Nonempty Unit)
  | h + 1 => by
    have := treeΩNonempty h
    exact inferInstanceAs (Nonempty ((Fin (F h) → ΩP × TreeΩ F ΩP T h) × (Fin (F h) × T → Bool)))

/-- Coefficient `j` of the subtree's value, for leaf inputs `x` indexed by path. -/
def treeVal (P : ΩP → Finset T) (sh : T → T → T) (sg : T → T → ℝ) :
    (h : ℕ) → (List ℕ → T → ℝ) → TreeΩ F ΩP T h → T → ℝ
  | 0, x, _ => x []
  | h + 1, x, ω => fun j =>
      ∑ c : Fin (F h), ∑ t ∈ P (ω.1 c).1,
        sgn (ω.2 (c, t)) * (sg j t * treeVal P sh sg h (fun path => x (c.val :: path)) (ω.1 c).2 (sh j t))

/-- **Height 1.** Deterministic children bounded by `β` give
`E[node^{2p}] ≤ (2p-1)!! (α M β²)^p`. -/
theorem node_leaf_model (M α : ℕ) (β : ℝ) {ΩP' ΩY T' : Type*} [Fintype ΩP'] [Nonempty ΩP']
    [Fintype ΩY] [Fintype T'] [DecidableEq T']
    (P : Fin M → ΩP' → Finset T') (hP : ∀ c π, (P c π).card = α)
    (Y : Fin M → ΩY → T' → ℝ) (hY : ∀ c ω t, |Y c ω t| ≤ β) (p : ℕ) :
    uavg (fun x : (Fin M → ΩP' × ΩY) × (Fin M × T' → Bool) =>
        (∑ c, ∑ t ∈ P c (x.1 c).1, sgn (x.2 (c, t)) * Y c (x.1 c).2 t) ^ (2 * p))
      ≤ (odf p : ℝ) * ((α : ℝ) * M * β ^ 2) ^ p := by
  set coef : (Fin M → ΩP' × ΩY) → Fin M × T' → ℝ :=
    fun ω i => if i.2 ∈ P i.1 (ω i.1).1 then Y i.1 (ω i.1).2 i.2 else 0
  have hval : ∀ (ω : Fin M → ΩP' × ΩY) (e : Fin M × T' → Bool),
      (∑ c, ∑ t ∈ P c (ω c).1, sgn (e (c, t)) * Y c (ω c).2 t) = ∑ i, coef ω i * sgn (e i) := by
    intro ω e
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    simp only [coef, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    apply Finset.sum_congr rfl; intro t _; ring
  have hsq : ∀ ω, ∑ i, coef ω i ^ 2 ≤ (α : ℝ) * M * β ^ 2 := by
    intro ω
    rw [Fintype.sum_prod_type]
    calc ∑ c : Fin M, ∑ t : T', coef ω (c, t) ^ 2
        = ∑ c : Fin M, ∑ t ∈ P c (ω c).1, Y c (ω c).2 t ^ 2 := by
          apply Finset.sum_congr rfl; intro c _
          simp only [coef, ite_pow, zero_pow two_ne_zero]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ c : Fin M, ∑ t ∈ P c (ω c).1, β ^ 2 := by
          apply Finset.sum_le_sum; intro c _; apply Finset.sum_le_sum; intro t _
          have := hY c (ω c).2 t
          nlinarith [abs_nonneg (Y c (ω c).2 t), sq_abs (Y c (ω c).2 t)]
      _ = (α : ℝ) * M * β ^ 2 := by
          simp only [Finset.sum_const, hP, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          ring
  rw [uavg_prod']
  dsimp only
  calc _ ≤ uavg (fun ω : Fin M → ΩP' × ΩY => (odf p : ℝ) * ((α : ℝ) * M * β ^ 2) ^ p) := by
        apply uavg_mono; intro ω
        simp only [hval ω]
        refine (khintchine_fintype (coef ω) p).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) (hsq ω) p
    _ ≤ (odf p : ℝ) * ((α : ℝ) * M * β ^ 2) ^ p := by
        unfold uavg
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases h0 : (Fintype.card (Fin M → ΩP' × ΩY) : ℝ) = 0
        · rw [h0]; simp; positivity
        · rw [mul_div_cancel_left₀ _ h0]

/-- The scale at height `h+1`: `α^{h+1} (F 0 ⋯ F h) β²`. -/
noncomputable def treeScale (F : ℕ → ℕ) (α : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  (α : ℝ) ^ (h + 1) * (∏ i ∈ range (h + 1), (F i : ℝ)) * β ^ 2

/-- **Cascade domination, whole tree.** For every height `h+1`, every leaf-input
assignment bounded by `β`, and every coefficient `j`,
`E[Y_j^{2p}] ≤ (2p-1)!! σ_{h+1}^{2p} E[Z^p]`, where `E[Z^p] = zMom Ms h p` is the
moment of the normalized χ² cascade on fan-ins `F 1, …, F h`. -/
theorem tree_bound [Fintype ΩP] [Nonempty ΩP] [Fintype T] [DecidableEq T]
    (hF : ∀ i, 0 < F i) (α : ℕ) (β : ℝ) (P : ΩP → Finset T) (hP : ∀ π, (P π).card = α)
    (sh : T → T → T) (sg : T → T → ℝ) (hsg : ∀ j t, sg j t ^ 2 = 1) :
    ∀ (h : ℕ) (x : List ℕ → T → ℝ), (∀ path i, |x path i| ≤ β) → ∀ (j : T) (p : ℕ),
      uavg (fun ω : TreeΩ F ΩP T (h + 1) => treeVal P sh sg (h + 1) x ω j ^ (2 * p))
        ≤ (odf p : ℝ) * treeScale F α β h ^ p * zMom (fun ℓ => F (ℓ + 1)) h p := by
  have hsgp : ∀ j t (v : ℝ) (k : ℕ), (sg j t * v) ^ (2 * k) = v ^ (2 * k) := by
    intro j t v k
    rw [mul_pow, pow_mul, hsg, one_pow, one_mul]
  intro h
  induction h with
  | zero =>
    intro x hx j p
    have hb := node_leaf_model (F 0) α β (fun _ => P) (fun _ π => hP π)
      (fun (c : Fin (F 0)) (_ : TreeΩ F ΩP T 0) t => sg j t * x [c.val] (sh j t))
      (fun c ω t => by
        rw [abs_mul]
        have h1 : |sg j t| = 1 := by
          have h2 : |sg j t| ^ 2 = 1 := by rw [sq_abs]; exact hsg j t
          exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h2
        rw [h1, one_mul]; exact hx [c.val] (sh j t)) p
    have hz : zMom (fun ℓ => F (ℓ + 1)) 0 p = 1 := by simp [zMom]
    have hs : treeScale F α β 0 = (α : ℝ) * F 0 * β ^ 2 := by simp [treeScale]
    rw [hz, hs, mul_one]
    exact hb
  | succ h ih =>
    intro x hx j p
    have hstep := node_step_model (fun ℓ => F (ℓ + 1)) (fun ℓ => hF (ℓ + 1)) h α
      (treeScale F α β h) (by unfold treeScale; positivity)
      (fun _ => P) (fun _ π => hP π)
      (fun (c : Fin (F (h + 1))) (ω : TreeΩ F ΩP T (h + 1)) t =>
        sg j t * treeVal P sh sg (h + 1) (fun path => x (c.val :: path)) ω (sh j t))
      (fun c t k => by
        simp only [hsgp]
        exact (ih (fun path => x (c.val :: path)) (fun path i => hx _ i) (sh j t) k).trans
          (le_of_eq (by ring)))
      p
    have hscale : (α : ℝ) * (F (h + 1) : ℝ) * treeScale F α β h = treeScale F α β (h + 1) := by
      unfold treeScale
      rw [Finset.prod_range_succ _ (h + 1)]
      ring
    rw [← hscale]
    exact hstep

end CertTowers
