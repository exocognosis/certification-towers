import Mathlib

/-!
# Read-once threshold trees: i.i.d. corruption renormalizes thresholds (`prop:laws`(2))

A tree is given by its gadget list `ar = [(k₁, θ₁), …, (k_L, θ_L)]`, root first. A leaf is an
address `Leaf ar = Fin k₁ × (Fin k₂ × ⋯)`. A corruption pattern is `ω : Leaf ar → Bool`; the
corrupt set is authorized (the root is compromised), `Auth ar ω`, when the root is computable:
a leaf is computable when corrupt, a node when at least `θ` of its `k` children are (the paper's
`F_L`, as in `prop:worst`, on these dependent addresses).

* `rootProb ar f`: the probability that the root is compromised when every leaf is corrupt
  independently with probability `f`, as the explicit finite sum over all `2^N` patterns of
  `Pr[ω] = ∏_ℓ (f if ω ℓ else 1 − f)`.
* `binTail k θ p = Σ_{m=θ}^{k} C(k,m) p^m (1−p)^{k−m} = Pr[Bin(k,p) ≥ θ]`.
* `rootProb_cons`: `rootProb ((k,θ) :: ar) f = binTail k θ (rootProb ar f)`.
* `rootProb_uniform` (**`prop:laws`(2)**): for `L` levels of `θ`-of-`k` gadgets the root is
  compromised with probability `h^{∘L}(f)`, `h = binTail k θ`.

The uniqueness of the interior fixed point is Moore–Shannon's and is not proved here.
-/

open Finset

namespace CertTowers.ThresholdTree

/-- Leaf addresses of the tree with gadget list `ar` (root first). -/
def Leaf : List (ℕ × ℕ) → Type
  | [] => Unit
  | (k, _) :: ar => Fin k × Leaf ar

instance instFintypeLeaf : ∀ ar, Fintype (Leaf ar)
  | [] => inferInstanceAs (Fintype Unit)
  | (k, _) :: ar => by letI := instFintypeLeaf ar; exact inferInstanceAs (Fintype (Fin k × Leaf ar))

instance instDecEqLeaf : ∀ ar, DecidableEq (Leaf ar)
  | [] => inferInstanceAs (DecidableEq Unit)
  | (k, _) :: ar => by letI := instDecEqLeaf ar; exact inferInstanceAs (DecidableEq (Fin k × Leaf ar))

/-- The `j`-th subtree's part of a pattern on `(k, θ) :: ar`. -/
def sub {k θ : ℕ} {ar : List (ℕ × ℕ)} {α : Type*} (ω : Leaf ((k, θ) :: ar) → α) (j : Fin k) :
    Leaf ar → α := fun ℓ => ω (j, ℓ)

open Classical in
/-- `F_L`: the corrupt set `ω` computes the root. -/
def Auth : (ar : List (ℕ × ℕ)) → (Leaf ar → Bool) → Prop
  | [], ω => ω () = true
  | (k, θ) :: ar, ω => θ ≤ (univ.filter fun j : Fin k => Auth ar (sub ω j)).card

open Classical in
/-- `Pr[root compromised]` under i.i.d. corruption with probability `f`, as a sum over patterns. -/
noncomputable def rootProb (ar : List (ℕ × ℕ)) (f : ℝ) : ℝ :=
  ∑ ω : Leaf ar → Bool, if Auth ar ω then ∏ ℓ, (if ω ℓ then f else 1 - f) else 0

/-- `h(p) = Pr[Bin(k,p) ≥ θ] = Σ_{m=θ}^{k} C(k,m) p^m (1−p)^{k−m}`. -/
noncomputable def binTail (k θ : ℕ) (p : ℝ) : ℝ :=
  ∑ m ∈ range (k + 1), if θ ≤ m then (k.choose m : ℝ) * (p ^ m * (1 - p) ^ (k - m)) else 0

/-- The pattern weights sum to one. -/
theorem sum_weight (β : Type*) [Fintype β] [DecidableEq β] (f : ℝ) :
    ∑ ω : β → Bool, ∏ ℓ, (if ω ℓ then f else 1 - f) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : β) (b : Bool) => if b then f else 1 - f)]
  simp

/-- **One gadget.** For `k` independent children, each "good" with probability `q`, the
probability that at least `θ` are good is `binTail k θ q`. -/
theorem gadget_sum {α : Type*} [Fintype α] (w : α → ℝ) (Q : α → Prop) [DecidablePred Q]
    (hw : ∑ a, w a = 1) (k θ : ℕ) :
    ∑ ω : Fin k → α, (if θ ≤ (univ.filter fun j => Q (ω j)).card then ∏ j, w (ω j) else 0) =
      binTail k θ (∑ a, if Q a then w a else 0) := by
  classical
  set q := ∑ a, if Q a then w a else 0 with hq
  have hcompl : ∑ a, (if Q a then 0 else w a) = 1 - q := by
    rw [← hw, hq, ← sum_sub_distrib]; refine sum_congr rfl fun a _ => ?_; split_ifs <;> ring
  rw [← sum_fiberwise univ (fun ω : Fin k → α => univ.filter fun j => Q (ω j))]
  have hfib : ∀ T : Finset (Fin k),
      ∑ ω ∈ univ.filter (fun ω : Fin k → α => (univ.filter fun j => Q (ω j)) = T),
        (if θ ≤ (univ.filter fun j => Q (ω j)).card then ∏ j, w (ω j) else 0) =
      if θ ≤ T.card then q ^ T.card * (1 - q) ^ (k - T.card) else 0 := by
    intro T
    have hset : univ.filter (fun ω : Fin k → α => (univ.filter fun j => Q (ω j)) = T) =
        Fintype.piFinset fun j => univ.filter fun a => (Q a ↔ j ∈ T) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro rfl j; simp
      · intro h; ext j; simp [h j]
    rw [sum_congr rfl (g := fun ω => if θ ≤ T.card then ∏ j, w (ω j) else 0) (fun ω hω => by
      rw [(mem_filter.1 hω).2])]
    split_ifs with hθ
    · rw [hset, ← prod_univ_sum]
      have : ∀ j, ∑ a ∈ univ.filter (fun a => (Q a ↔ j ∈ T)), w a =
          if j ∈ T then q else 1 - q := by
        intro j
        rw [sum_filter]
        split_ifs with hj
        · simp [hj, hq]
        · rw [← hcompl]; refine sum_congr rfl fun a _ => ?_; by_cases h : Q a <;> simp [h, hj]
      simp only [this]
      rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
      congr 2
      rw [show (univ.filter fun j : Fin k => j ∉ T) = Tᶜ by ext; simp, card_compl,
        Fintype.card_fin]
    · simp
  rw [sum_congr rfl fun T _ => hfib T]
  rw [← powerset_univ, sum_powerset_apply_card
    (fun m => if θ ≤ m then q ^ m * (1 - q) ^ (k - m) else 0), card_univ, Fintype.card_fin,
    binTail]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp [nsmul_eq_mul]

open Classical in
/-- **Renormalization step.** The root of `(k, θ) :: ar` is compromised with probability
`h(P)`, where `P` is the probability for one subtree. -/
theorem rootProb_cons (k θ : ℕ) (ar : List (ℕ × ℕ)) (f : ℝ) :
    rootProb ((k, θ) :: ar) f = binTail k θ (rootProb ar f) := by
  let e : (Leaf ((k, θ) :: ar) → Bool) ≃ (Fin k → Leaf ar → Bool) := Equiv.curry _ _ _
  have hw : ∀ ω : Leaf ((k, θ) :: ar) → Bool,
      ∏ ℓ, (if ω ℓ then f else 1 - f) = ∏ j, ∏ ℓ, (if e ω j ℓ then f else 1 - f) :=
    fun ω => Fintype.prod_prod_type (fun x : Fin k × Leaf ar => if ω x then f else 1 - f)
  unfold rootProb
  rw [← e.symm.sum_comp]
  have := gadget_sum (fun ω : Leaf ar → Bool => ∏ ℓ, (if ω ℓ then f else 1 - f))
    (fun ω => Auth ar ω) (sum_weight (Leaf ar) f) k θ
  rw [← this]
  refine sum_congr rfl fun ω _ => ?_
  have h1 : Auth ((k, θ) :: ar) (e.symm ω) ↔
      θ ≤ (univ.filter fun j => Auth ar (ω j)).card := by
    simp only [Auth]; convert Iff.rfl using 4; rfl
  rw [if_congr h1 rfl rfl, hw, Equiv.apply_symm_apply]

/-- One leaf: compromised with probability `f`. -/
theorem rootProb_nil (f : ℝ) : rootProb [] f = f := by
  classical
  unfold rootProb
  rw [Fintype.sum_eq_add_sum_compl (fun _ => true)]
  rw [Finset.sum_eq_zero]
  · simp [Auth]; show f ^ Fintype.card Unit = f; simp
  · intro ω hω
    have : ω () = false := by
      by_contra h
      apply (mem_compl.1 hω)
      rw [mem_singleton]; funext u; cases u; simpa using h
    simp [Auth, this]

/-- **`prop:laws`(2), thresholds renormalize.** In a tree of `L` levels of `θ`-of-`k` gadgets
with every leaf corrupt independently with probability `f`, the root is compromised with
probability `h^{∘L}(f)`, `h(p) = Pr[Bin(k,p) ≥ θ]` (an identity of finite sums over the `2^{k^L}`
corruption patterns, any `k`, `θ`, `f`). -/
theorem rootProb_uniform (k θ L : ℕ) (f : ℝ) :
    rootProb (List.replicate L (k, θ)) f = (binTail k θ)^[L] f := by
  induction L with
  | zero => simp [rootProb_nil]
  | succ L ih =>
    rw [List.replicate_succ, rootProb_cons, ih, Function.iterate_succ_apply']

/-- Mixed arities: the root probability is the composition of the levels' tails, bottom first. -/
theorem rootProb_list (ar : List (ℕ × ℕ)) (f : ℝ) :
    rootProb ar f = ar.foldr (fun g p => binTail g.1 g.2 p) f := by
  induction ar with
  | nil => simp [rootProb_nil]
  | cons g ar ih => obtain ⟨k, θ⟩ := g; rw [rootProb_cons, ih]; rfl

end CertTowers.ThresholdTree
