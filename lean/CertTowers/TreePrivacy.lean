import Mathlib
import CertTowers.Shamir
import CertTowers.ThresholdTree

/-!
# `lem:priv`: privacy of tree sharing for unauthorized sets, also under adaptive corruption

A custody tree with gadget list `ar = [(k₁, θ₁), …]` (root first; `Leaf`, `Auth` as in
`ThresholdTree`) shares a root value `s ∈ F`: a node with value `v` and gadget `(k, θ)` draws
`θ − 1` uniform coefficients `c` and gives child `j` the value `v + Σ_i c_i x_j^{i+1}`
(`Shamir.share (Fin.cons v c) (x j)`), with fresh randomness at every node (`Rand`, `deal`).

* `exists_shift`: for at most `m` nonzero points there is a polynomial with zero constant term and
  `m` free coefficients taking any prescribed common value `d` on all of them.
* `tree_privacy` (**`lem:priv`**): if `S` is unauthorized, for every view `z` the number of
  randomness values `R` with `deal s R = z` on `S` is the same for every root value `s`: the
  shares held by `S` are jointly independent of the root value.
* `run`, `run_eq_iff`, `adaptive_of_static`: an adaptive adversary (for each value of its coins a
  deterministic rule `next` choosing the next leaf from the transcript so far) has transcript `τ`
  exactly when `τ` is consistent with `next` and the shares agree with `τ` on the leaves `τ`
  names. So every transcript is an event about the shares of one fixed set, and static privacy
  for every unauthorized set gives adaptive privacy.
* `tree_privacy_adaptive` (**`lem:priv`, adaptive**): if the adversary's corrupt set after `m`
  steps is unauthorized on every dealing, the distribution of its transcript does not depend on
  the root value.

Only nonzero points are needed for privacy (distinctness is for reconstruction).
-/

open Finset Polynomial

namespace CertTowers.TreePrivacy

open CertTowers.Shamir CertTowers.ThresholdTree Classical

universe u

variable {F : Type u} [Field F] [Fintype F]

omit [Fintype F] in
theorem share_cons {m : ℕ} (s : F) (c : Fin m → F) (y : F) :
    share (Fin.cons s c : Fin (m + 1) → F) y = s + ∑ i, c i * y ^ ((i : ℕ) + 1) := by
  simp [share, Fin.sum_univ_succ]

omit [Fintype F] in
/-- At most `m` nonzero points admit a common shift `d` by a polynomial with zero constant term
and coefficients `c₀ : Fin m → F` on `X, …, X^m`. -/
theorem exists_shift {ι : Type*} (C : Finset ι) (y : ι → F) (hy : ∀ j ∈ C, y j ≠ 0) (m : ℕ)
    (hm : C.card ≤ m) (d : F) : ∃ c₀ : Fin m → F, ∀ j ∈ C, ∑ i, c₀ i * y j ^ ((i : ℕ) + 1) = d := by
  let P : F[X] := ∏ j ∈ C, (1 - Polynomial.C (y j)⁻¹ * X)
  let g : F[X] := Polynomial.C d * (1 - P)
  have hPdeg : P.natDegree ≤ C.card := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ C, (1 - Polynomial.C (y j)⁻¹ * X).natDegree ≤ ∑ _j ∈ C, 1 := by
          refine sum_le_sum fun j _ => ?_
          refine (natDegree_sub_le _ _).trans ?_
          simp only [natDegree_one, zero_le, max_eq_right]
          exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      _ = C.card := by simp
  have hgdeg : g.natDegree < m + 1 := by
    have : g.natDegree ≤ C.card :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp [hPdeg]))
    omega
  have hg0 : g.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [g, P, eval_prod]
  refine ⟨fun i => g.coeff ((i : ℕ) + 1), fun j hj => ?_⟩
  have hev : g.eval (y j) = d := by
    have : P.eval (y j) = 0 := by
      simp only [P, eval_prod]
      exact prod_eq_zero hj (by simp [hy j hj])
    simp [g, this]
  rw [← hev, eval_eq_sum_range' hgdeg, sum_range_succ', hg0, zero_mul, add_zero,
    ← Fin.sum_univ_eq_sum_range (fun i => g.coeff (i + 1) * y j ^ (i + 1)) m]

/-! ## Tree sharing -/

/-- The randomness of a tree: `θ − 1` coefficients at the root, and the subtrees' randomness. -/
def Rand (F : Type u) : List (ℕ × ℕ) → Type u
  | [] => PUnit.{u + 1}
  | (k, θ) :: ar => (Fin (θ - 1) → F) × (Fin k → Rand F ar)

instance instFintypeRand : ∀ ar, Fintype (Rand F ar)
  | [] => inferInstanceAs (Fintype PUnit)
  | (k, θ) :: ar => by
    letI := instFintypeRand ar
    exact inferInstanceAs (Fintype ((Fin (θ - 1) → F) × (Fin k → Rand F ar)))

/-- The leaf shares of root value `s` with randomness `R`; child `j` of every node sits at the
point `x j`. -/
def deal (x : ℕ → F) : (ar : List (ℕ × ℕ)) → F → Rand F ar → Leaf ar → F
  | [], s, _, _ => s
  | (_, θ) :: ar, s, R, ℓ =>
      deal x ar (share (Fin.cons s R.1 : Fin (θ - 1 + 1) → F) (x ℓ.1)) (R.2 ℓ.1) ℓ.2

/-- The number of randomness values giving view `z` on `S`. -/
noncomputable def cnt (x : ℕ → F) (ar : List (ℕ × ℕ)) (s : F) (S : Leaf ar → Bool)
    (z : Leaf ar → F) : ℕ :=
  (univ.filter fun R : Rand F ar => ∀ ℓ, S ℓ = true → deal x ar s R ℓ = z ℓ).card

theorem cnt_cons (x : ℕ → F) (k θ : ℕ) (ar : List (ℕ × ℕ)) (s : F)
    (S : Leaf ((k, θ) :: ar) → Bool) (z : Leaf ((k, θ) :: ar) → F) :
    cnt x ((k, θ) :: ar) s S z = ∑ c : Fin (θ - 1) → F, ∏ j : Fin k,
      cnt x ar (share (Fin.cons s c : Fin (θ - 1 + 1) → F) (x j)) (sub S j) (sub z j) := by
  unfold cnt
  rw [card_filter]
  refine (Fintype.sum_prod_type (fun R : (Fin (θ - 1) → F) × (Fin k → Rand F ar) =>
    if ∀ ℓ : Leaf ((k, θ) :: ar), S ℓ = true → deal x ((k, θ) :: ar) s R ℓ = z ℓ then 1 else 0)).trans ?_
  refine sum_congr rfl fun c _ => ?_
  have := Fintype.card_piFinset (fun j : Fin k => univ.filter fun r : Rand F ar =>
    ∀ ℓ, sub S j ℓ = true →
      deal x ar (share (Fin.cons s c : Fin (θ - 1 + 1) → F) (x j)) r ℓ = sub z j ℓ)
  rw [← this, ← card_filter]
  congr 1
  ext Rs
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, sub]
  constructor
  · intro h j; exact mem_filter.2 ⟨mem_univ _, fun ℓ hℓ => h (j, ℓ) hℓ⟩
  · rintro h ⟨j, ℓ⟩ hℓ; exact (mem_filter.1 (h j)).2 ℓ hℓ

/-- **`lem:priv`.** If every gadget uses uniform randomness and `S` is unauthorized
(`F_L(S) = 0`), then for every view `z` the number of randomness values with `deal s R = z` on
`S` does not depend on the root value `s`: the leaf shares held by `S` are jointly independent of
the root value. Points need only be nonzero. -/
theorem tree_privacy (x : ℕ → F) : ∀ (ar : List (ℕ × ℕ)), (∀ g ∈ ar, ∀ j < g.1, x j ≠ 0) →
    ∀ (S : Leaf ar → Bool), ¬ Auth ar S → ∀ (z : Leaf ar → F) (s s' : F),
      cnt x ar s S z = cnt x ar s' S z
  | [], _, S, hS, z, s, s' => by
    have h0 : S () = false := by simpa [Auth] using hS
    unfold cnt
    congr 1; ext R; simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro _ ℓ hℓ <;> (cases ℓ; simp [h0] at hℓ)
  | (k, θ) :: ar, hx, S, hS, z, s, s' => by
    have hx' : ∀ g ∈ ar, ∀ j < g.1, x j ≠ 0 := fun g hg => hx g (List.mem_cons_of_mem _ hg)
    have hxk : ∀ j : Fin k, x j ≠ 0 := fun j => hx (k, θ) List.mem_cons_self j j.2
    have ih := tree_privacy x ar hx'
    set C := univ.filter fun j : Fin k => Auth ar (sub S j) with hCdef
    have hC : C.card ≤ θ - 1 := by have : ¬ θ ≤ C.card := hS; omega
    obtain ⟨c₀, hc₀⟩ := exists_shift C (fun j => x j) (fun j _ => hxk j) (θ - 1) hC (s' - s)
    rw [cnt_cons, cnt_cons, ← Equiv.sum_comp (Equiv.addRight c₀)]
    refine sum_congr rfl fun c _ => prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ C
    · congr 1
      rw [share_cons, share_cons]
      simp only [Equiv.coe_addRight, Pi.add_apply, add_mul, sum_add_distrib, hc₀ j hj]
      ring
    · exact ih (sub S j) (by simpa [hCdef] using hj) _ _ _

/-! ## Adaptive corruption -/

section Adaptive

variable {Λ V : Type*}

/-- The transcript (latest first) of an adversary that, for a fixed value of its coins, picks
the next leaf from the transcript so far with `next` and learns its share in `σ`. -/
def run (next : List (Λ × V) → Λ) : ℕ → (Λ → V) → List (Λ × V)
  | 0, _ => []
  | m + 1, σ => (next (run next m σ), σ (next (run next m σ))) :: run next m σ

/-- `τ` is a transcript `next` could have produced. -/
def Consistent (next : List (Λ × V) → Λ) : List (Λ × V) → Prop
  | [] => True
  | p :: τ => p.1 = next τ ∧ Consistent next τ

/-- The corrupt set named by a transcript. -/
noncomputable def corrupt (τ : List (Λ × V)) : Λ → Bool := fun ℓ => decide (ℓ ∈ τ.map Prod.fst)

/-- A transcript is produced exactly when it is consistent with `next` and the shares agree with
it on the leaves it names. -/
theorem run_eq_iff (next : List (Λ × V) → Λ) : ∀ (m : ℕ) (σ : Λ → V) (τ : List (Λ × V)),
    run next m σ = τ ↔ τ.length = m ∧ Consistent next τ ∧ ∀ p ∈ τ, σ p.1 = p.2
  | 0, σ, [] => by simp [run, Consistent]
  | 0, σ, p :: τ => by simp [run]
  | m + 1, σ, [] => by simp [run]
  | m + 1, σ, p :: τ => by
    have ih := run_eq_iff next m σ τ
    simp only [run, List.cons.injEq, List.length_cons, Consistent, List.mem_cons,
      forall_eq_or_imp, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨rfl, hρ⟩
      obtain ⟨h1, h2, h3⟩ := ih.1 hρ
      exact ⟨h1, ⟨by rw [hρ], h2⟩, rfl, h3⟩
    · rintro ⟨hl, ⟨hp1, hc⟩, hp2, hall⟩
      have hρ := ih.2 ⟨hl, hc, hall⟩
      refine ⟨?_, hρ⟩
      rw [hρ, ← hp1, hp2]

/-- **Adaptive from static privacy.** If, for every set `S` outside an access structure `A`, the
number of randomness values giving any view on `S` does not depend on the secret, and the
adversary's corrupt set after `m` steps is outside `A` on every run, then the number of
randomness values giving any transcript does not depend on the secret. -/
theorem adaptive_of_static {Ω Sec : Type*} [Fintype Ω] (sh : Sec → Ω → Λ → V)
    (A : (Λ → Bool) → Prop)
    (hpriv : ∀ S, ¬ A S → ∀ (z : Λ → V) (s s' : Sec),
      (univ.filter fun ω => ∀ ℓ, S ℓ = true → sh s ω ℓ = z ℓ).card =
        (univ.filter fun ω => ∀ ℓ, S ℓ = true → sh s' ω ℓ = z ℓ).card)
    (next : List (Λ × V) → Λ) (m : ℕ) (hA : ∀ s ω, ¬ A (corrupt (run next m (sh s ω))))
    (τ : List (Λ × V)) (s s' : Sec) :
    (univ.filter fun ω => run next m (sh s ω) = τ).card =
      (univ.filter fun ω => run next m (sh s' ω) = τ).card := by
  have one : ∀ s s', (∃ ω, run next m (sh s ω) = τ) →
      (univ.filter fun ω => run next m (sh s ω) = τ).card =
        (univ.filter fun ω => run next m (sh s' ω) = τ).card := by
    rintro s s' ⟨ω₀, h₀⟩
    have hQ : ¬ A (corrupt τ) := h₀ ▸ hA s ω₀
    obtain ⟨hl, hc, hz⟩ := (run_eq_iff next m _ τ).1 h₀
    have hiff : ∀ t ω, run next m (sh t ω) = τ ↔
        ∀ ℓ, corrupt τ ℓ = true → sh t ω ℓ = sh s ω₀ ℓ := by
      intro t ω
      rw [run_eq_iff]
      simp only [corrupt, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨-, -, h⟩ ℓ ⟨p, hp, rfl⟩
        rw [h p hp, hz p hp]
      · intro h
        refine ⟨hl, hc, fun p hp => ?_⟩
        rw [h p.1 ⟨p, hp, rfl⟩, hz p hp]
    rw [filter_congr fun ω _ => hiff s ω, filter_congr fun ω _ => hiff s' ω]
    exact hpriv _ hQ _ s s'
  by_cases h : ∃ ω, run next m (sh s ω) = τ
  · exact one s s' h
  by_cases h' : ∃ ω, run next m (sh s' ω) = τ
  · exact (one s' s h').symm
  rw [filter_eq_empty_iff.2 fun ω _ hω => h ⟨ω, hω⟩,
    filter_eq_empty_iff.2 fun ω _ hω => h' ⟨ω, hω⟩]

end Adaptive

/-- **`lem:priv`, adaptive corruption.** Let an adversary corrupt `m` leaves one at a time,
choosing each from the shares it has seen (for each value of its coins). If its corrupt set is
unauthorized on every dealing, then for every transcript `τ` the number of randomness values
producing `τ` is the same for every root value: the adversary's view is independent of the root
value. -/
theorem tree_privacy_adaptive (x : ℕ → F) (ar : List (ℕ × ℕ))
    (hx : ∀ g ∈ ar, ∀ j < g.1, x j ≠ 0) (next : List (Leaf ar × F) → Leaf ar) (m : ℕ)
    (hA : ∀ s (R : Rand F ar), ¬ Auth ar (corrupt (run next m (deal x ar s R))))
    (τ : List (Leaf ar × F)) (s s' : F) :
    (univ.filter fun R : Rand F ar => run next m (deal x ar s R) = τ).card =
      (univ.filter fun R : Rand F ar => run next m (deal x ar s' R) = τ).card := by
  convert adaptive_of_static (deal x ar) (Auth ar)
    (fun S hS z s s' => by
      have h := tree_privacy x ar hx S hS z s s'
      unfold cnt at h
      convert h) next m hA τ s s'

end CertTowers.TreePrivacy
