import Mathlib
import CertTowers.Custody
import CertTowers.TreePrivacy

/-!
# `prop:churn`: the view and independence claims of leaf replacement

Bottom gadget: node value `f(0) = s`, `f(x) = s + Σ_{i=1}^{θ−1} c_i x^i` with uniform `c`; child `j`
holds `f(x_j)` at a nonzero point `x_j`. A replacement adds a fresh `g` with zero constant term
and uniform coefficients `u`; after `r` replacements child `e` holds `(f + G_r)(x_e)`,
`G_r = g_1 + ⋯ + g_r`.

* `churn_masks` (third claim): with masks `m` summing to `0`, the new holder's contributions
  `a_b + m_b` equal any `v` for exactly one mask if `Σ v = Σ a` (`= f'(x_a)` by
  `churn_interpolate`) and for none otherwise: uniform subject to summing to its share.
* `churn_stages_indep` (last claim): for `n` replacements and sets `E_r` (`r = 0, …, n`) of
  children whose stage-`r` share the adversary holds, `|E_r| ≤ θ − 1`, the number of
  `(c, u₁, …, u_n)` giving any view does not depend on `s = f(0)`: the adversary's shares are
  jointly independent of `f(0)`.
* `churn_single` (fourth claim, `θ ≥ 2`): the departing holder's old share `f(x_a)` together
  with the new shares of any `θ − 1` other children is independent of `f(0)`.

The proof is a translation of the randomness: by `exists_shift`, polynomials `h_r` with zero
constant term take the value `s' − s` on `E_r`; adding `h_0` to `f` and `h_r − h_{r−1}` to `g_r`
turns every stage-`r` view under `s` into the same view under `s'` (`G_r` shifts by `h_r − h_0`).
-/

open Finset

namespace CertTowers.ChurnView

open CertTowers.Shamir CertTowers.TreePrivacy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Counting through a bijection. -/
theorem card_filter_equiv {α : Type*} [Fintype α] (e : α ≃ α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ p, P (e p) ↔ Q p) :
    (univ.filter P).card = (univ.filter Q).card := by
  rw [card_filter, card_filter, ← Equiv.sum_comp e]
  exact sum_congr rfl fun p _ => if_congr (h p) rfl rfl

omit [Fintype F] [DecidableEq F] in
/-- Telescoping: `Σ_{i < r} (h(i+1) − h(i)) = h(r) − h(0)` for `r ≤ n`, written over `Fin n`. -/
theorem tele {G : Type*} [AddCommGroup G] (h : ℕ → G) {n r : ℕ} (hr : r ≤ n) :
    ∑ i : Fin n, (if (i : ℕ) < r then h ((i : ℕ) + 1) - h i else 0) = h r - h 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then h (i + 1) - h i else 0), ← sum_filter,
    show (range n).filter (· < r) = range r by ext i; simp only [mem_filter, mem_range]; omega,
    sum_range_sub]

/-- **`prop:churn`, the new holder's view.** For any contributions `a` and masks `m` with
`Σ m = 0`, the received values `a + m` equal `v` for exactly one mask when `Σ v = Σ a`, and for
none otherwise: with uniform masks the new holder's view is uniform subject to summing to its
share `Σ a = f'(x_a)` (`churn_interpolate`). -/
theorem churn_masks {ι : Type*} [Fintype ι] [DecidableEq ι] (a v : ι → F) :
    (univ.filter fun m : ι → F => ∑ i, m i = 0 ∧ (fun i => a i + m i) = v).card =
      if ∑ i, v i = ∑ i, a i then 1 else 0 := by
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨v - a, ?_⟩
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩; ext i; simp
    · rintro rfl
      refine ⟨by simp [sum_sub_distrib, h], by ext i; simp⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro m - ⟨hm, rfl⟩
    apply h
    simp [sum_add_distrib, hm]

/-- The random part of the stage-`r` polynomial `f + G_r`: `c + Σ_{i < r} u_i`. -/
def stage {t n : ℕ} (p : (Fin t → F) × (Fin n → Fin t → F)) (r : ℕ) : Fin t → F :=
  p.1 + ∑ i : Fin n, if (i : ℕ) < r then p.2 i else 0

omit [Fintype F] [DecidableEq F] in
theorem stage_add {t n : ℕ} (p q : (Fin t → F) × (Fin n → Fin t → F)) (r : ℕ) :
    stage (p + q) r = stage p r + stage q r := by
  simp only [stage, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [show (∑ i : Fin n, if (i : ℕ) < r then p.2 i + q.2 i else 0) =
      ∑ i : Fin n, ((if (i : ℕ) < r then p.2 i else 0) + if (i : ℕ) < r then q.2 i else 0) from
    sum_congr rfl fun i _ => by split_ifs <;> simp, sum_add_distrib]
  abel

/-- **`prop:churn`, last claim.** For `n` replacements in a `θ`-of-`k` bottom gadget with
nonzero points, if the adversary holds the stage-`r` shares of a set `E_r` of at most `θ − 1`
children for every stage `r = 0, …, n`, the number of randomness values `(c, u₁, …, u_n)` giving
any view `z` is the same for every node value: the adversary's shares are jointly independent
of `f(0)`. -/
theorem churn_stages_indep {k θ n : ℕ} (x : Fin k → F) (hx : ∀ j, x j ≠ 0)
    (E : Fin (n + 1) → Finset (Fin k)) (hE : ∀ r, (E r).card ≤ θ - 1)
    (z : Fin (n + 1) → Fin k → F) (s s' : F) :
    (univ.filter fun p : (Fin (θ - 1) → F) × (Fin n → Fin (θ - 1) → F) =>
        ∀ r : Fin (n + 1), ∀ e ∈ E r,
          share (Fin.cons s (stage p r) : Fin (θ - 1 + 1) → F) (x e) = z r e).card =
      (univ.filter fun p : (Fin (θ - 1) → F) × (Fin n → Fin (θ - 1) → F) =>
        ∀ r : Fin (n + 1), ∀ e ∈ E r,
          share (Fin.cons s' (stage p r) : Fin (θ - 1 + 1) → F) (x e) = z r e).card := by
  have hsh : ∀ r : Fin (n + 1), ∃ c₀ : Fin (θ - 1) → F,
      ∀ e ∈ E r, ∑ i, c₀ i * x e ^ ((i : ℕ) + 1) = s' - s :=
    fun r => exists_shift (E r) x (fun e _ => hx e) (θ - 1) (hE r) (s' - s)
  choose H hH using hsh
  let h : ℕ → Fin (θ - 1) → F := fun r => if hr : r < n + 1 then H ⟨r, hr⟩ else 0
  let q : (Fin (θ - 1) → F) × (Fin n → Fin (θ - 1) → F) :=
    (h 0, fun i => h ((i : ℕ) + 1) - h i)
  have hq : ∀ r : Fin (n + 1), stage q r = H r := by
    intro r
    simp only [stage, q]
    rw [tele h (Nat.lt_succ_iff.1 r.2)]
    have := r.2
    simp [h]; omega
  refine card_filter_equiv (Equiv.addRight q) _ _ fun p => ?_
  refine forall_congr' fun r => forall₂_congr fun e he => ?_
  rw [Equiv.coe_addRight, stage_add, hq, share_cons, share_cons]
  simp only [Pi.add_apply, add_mul, sum_add_distrib, hH r e he]
  constructor <;> intro h' <;> rw [← h'] <;> ring

/-- **`prop:churn`, fourth claim.** For `θ ≥ 2`, the departing holder's old share `f(x_a)`
together with the new shares `(f + g)(x_e)` of a set `E` of at most `θ − 1` other children is
independent of `f(0)`: the number of `(c, u)` giving any such view does not depend on it. -/
theorem churn_single {k θ : ℕ} (hθ : 2 ≤ θ) (x : Fin k → F) (hx : ∀ j, x j ≠ 0) (a : Fin k)
    (E : Finset (Fin k)) (hE : E.card ≤ θ - 1) (za : F) (zE : Fin k → F) (s s' : F) :
    (univ.filter fun p : (Fin (θ - 1) → F) × (Fin (θ - 1) → F) =>
        share (Fin.cons s p.1 : Fin (θ - 1 + 1) → F) (x a) = za ∧
          ∀ e ∈ E, share (Fin.cons s (p.1 + p.2) : Fin (θ - 1 + 1) → F) (x e) = zE e).card =
      (univ.filter fun p : (Fin (θ - 1) → F) × (Fin (θ - 1) → F) =>
        share (Fin.cons s' p.1 : Fin (θ - 1 + 1) → F) (x a) = za ∧
          ∀ e ∈ E, share (Fin.cons s' (p.1 + p.2) : Fin (θ - 1 + 1) → F) (x e) = zE e).card := by
  let Es : Fin 2 → Finset (Fin k) := ![{a}, E]
  let zs : Fin 2 → Fin k → F := ![fun _ => za, zE]
  have hEs : ∀ r, (Es r).card ≤ θ - 1 := by
    intro r; fin_cases r
    · simp [Es]; omega
    · simpa [Es] using hE
  have key := churn_stages_indep (n := 1) x hx Es hEs zs s s'
  let e : ((Fin (θ - 1) → F) × (Fin (θ - 1) → F)) ≃
      ((Fin (θ - 1) → F) × (Fin 1 → Fin (θ - 1) → F)) :=
    (Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) _).symm
  have hst : ∀ (p : (Fin (θ - 1) → F) × (Fin (θ - 1) → F)),
      stage (e p) 0 = p.1 ∧ stage (e p) 1 = p.1 + p.2 := by
    intro p; simp [stage, e]
  have hiff : ∀ (t : F) (p : (Fin (θ - 1) → F) × (Fin (θ - 1) → F)),
      (share (Fin.cons t p.1 : Fin (θ - 1 + 1) → F) (x a) = za ∧
        ∀ e ∈ E, share (Fin.cons t (p.1 + p.2) : Fin (θ - 1 + 1) → F) (x e) = zE e) ↔
      ∀ r : Fin 2, ∀ j ∈ Es r,
        share (Fin.cons t (stage (e p) r) : Fin (θ - 1 + 1) → F) (x j) = zs r j := by
    intro t p
    rw [Fin.forall_fin_two]
    simp [Es, zs, (hst p).1, (hst p).2]
  have hcard : ∀ t : F,
      (univ.filter fun p : (Fin (θ - 1) → F) × (Fin (θ - 1) → F) =>
        share (Fin.cons t p.1 : Fin (θ - 1 + 1) → F) (x a) = za ∧
          ∀ e ∈ E, share (Fin.cons t (p.1 + p.2) : Fin (θ - 1 + 1) → F) (x e) = zE e).card =
      (univ.filter fun p : (Fin (θ - 1) → F) × (Fin 1 → Fin (θ - 1) → F) =>
        ∀ r : Fin 2, ∀ j ∈ Es r,
          share (Fin.cons t (stage p r) : Fin (θ - 1 + 1) → F) (x j) = zs r j).card := by
    intro t
    refine card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp; simpa [hiff] using hp
    · intro p _ p' _ h; exact e.injective h
    · intro p' hp'
      refine ⟨e.symm p', ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hp' ⊢
      rw [hiff, Equiv.apply_symm_apply]; exact hp'
  rw [hcard, hcard]
  exact key

end CertTowers.ChurnView
