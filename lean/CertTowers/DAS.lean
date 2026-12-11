import Mathlib

/-!
# Data availability of the committed vote matrix

The per-validator entries of a vote set are arranged as a `k × k` matrix and extended
with a two-dimensional Reed--Solomon code to `n × n` (`n = 2k`): every row and every
column of the extended matrix is the evaluation of a polynomial of degree `< k` at
fixed distinct points `x`. The certificate root commits to the extended matrix.

A set `T` of cells is *closed* if every row or column in which `T` holds at least `k`
cells lies wholly in `T`: row-and-column decoding cannot enlarge it. A set `S` of
available cells is *decodable* if its only closed superset is the whole grid.

* `das_reconstruct`: two codewords that agree on a decodable set are equal, so the
  available shares determine the committed vote matrix (this is what extends C4 and
  C5 to the sampled matrix).
* `undecodable_erased`: if `S` is not decodable, at least `(n - k + 1)^2` cells are
  missing from it, `(k+1)^2` for `n = 2k` (the bound behind the sampling count of
  `das_samples_tenK`).
-/

namespace CertTowers.DAS

open Finset Polynomial

variable {n : ℕ}

/-- `T` is closed under row-and-column decoding with threshold `k`. -/
def Closed (k : ℕ) (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ r, k ≤ (univ.filter fun c => (r, c) ∈ T).card → ∀ c, (r, c) ∈ T) ∧
  (∀ c, k ≤ (univ.filter fun r => (r, c) ∈ T).card → ∀ r, (r, c) ∈ T)

/-- `S` is decodable: its only closed superset is the whole grid. -/
def Decodable (k : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ T, S ⊆ T → Closed k T → T = univ

/-- `M` is a 2D Reed--Solomon codeword: every row and every column is the evaluation of a
polynomial of degree `< k` at the points `x`. -/
def IsCodeword {F : Type*} [Field F] (x : Fin n → F) (k : ℕ) (M : Fin n × Fin n → F) : Prop :=
  (∀ r, ∃ p : F[X], p.degree < k ∧ ∀ c, M (r, c) = p.eval (x c)) ∧
  (∀ c, ∃ p : F[X], p.degree < k ∧ ∀ r, M (r, c) = p.eval (x r))

/-- Two polynomials of degree `< k` that agree at the points of `s`, with `k ≤ #s` and `x`
injective, are equal. -/
theorem poly_eq_of_agree {F : Type*} [Field F] {x : Fin n → F} (hx : Function.Injective x)
    {k : ℕ} {p p' : F[X]} (hp : p.degree < k) (hp' : p'.degree < k) (s : Finset (Fin n))
    (hs : k ≤ s.card) (h : ∀ c ∈ s, p.eval (x c) = p'.eval (x c)) : p = p' := by
  have hk : ((k : ℕ) : WithBot ℕ) ≤ (s.card : WithBot ℕ) := by exact_mod_cast hs
  exact eq_of_degrees_lt_of_eval_index_eq s (hx.injOn) (lt_of_lt_of_le hp hk)
    (lt_of_lt_of_le hp' hk) h

/-- **Reconstruction.** Two codewords that agree on a decodable set of cells are equal. -/
theorem das_reconstruct {F : Type*} [Field F] {x : Fin n → F} (hx : Function.Injective x)
    {k : ℕ} {M M' : Fin n × Fin n → F} (hM : IsCodeword x k M) (hM' : IsCodeword x k M')
    {S : Finset (Fin n × Fin n)} (hS : ∀ i ∈ S, M i = M' i) (hdec : Decodable k S) :
    M = M' := by
  classical
  set T : Finset (Fin n × Fin n) := univ.filter fun i => M i = M' i with hT
  have hST : S ⊆ T := fun i hi => by simp [hT, hS i hi]
  have hcl : Closed k T := by
    constructor
    · intro r hr c
      obtain ⟨p, hp, hpe⟩ := hM.1 r
      obtain ⟨p', hp', hpe'⟩ := hM'.1 r
      have heq : p = p' := poly_eq_of_agree hx hp hp' _ hr (fun c hc => by
        simp only [mem_filter, mem_univ, true_and, hT] at hc
        rw [← hpe, ← hpe']; exact hc)
      simp [hT, hpe, hpe', heq]
    · intro c hc r
      obtain ⟨p, hp, hpe⟩ := hM.2 c
      obtain ⟨p', hp', hpe'⟩ := hM'.2 c
      have heq : p = p' := poly_eq_of_agree hx hp hp' _ hc (fun r hr => by
        simp only [mem_filter, mem_univ, true_and, hT] at hr
        rw [← hpe, ← hpe']; exact hr)
      simp [hT, hpe, hpe', heq]
  have hTu := hdec T hST hcl
  funext i
  have : i ∈ T := hTu ▸ mem_univ i
  simpa [hT] using this

/-- A line (row or column) with fewer than `k` cells of `T` has at least `n - k + 1` cells
outside it. -/
theorem line_missing {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] {k : ℕ}
    (h : (univ.filter P).card < k) (hn : Fintype.card α = n) (hk : k ≤ n) :
    n - k + 1 ≤ (univ.filter fun a => ¬ P a).card := by
  have h1 : (univ.filter P).card + (univ.filter fun a => ¬ P a).card = n := by
    rw [← hn, ← card_univ]; exact card_filter_add_card_filter_not P
  omega

/-- **Erasure bound.** If `S` is not decodable, at least `(n - k + 1)^2` cells are missing
from it. -/
theorem undecodable_erased {k : ℕ} (hk : k ≤ n) {S : Finset (Fin n × Fin n)}
    (h : ¬ Decodable k S) :
    (n - k + 1) ^ 2 ≤ (univ \ S).card := by
  classical
  simp only [Decodable, not_forall] at h
  obtain ⟨T, hST, hcl, hTne⟩ := h
  -- a missing cell of T
  obtain ⟨⟨r0, c0⟩, hr0⟩ : ∃ i, i ∉ T := by
    by_contra hall
    push Not at hall
    exact hTne (eq_univ_of_forall hall)
  -- row r0 holds fewer than k cells of T
  have hrow : (univ.filter fun c => (r0, c) ∈ T).card < k := by
    by_contra hge
    exact hr0 (hcl.1 r0 (not_lt.mp hge) c0)
  set E := univ.filter fun c => (r0, c) ∉ T with hE
  have hEcard : n - k + 1 ≤ E.card := line_missing (fun c => (r0, c) ∈ T) hrow (by simp) hk
  -- every column of E has at least n - k + 1 missing cells
  have hcol : ∀ c ∈ E, n - k + 1 ≤ (univ.filter fun r => (r, c) ∉ T).card := by
    intro c hc
    have hc' : (r0, c) ∉ T := by simpa [hE] using hc
    have hlt : (univ.filter fun r => (r, c) ∈ T).card < k := by
      by_contra hge
      exact hc' (hcl.2 c (not_lt.mp hge) r0)
    exact line_missing (fun r => (r, c) ∈ T) hlt (by simp) hk
  -- count the missing cells of T column by column
  have hsum : (univ \ T).card = ∑ c : Fin n, (univ.filter fun r => (r, c) ∉ T).card := by
    have e : univ \ T = univ.filter (fun i => i ∉ T) := by ext i; simp
    rw [e, card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun c _ => ?_
    rw [card_filter]
  have hT : (n - k + 1) ^ 2 ≤ (univ \ T).card := by
    rw [hsum]
    calc (n - k + 1) ^ 2 = (n - k + 1) * (n - k + 1) := by ring
      _ ≤ E.card * (n - k + 1) := Nat.mul_le_mul_right _ hEcard
      _ = ∑ _c ∈ E, (n - k + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ E, (univ.filter fun r => (r, c) ∉ T).card := sum_le_sum hcol
      _ ≤ ∑ c : Fin n, (univ.filter fun r => (r, c) ∉ T).card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact hT.trans (card_le_card (sdiff_subset_sdiff (subset_refl _) hST))

/-- The ML-DSA-65 instance: `n = 2k` gives `(k+1)^2`, so an undecodable matrix lacks more
than a quarter of its cells. -/
theorem undecodable_erased_half {k : ℕ} {S : Finset (Fin (2 * k) × Fin (2 * k))}
    (h : ¬ Decodable k S) : (k + 1) ^ 2 ≤ (univ \ S).card := by
  have := undecodable_erased (by omega) h
  have e : 2 * k - k + 1 = k + 1 := by omega
  rwa [e] at this

/-- **C4 and C5 over the sampled matrix.** Whatever a node reads from a matrix it
reconstructs from a decodable set of available shares (a vote set, an opening, the evidence
`A ∩ B` of accountable safety) equals what it would read from the committed matrix, provided
both are codewords (encoding correctness, H-enc). `released_accountable_safety` and
`certificate_deaggregation` then apply to the reconstructed vote sets unchanged. -/
theorem das_read_eq {F : Type*} [Field F] {x : Fin n → F} (hx : Function.Injective x)
    {k : ℕ} {M M' : Fin n × Fin n → F} (hM : IsCodeword x k M) (hM' : IsCodeword x k M')
    {S : Finset (Fin n × Fin n)} (hS : ∀ i ∈ S, M i = M' i) (hdec : Decodable k S)
    {β : Type*} (read : (Fin n × Fin n → F) → β) : read M' = read M := by
  rw [das_reconstruct hx hM hM' hS hdec]

end CertTowers.DAS
