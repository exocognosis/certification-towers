import Mathlib
import CertTowers.ThresholdTree
import CertTowers.TreePrivacy
import CertTowers.ChurnView

/-!
# `prop:leak`: the uniform-`σ` argument (adaptive positions are a uniform set)

The `n` bottom gadgets are placed on the `n` leaves of the reduced tree by a uniform bijection
`σ : Perm (Fin n)`. The adversary compromises gadgets one at a time; for each value of its coins
and of the partition (both independent of `σ`) it picks the next gadget from the transcript of
`(gadget, σ gadget)` pairs seen so far (`TreePrivacy.run`), never repeating one. Learning `σ g`
exactly is at least as informative as the shares of a compromised gadget.

* `perm_agree_card`: `(n − |τ|)!` bijections agree with a partial injection `τ`, whatever `τ`.
* `leak_count`, `leak_positions`: for every strategy, the set of positions of the first `M`
  compromised gadgets hits each `M`-set of reduced leaves for exactly `M!(n−M)!` bijections, so it
  is a uniform `M`-set: `Pr[positions ∈ 𝒜] = #{T ∈ 𝒜 : |T| = M} / C(n,M) = P'_tree(M)`, the
  hypergeometric compromise probability with `M` uniformly placed corrupt leaves.
* `leak_uniform_sigma` (**`prop:leak`, uniform-`σ` step**): if `𝒜` is upward closed (as the
  reduced tree's authorized sets are, `Auth_mono`) and the adversary stops after at most `M`
  compromised gadgets (`M = min(X₁ + m, n)` by `compromised_union_card`), its compromised
  positions are authorized with probability at most `P'_tree(M)`.

On paper: that the adversary's view depends on `σ` only through the positions of compromised
gadgets (the uncompromised gadgets' shares are uniform whatever `σ`, `lem:priv` per gadget), and
the expectation over the partition giving `P_leak(F, m) = E[P'_tree(min(X₁ + m, n))]`.
-/

open Finset

namespace CertTowers.LeakSigma

open CertTowers.TreePrivacy CertTowers.ChurnView CertTowers.ThresholdTree

/-- Compromise is monotone: a superset of an authorized set is authorized. -/
theorem Auth_mono : ∀ (ar : List (ℕ × ℕ)) (S S' : Leaf ar → Bool),
    (∀ ℓ, S ℓ = true → S' ℓ = true) → Auth ar S → Auth ar S'
  | [], S, S', h, hS => h () hS
  | (k, θ) :: ar, S, S', h, hS => by
    simp only [Auth] at hS ⊢
    refine hS.trans (card_le_card fun j => ?_)
    simp only [mem_filter, mem_univ, true_and]
    exact Auth_mono ar _ _ (fun ℓ => h (j, ℓ))

variable {n : ℕ}

/-- The reduced-tree positions named by a transcript. -/
def posSet (τ : List (Fin n × Fin n)) : Finset (Fin n) := (τ.map Prod.snd).toFinset

/-- `(n − |τ|)!` bijections agree with a partial injection `τ`. -/
theorem perm_agree_card : ∀ (τ : List (Fin n × Fin n)), (τ.map Prod.fst).Nodup →
    (τ.map Prod.snd).Nodup →
    (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ q ∈ τ, σ q.1 = q.2).card =
      (n - τ.length).factorial
  | [], _, _ => by simp [Fintype.card_perm]
  | (g, p) :: τ, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    have ih := perm_agree_card τ h1.2 h2.2
    let A := fun p' : Fin n => univ.filter fun σ : Equiv.Perm (Fin n) =>
      (∀ q ∈ τ, σ q.1 = q.2) ∧ σ g = p'
    have hswap : ∀ p' ∉ τ.map Prod.snd, (A p').card = (A p).card := by
      intro p' hp'
      refine card_filter_equiv (Equiv.mulLeft (Equiv.swap p p')) _ _ fun σ => ?_
      simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
      have hq : ∀ q ∈ τ, Equiv.swap p p' q.2 = q.2 := fun q hq =>
        Equiv.swap_apply_of_ne_of_ne (fun h => h2.1 (h ▸ List.mem_map_of_mem hq))
          (fun h => hp' (h ▸ List.mem_map_of_mem hq))
      constructor
      · rintro ⟨ha, hg⟩
        refine ⟨fun q hq' => ?_, ?_⟩
        · have := ha q hq'; rwa [Equiv.swap_apply_eq_iff, hq q hq'] at this
        · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hg; exact hg
      · rintro ⟨ha, hg⟩
        refine ⟨fun q hq' => ?_, ?_⟩
        · rw [Equiv.swap_apply_eq_iff, hq q hq']; exact ha q hq'
        · rw [hg, Equiv.swap_apply_left]
    have hzero : ∀ p' ∈ τ.map Prod.snd, (A p').card = 0 := by
      intro p' hp'
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro σ - ⟨ha, hg⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      have : σ g = σ q.1 := by rw [hg, ha q hq]
      exact h1.1 (σ.injective this ▸ List.mem_map_of_mem hq)
    have hsum : (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ q ∈ τ, σ q.1 = q.2).card =
        ∑ p', (A p').card := by
      rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ g) (t := univ)
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun p' _ => ?_
      simp only [A, filter_filter]
    set S := (τ.map Prod.snd).toFinset with hS
    have hScard : S.card = τ.length := by
      rw [hS, List.toFinset_card_of_nodup h2.2, List.length_map]
    have hpS : p ∉ S := by simpa [hS] using h2.1
    have hsum2 : ∑ p', (A p').card = (n - τ.length) * (A p).card := by
      rw [show ∑ p', (A p').card = ∑ p', (if p' ∈ S then 0 else (A p).card) from
        sum_congr rfl fun p' _ => by
          split_ifs with h
          · exact hzero p' (by simpa [hS] using h)
          · exact hswap p' (by simpa [hS] using h)]
      rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
      congr 1
      rw [show (univ.filter fun p' => p' ∉ S) = Sᶜ by ext; simp, card_compl, Fintype.card_fin,
        hScard]
    have hlen : τ.length + 1 ≤ n := by
      have := card_le_univ (insert p S)
      rw [card_insert_of_notMem hpS, hScard, Fintype.card_fin] at this
      exact this
    have hfin : (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ q ∈ (g, p) :: τ, σ q.1 = q.2) =
        A p := by
      ext σ; simp only [A, mem_filter, mem_univ, true_and, List.forall_mem_cons]; tauto
    rw [hfin, List.length_cons]
    rw [hsum, hsum2] at ih
    obtain ⟨m, hm⟩ : ∃ m, n - τ.length = m + 1 := ⟨n - τ.length - 1, by omega⟩
    rw [hm, Nat.factorial_succ] at ih
    rw [show n - (τ.length + 1) = m by omega]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) ih

/-- Double counting: `Σ_{p ∉ P} #{T ∈ B : p ∈ T} = e · |B|` when every `T ∈ B` contains `P`
and has `|P| + e` elements. -/
theorem double_count (P : Finset (Fin n)) (B : Finset (Finset (Fin n))) (e : ℕ)
    (hB : ∀ T ∈ B, P ⊆ T ∧ T.card = P.card + e) :
    ∑ p, (if p ∈ P then 0 else (B.filter fun T => p ∈ T).card) = e * B.card := by
  calc ∑ p, (if p ∈ P then 0 else (B.filter fun T => p ∈ T).card)
      = ∑ p, ∑ T ∈ B, (if p ∉ P ∧ p ∈ T then 1 else 0) := by
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ P
        · simp [hp]
        · rw [show (if p ∈ P then 0 else (B.filter fun T => p ∈ T).card) =
            (B.filter fun T => p ∈ T).card by simp [hp], card_filter]
          refine sum_congr rfl fun T _ => ?_
          simp [hp]
    _ = ∑ T ∈ B, ∑ p, (if p ∉ P ∧ p ∈ T then 1 else 0) := sum_comm
    _ = ∑ T ∈ B, e := by
        refine sum_congr rfl fun T hT => ?_
        rw [← card_filter, show (univ.filter fun p => p ∉ P ∧ p ∈ T) = T \ P by
          ext; simp; tauto, card_sdiff, inter_eq_left.2 (hB T hT).1, (hB T hT).2]
        omega
    _ = e * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

variable (next : List (Fin n × Fin n) → Fin n)

/-- The positions of the first `j` compromised gadgets are among those of the first `M`. -/
theorem posSet_run_mono (σ : Fin n → Fin n) {j M : ℕ} (h : j ≤ M) :
    posSet (run next j σ) ⊆ posSet (run next M σ) := by
  induction M, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ M _ ih =>
    refine ih.trans fun a ha => ?_
    simp only [posSet, run, List.map_cons, List.toFinset_cons] at ha ⊢
    exact mem_insert_of_mem ha

/-- **The uniform-`σ` count.** For a strategy that never repeats a gadget, a consistent
transcript `τ` with distinct gadgets and positions, and `d` further steps up to `M`, the number
of bijections extending `τ` whose `M` compromised positions lie in `𝒜` is
`(n − M)! · d! · #{T ∈ 𝒜 : posSet τ ⊆ T, |T| = M}`, whatever the strategy. -/
theorem leak_count (M : ℕ)
    (hfresh : ∀ τ : List (Fin n × Fin n), τ.length < M → next τ ∉ τ.map Prod.fst)
    (𝒜 : Finset (Finset (Fin n))) : ∀ (d : ℕ) (τ : List (Fin n × Fin n)), τ.length + d = M →
    Consistent next τ → (τ.map Prod.fst).Nodup → (τ.map Prod.snd).Nodup →
    (univ.filter fun σ : Equiv.Perm (Fin n) =>
        run next τ.length σ = τ ∧ posSet (run next M σ) ∈ 𝒜).card =
      (n - M).factorial * d.factorial *
        (𝒜.filter fun T => posSet τ ⊆ T ∧ T.card = M).card
  | 0, τ, hl, hc, h1, h2 => by
    simp only [add_zero] at hl
    subst hl
    have hP : (posSet τ).card = τ.length := by
      simp [posSet, List.toFinset_card_of_nodup h2]
    have hiff : ∀ σ : Equiv.Perm (Fin n), run next τ.length σ = τ ↔ ∀ q ∈ τ, σ q.1 = q.2 :=
      fun σ => by rw [run_eq_iff]; simp [hc]
    have hT : (𝒜.filter fun T => posSet τ ⊆ T ∧ T.card = τ.length) =
        𝒜.filter fun T => T = posSet τ := by
      refine filter_congr fun T _ => ⟨fun h => (eq_of_subset_of_card_le h.1 (by omega)).symm,
        fun h => by subst h; exact ⟨Subset.rfl, hP⟩⟩
    rw [hT, filter_eq' 𝒜, Nat.factorial_zero, mul_one]
    by_cases hA : posSet τ ∈ 𝒜
    · simp only [hA, ↓reduceIte, card_singleton, mul_one]
      rw [← perm_agree_card τ h1 h2]
      congr 1
      refine filter_congr fun σ _ => ?_
      rw [hiff]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; rwa [(hiff σ).2 h]
    · simp only [hA, ↓reduceIte, card_empty, mul_zero]
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro σ - ⟨hr, hW⟩
      rw [hr] at hW; exact hA hW
  | d + 1, τ, hl, hc, h1, h2 => by
    have hlt : τ.length < M := by omega
    have hg : next τ ∉ τ.map Prod.fst := hfresh τ hlt
    set g := next τ with hgdef
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ g) (t := univ)
      (fun _ _ => mem_univ _)]
    have hterm : ∀ p, ((univ.filter fun σ : Equiv.Perm (Fin n) =>
          run next τ.length σ = τ ∧ posSet (run next M σ) ∈ 𝒜).filter fun σ => σ g = p).card =
        (univ.filter fun σ : Equiv.Perm (Fin n) =>
          run next ((g, p) :: τ).length σ = (g, p) :: τ ∧ posSet (run next M σ) ∈ 𝒜).card := by
      intro p
      rw [filter_filter]
      congr 1
      refine filter_congr fun σ _ => ?_
      simp only [List.length_cons, run, List.cons.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hr, hW⟩, hp⟩
        exact ⟨⟨⟨by rw [hr], by rw [hr, ← hgdef, hp]⟩, hr⟩, hW⟩
      · rintro ⟨⟨⟨-, hp⟩, hr⟩, hW⟩
        rw [hr, ← hgdef] at hp
        exact ⟨⟨hr, hW⟩, hp⟩
    rw [sum_congr rfl fun p _ => hterm p]
    have hB : ∀ p, p ∉ posSet τ →
        (univ.filter fun σ : Equiv.Perm (Fin n) =>
          run next ((g, p) :: τ).length σ = (g, p) :: τ ∧ posSet (run next M σ) ∈ 𝒜).card =
        (n - M).factorial * d.factorial *
          ((𝒜.filter fun T => posSet τ ⊆ T ∧ T.card = M).filter fun T => p ∈ T).card := by
      intro p hp
      have hp' : p ∉ τ.map Prod.snd := fun h => hp (List.mem_toFinset.2 h)
      rw [leak_count M hfresh 𝒜 d ((g, p) :: τ) (by simp; omega) ⟨rfl, hc⟩
        (by simp [hg, h1]) (by simp [hp', h2]), filter_filter]
      congr 2
      refine filter_congr fun T _ => ?_
      simp only [posSet, List.map_cons, List.toFinset_cons, insert_subset_iff]
      tauto
    have h0 : ∀ p, p ∈ posSet τ →
        (univ.filter fun σ : Equiv.Perm (Fin n) =>
          run next ((g, p) :: τ).length σ = (g, p) :: τ ∧ posSet (run next M σ) ∈ 𝒜).card = 0 := by
      intro p hp
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro σ - ⟨hr, -⟩
      obtain ⟨-, -, hag⟩ := (run_eq_iff next _ σ _).1 hr
      simp only [List.mem_cons, forall_eq_or_imp] at hag
      obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      have : σ g = σ q.1 := by rw [hag.1, hag.2 q hq, hqp]
      exact hg (σ.injective this ▸ List.mem_map_of_mem hq)
    rw [show ∑ p, (univ.filter fun σ : Equiv.Perm (Fin n) =>
          run next ((g, p) :: τ).length σ = (g, p) :: τ ∧ posSet (run next M σ) ∈ 𝒜).card =
        ∑ p, (n - M).factorial * d.factorial *
          (if p ∈ posSet τ then 0 else
            ((𝒜.filter fun T => posSet τ ⊆ T ∧ T.card = M).filter fun T => p ∈ T).card) from
      sum_congr rfl fun p _ => by
        split_ifs with hp
        · rw [h0 p hp, mul_zero]
        · exact hB p hp]
    rw [← mul_sum, double_count (posSet τ) _ (d + 1) (fun T hT => by
      simp only [mem_filter] at hT
      refine ⟨hT.2.1, ?_⟩
      rw [hT.2.2, show (posSet τ).card = τ.length by
        simp [posSet, List.toFinset_card_of_nodup h2]]
      omega), Nat.factorial_succ]
    ring

/-- **Strategy independence.** For every strategy that never repeats a gadget, the positions of
its first `M` compromised gadgets lie in `𝒜` for exactly `(n − M)! M! · #{T ∈ 𝒜 : |T| = M}`
bijections: the same as for a fixed set of `M` gadgets. -/
theorem leak_positions (M : ℕ)
    (hfresh : ∀ τ : List (Fin n × Fin n), τ.length < M → next τ ∉ τ.map Prod.fst)
    (𝒜 : Finset (Finset (Fin n))) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => posSet (run next M σ) ∈ 𝒜).card =
      (n - M).factorial * M.factorial * (𝒜.filter fun T => T.card = M).card := by
  have := leak_count next M hfresh 𝒜 M [] (by simp) trivial List.nodup_nil List.nodup_nil
  calc _ = (univ.filter fun σ : Equiv.Perm (Fin n) =>
        run next ([] : List (Fin n × Fin n)).length σ = [] ∧ posSet (run next M σ) ∈ 𝒜).card := by
        congr 1; ext σ; simp [run]
    _ = _ := by
        rw [this]; congr 2; ext T; simp [posSet]

/-- `P'_tree(M)`: the probability that a uniform `M`-set of reduced leaves lies in `𝒜`. -/
noncomputable def Pprime (𝒜 : Finset (Finset (Fin n))) (M : ℕ) : ℝ :=
  (𝒜.filter fun T => T.card = M).card / n.choose M

/-- **`prop:leak`, the uniform-`σ` step.** Let `𝒜` be upward closed (the reduced tree's
authorized sets, `Auth_mono`) and let the adversary, never repeating a gadget, stop after
`J σ ≤ M` compromised gadgets. Under a uniform bijection `σ`, its compromised positions lie in
`𝒜` with probability at most `P'_tree(M)`. -/
theorem leak_uniform_sigma (M : ℕ) (hM : M ≤ n)
    (hfresh : ∀ τ : List (Fin n × Fin n), τ.length < M → next τ ∉ τ.map Prod.fst)
    (𝒜 : Finset (Finset (Fin n))) (hmono : ∀ T T', T ⊆ T' → T ∈ 𝒜 → T' ∈ 𝒜)
    (J : Equiv.Perm (Fin n) → ℕ) (hJ : ∀ σ, J σ ≤ M) :
    ((univ.filter fun σ : Equiv.Perm (Fin n) => posSet (run next (J σ) σ) ∈ 𝒜).card : ℝ) /
        n.factorial ≤ Pprime 𝒜 M := by
  have hle : (univ.filter fun σ : Equiv.Perm (Fin n) => posSet (run next (J σ) σ) ∈ 𝒜).card ≤
      (univ.filter fun σ : Equiv.Perm (Fin n) => posSet (run next M σ) ∈ 𝒜).card := by
    refine card_le_card fun σ hσ => ?_
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact hmono _ _ (posSet_run_mono next σ (hJ σ)) hσ
  rw [leak_positions next M hfresh 𝒜] at hle
  have hfac : (n.factorial : ℝ) = n.choose M * M.factorial * (n - M).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hM).symm
  have hc : (0 : ℝ) < n.choose M := by exact_mod_cast Nat.choose_pos hM
  have h1 : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have h2 : (0 : ℝ) < (n - M).factorial := by exact_mod_cast Nat.factorial_pos (n - M)
  rw [Pprime, hfac, div_le_div_iff₀ (by positivity) hc]
  have hle' : ((univ.filter fun σ : Equiv.Perm (Fin n) => posSet (run next (J σ) σ) ∈ 𝒜).card
      : ℝ) ≤ (n - M).factorial * M.factorial * (𝒜.filter fun T => T.card = M).card := by
    exact_mod_cast hle
  calc _ ≤ ((n - M).factorial * M.factorial * (𝒜.filter fun T => T.card = M).card : ℝ) *
        n.choose M := by gcongr
    _ = _ := by ring

end CertTowers.LeakSigma
