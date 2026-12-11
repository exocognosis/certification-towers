import LeanGames.HChainB

/-!
# `thm:hidden(b)`, hop `G₀ → G₁`: the certification step

`G₀` signs each vote of `Q_β` and hashes the vote leaf through `H`; the intermediate `G₀'` signs it
too but gives the leaf a fresh uniform digest, keeping the vote-leaf entry in `lv`
(`ghostLeaf`). When no query so far contains a valid vote (no `bad` point is in the table), every
vote-leaf preimage is fresh, and the two certifications agree in distribution
(`certify_real_ghost`).
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

variable (sg : U → M → ProbComp S) (mstar : M)

/-- `G₀'`'s vote leaf: the vote is signed, the digest is fresh, the leaf entry is kept in `lv`. -/
def ghostLeaf (i : ℕ) (v : U) (s : St U S C) : ProbComp (C × St U S C) := do
  let σ ← sg v mstar
  let d ← $ᵗ C
  pure (d, { s with lv := (.leaf i (some (v, σ)), d) :: s.lv })

variable (QQ : Finset U) (ok : U → S → Bool)

/-- The state invariant before the hidden subtree `(k, i)`: no `bad` point in `main` or `hid`, and
the vote-leaf entries lie outside the subtree's leaf range. -/
def InvC (k i : ℕ) (s : St U S C) : Prop :=
  (∀ e ∈ s.main, badPt QQ ok e.1 = false) ∧ (∀ e ∈ s.hid, badPt QQ ok e.1 = false) ∧
    ∀ e ∈ s.lv, ∃ j u, e.1 = .leaf j u ∧ (j < i * 2 ^ k ∨ (i + 1) * 2 ^ k ≤ j)

/-- What the hidden subtree `(k, i)` adds: nothing to `main`, non-`bad` entries to `hid`, vote-leaf
entries in its leaf range to `lv`. -/
def PostC (k i : ℕ) (s s' : St U S C) : Prop :=
  s'.main = s.main ∧ (∀ e ∈ s'.hid, e ∈ s.hid ∨ badPt QQ ok e.1 = false) ∧
    ∀ e ∈ s'.lv, e ∈ s.lv ∨ ∃ j u, e.1 = .leaf j u ∧ i * 2 ^ k ≤ j ∧ j < (i + 1) * 2 ^ k

omit [DecidableEq M] [SampleableType C] in
lemma lk_none_of_forall {P : Type} [DecidableEq P] (T : List (P × C)) (x : P)
    (h : ∀ e ∈ T, e.1 ≠ x) : lk T x = none := by
  by_contra hc
  rw [← ne_eq, lk_ne_none_iff, List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  exact h e he rfl

lemma realNode_post (x : TP U S C) (hx : badPt QQ ok x = false) (s : St U S C) :
    ∀ z ∈ support (realNode x s), z.2.main = s.main ∧ z.2.lv = s.lv ∧
      ∀ e ∈ z.2.hid, e ∈ s.hid ∨ badPt QQ ok e.1 = false := by
  intro z hz
  simp only [realNode] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨rfl, rfl, fun e he => Or.inl he⟩
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, _, rfl⟩ := hz
    refine ⟨rfl, rfl, fun e he => ?_⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact Or.inr hx
    · exact Or.inl he

lemma range_split (i k : ℕ) :
    (i * 2 ^ (k + 1) = 2 * i * 2 ^ k) ∧ ((i + 1) * 2 ^ (k + 1) = (2 * i + 1) * 2 ^ k + 2 ^ k) ∧
    ((2 * i + 1) * 2 ^ k = 2 * i * 2 ^ k + 2 ^ k) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **`G₀` and `G₀'` agree on the hidden subtree** when no `bad` point is in the table. -/
lemma hidP_real_ghost (l : ℕ → Option U) (pt : ℕ → ℕ → C) (hl : ∀ i v, l i = some v → v ∈ QQ)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sg v mstar), ok v σ = true) :
    ∀ (k i : ℕ) (s : St U S C), InvC QQ ok k i s →
      hidP l pt (realLeaf sg mstar) realNode k i s =ᵈ hidP l pt (ghostLeaf sg mstar) realNode k i s ∧
      ∀ z ∈ support (hidP l pt (ghostLeaf sg mstar) realNode k i s), PostC QQ ok k i s z.2 := by
  intro k
  induction k with
  | zero =>
    intro i s ⟨hm, hh, hlv⟩
    simp only [hidP]
    split
    · rename_i v hv
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [realLeaf, ghostLeaf]
        refine EvalDistEq.bind_congr_of_support _ fun σ hσ => ?_
        have hb : badPt QQ ok (TP.leaf i (some (v, σ)) : TP U S C) = true := by
          simp [badPt, hl i v hv, hcorr v (hl i v hv) σ hσ]
        have hnone : lk (vAll s) (.leaf i (some (v, σ))) = none := by
          refine lk_none_of_forall _ _ fun e he hex => ?_
          simp only [vAll, List.mem_append] at he
          rcases he with (he | he) | he
          · obtain ⟨j, u, hj, hr⟩ := hlv e he
            rw [hj] at hex
            cases hex
            simp at hr
          · have := hh e he; rw [hex] at this; simp [hb] at this
          · have := hm e he; rw [hex] at this; simp [hb] at this
        rw [hnone]
      · simp only [ghostLeaf, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨σ, _, d, _, rfl⟩ := hz
        refine ⟨rfl, fun e he => Or.inl he, fun e he => ?_⟩
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact Or.inr ⟨i, _, rfl, by simp, by simp⟩
        · exact Or.inl he
    · refine ⟨EvalDistEq.rfl, fun z hz => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun e he => Or.inl he, fun e he => Or.inl he⟩
  | succ k ih =>
    intro i s ⟨hm, hh, hlv⟩
    obtain ⟨e1, e2, e3⟩ := range_split i k
    simp only [hidP]
    split
    · have inv₁ : InvC QQ ok k (2 * i) s := ⟨hm, hh, fun e he => by
        obtain ⟨j, u, hj, hr⟩ := hlv e he
        refine ⟨j, u, hj, ?_⟩
        rw [e1, e2] at hr
        generalize 2 * i * 2 ^ k = A at *
        generalize 2 ^ k = P at *
        omega⟩
      have hpost₁ := (ih (2 * i) s inv₁).2
      have inv₂ : ∀ z₁ ∈ support (hidP l pt (ghostLeaf sg mstar) realNode k (2 * i) s),
          InvC QQ ok k (2 * i + 1) z₁.2 := by
        intro z₁ hz₁
        obtain ⟨pm, ph, pl⟩ := hpost₁ z₁ hz₁
        refine ⟨by rw [pm]; exact hm, fun e he => ?_, fun e he => ?_⟩
        · rcases ph e he with he | he
          · exact hh e he
          · exact he
        · rcases pl e he with he | ⟨j, u, hj, hr₁, hr₂⟩
          · obtain ⟨j, u, hj, hr⟩ := hlv e he
            refine ⟨j, u, hj, ?_⟩
            rw [e1, e2] at hr
            rw [show (2 * i + 1 + 1) * 2 ^ k = (2 * i + 1) * 2 ^ k + 2 ^ k by ring, e3]
            generalize 2 * i * 2 ^ k = A at *
            generalize 2 ^ k = P at *
            omega
          · refine ⟨j, u, hj, Or.inl ?_⟩
            rw [show (2 * i + 1) * 2 ^ k = 2 * i * 2 ^ k + 2 ^ k by ring] at hr₂ ⊢
            exact hr₂
      refine ⟨?_, fun z hz => ?_⟩
      · refine (EvalDistEq.bind (ih (2 * i) s inv₁).1 fun _ => EvalDistEq.rfl).trans ?_
        refine EvalDistEq.bind_congr_of_support _ fun z₁ hz₁ => ?_
        exact EvalDistEq.bind (ih (2 * i + 1) z₁.2 (inv₂ z₁ hz₁)).1 fun _ => EvalDistEq.rfl
      · simp only [mem_support_bind_iff] at hz
        obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
        obtain ⟨pm₁, ph₁, pl₁⟩ := hpost₁ z₁ hz₁
        obtain ⟨pm₂, ph₂, pl₂⟩ := (ih (2 * i + 1) z₁.2 (inv₂ z₁ hz₁)).2 z₂ hz₂
        obtain ⟨nm, nl, nh⟩ := realNode_post QQ ok _ (by simp [badPt]) z₂.2 z hz
        refine ⟨by rw [nm, pm₂, pm₁], fun e he => ?_, fun e he => ?_⟩
        · rcases nh e he with he | he
          · rcases ph₂ e he with he | he
            · exact ph₁ e he
            · exact Or.inr he
          · exact Or.inr he
        · rw [nl] at he
          rcases pl₂ e he with he | ⟨j, u, hj, hr₁, hr₂⟩
          · rcases pl₁ e he with he | ⟨j, u, hj, hr₁, hr₂⟩
            · exact Or.inl he
            · refine Or.inr ⟨j, u, hj, ?_, ?_⟩
              · rw [e1]; exact hr₁
              · rw [e2]
                rw [show (2 * i + 1) * 2 ^ k = 2 * i * 2 ^ k + 2 ^ k by ring] at hr₂
                generalize 2 * i * 2 ^ k = A at *
                generalize 2 ^ k = P at *
                omega
          · refine Or.inr ⟨j, u, hj, ?_, ?_⟩
            · rw [e1]
              rw [e3] at hr₁
              generalize 2 * i * 2 ^ k = A at *
              generalize 2 ^ k = P at *
              omega
            · rw [e2]
              rw [show (2 * i + 1 + 1) * 2 ^ k = (2 * i + 1) * 2 ^ k + 2 ^ k by ring] at hr₂
              exact hr₂
    · refine ⟨EvalDistEq.rfl, fun z hz => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun e he => Or.inl he, fun e he => Or.inl he⟩

end LeanGames.HChain
