import LeanGames.HChainA

/-!
# `thm:hidden(b)`, hop `G₂` is independent of `β`

In `G₂` the root is uniform, and the challenger still evaluates the absent-only subtrees through
`H`; which points those are depends on the quorum. Evaluating a lazily sampled oracle at a point
nobody has queried, and keeping the answer, does not change the distribution of what a later
computation outputs (`eager_point`): the cached value is uniform and independent, exactly as the
lazy oracle would draw it. `pubPhase_eager` iterates this over the public phase, and
`hop_G2_indep` concludes.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

variable (sg : U → M → ProbComp S) (mstar : M)

omit [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M] [SampleableType C] in
lemma lk_cons_of_ne {P C : Type} [DecidableEq P] (a : P) (c : C) (T : List (P × C)) (x : P)
    (h : a ≠ x) : lk ((a, c) :: T) x = lk T x := by
  simp [lk, List.find?_cons, h]

omit [DecidableEq M] [SampleableType C] in
lemma lk_vAll_eq {s s' : St U S C} (hlv : s.lv = s'.lv) (hhid : s.hid = s'.hid)
    (hm : ∀ z, lk s.main z = lk s'.main z) (y : TP U S C) : lk (vAll s) y = lk (vAll s') y := by
  simp only [vAll, lk_append, hlv, hhid, hm]

/-- **Outputs depend on the table only through its lookups.** -/
lemma run'_congr {α : Type} (oa : OracleComp (aspec U S C M) α) :
    ∀ (s s' : St U S C), s.lv = s'.lv → s.hid = s'.hid → (∀ z, lk s.main z = lk s'.main z) →
      (simulateQ (cImpl sg mstar) oa).run' s = (simulateQ (cImpl sg mstar) oa).run' s' := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s s' _ _ _; simp
  | query_bind t k ih =>
    intro s s' hlv hhid hm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run'_eq, StateT.run_bind, map_bind]
    cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, bind_assoc, pure_bind]
      refine bind_congr fun i => ?_
      have := ih i s s' hlv hhid hm
      simpa [StateT.run'_eq] using this
    | sign v m =>
      simp only [aImpl, StateT.run_mk]
      split
      · simp only [pure_bind]
        have := ih none s s' hlv hhid hm
        simpa [StateT.run'_eq] using this
      · simp only [bind_assoc, pure_bind]
        refine bind_congr fun σ => ?_
        have := ih (some σ) s s' hlv hhid hm
        simpa [StateT.run'_eq] using this
    | hash y =>
      simp only [aImpl, StateT.run_mk]
      rw [lk_vAll_eq hlv hhid hm y]
      cases lk (vAll s') y with
      | some c =>
        simp only [pure_bind]
        have := ih c { s with log := y :: s.log, flag := s.flag || false }
          { s' with log := y :: s'.log, flag := s'.flag || false } hlv hhid hm
        simpa [StateT.run'_eq] using this
      | none =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun c => ?_
        have := ih c ⟨(y, c) :: s.main, s.lv, s.hid, y :: s.log, s.flag || false⟩
          ⟨(y, c) :: s'.main, s'.lv, s'.hid, y :: s'.log, s'.flag || false⟩ hlv hhid
          (fun z => by simp only [lk, List.find?_cons]; split <;> simp_all [lk])
        simpa [StateT.run'_eq] using this

/-- **Lazy/eager for one point.** Caching a fresh uniform answer at an unqueried point before a
computation does not change its output distribution. -/
lemma eager_point {α : Type} (oa : OracleComp (aspec U S C M) α) :
    ∀ (s : St U S C) (x : TP U S C), lk (vAll s) x = none →
      (($ᵗ C) >>= fun c => (simulateQ (cImpl sg mstar) oa).run' { s with main := (x, c) :: s.main })
        =ᵈ (simulateQ (cImpl sg mstar) oa).run' s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s x _; simpa using EvalDistEq.bind_const ($ᵗ C) (pure a : ProbComp α)
  | query_bind t k ih =>
    intro s x hx
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run'_eq, StateT.run_bind, map_bind]
    cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_congr_of_support _ fun i _ => ?_
      have := ih i s x hx
      simpa [StateT.run'_eq] using this
    | sign v m =>
      simp only [aImpl, StateT.run_mk]
      split
      · simp only [pure_bind]
        have := ih none s x hx
        simpa [StateT.run'_eq] using this
      · simp only [bind_assoc, pure_bind]
        refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_congr_of_support _ fun σ _ => ?_
        have := ih (some σ) s x hx
        simpa [StateT.run'_eq] using this
    | hash y =>
      have hxl : lk s.lv x = none ∧ lk s.hid x = none ∧ lk s.main x = none := by
        simp only [vAll, lk_append, Option.or_eq_none_iff] at hx
        exact ⟨hx.1.1, hx.1.2, hx.2⟩
      by_cases hyx : y = x
      · subst hyx
        have e : ∀ c : C, lk (vAll ({ s with main := (y, c) :: s.main } : St U S C)) y = some c := by
          intro c; simp only [vAll, lk_append, hxl.1, hxl.2.1, lk_cons_self, Option.none_or]
        simp only [aImpl, StateT.run_mk, e, hx, pure_bind, bind_assoc]
        exact EvalDistEq.rfl
      · have e : ∀ c : C, lk (vAll ({ s with main := (x, c) :: s.main } : St U S C)) y =
            lk (vAll s) y := by
          intro c
          simp only [vAll, lk_append, lk_cons_of_ne _ _ _ _ (Ne.symm hyx)]
        simp only [aImpl, StateT.run_mk, e]
        cases hy : lk (vAll s) y with
        | some d =>
          simp only [pure_bind]
          have := ih d { s with log := y :: s.log, flag := s.flag || false } x (by simpa [vAll] using hx)
          simpa [StateT.run'_eq] using this
        | none =>
          simp only [bind_assoc, pure_bind, Bool.or_false]
          refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
          refine EvalDistEq.bind_congr_of_support _ fun d _ => ?_
          have hfresh : lk (vAll (⟨(y, d) :: s.main, s.lv, s.hid, y :: s.log, s.flag⟩ : St U S C)) x
              = none := by
            simp only [vAll, lk_append, hxl.1, hxl.2.1, lk_cons_of_ne _ _ _ _ hyx, hxl.2.2,
              Option.none_or]
          have h₁ := ih d ⟨(y, d) :: s.main, s.lv, s.hid, y :: s.log, s.flag⟩ x hfresh
          simp only [StateT.run'_eq] at h₁
          refine EvalDistEq.trans ?_ h₁
          refine EvalDistEq.bind_congr_of_support _ fun c _ => ?_
          have h₂ := run'_congr sg mstar (k d)
            ⟨(y, d) :: (x, c) :: s.main, s.lv, s.hid, y :: s.log, s.flag⟩
            ⟨(x, c) :: (y, d) :: s.main, s.lv, s.hid, y :: s.log, s.flag⟩ rfl rfl (fun z => by
              by_cases h1 : y = z
              · subst h1; simp [lk_cons_of_ne _ _ _ _ (Ne.symm hyx)]
              · by_cases h2 : x = z
                · subst h2; simp [lk_cons_of_ne _ _ _ _ h1]
                · simp [lk_cons_of_ne _ _ _ _ h1, lk_cons_of_ne _ _ _ _ h2])
          simp only [StateT.run'_eq] at h₂
          rw [h₂]

lemma hEval_eager {α : Type} (oa : OracleComp (aspec U S C M) α) (x : TP U S C) (s : St U S C)
    (hlv : s.lv = []) :
    (hEval x s >>= fun z => (simulateQ (cImpl sg mstar) oa).run' z.2) =ᵈ
      (simulateQ (cImpl sg mstar) oa).run' s := by
  unfold hEval
  cases h : lk (vNoLv s) x with
  | some c => simp only [pure_bind]; exact EvalDistEq.rfl
  | none =>
    simp only [bind_assoc, pure_bind]
    refine eager_point sg mstar oa s x ?_
    simpa [vAll, vNoLv, hlv] using h

lemma pubDig_eager {α : Type} (oa : OracleComp (aspec U S C M) α) :
    ∀ (k i : ℕ) (s : St U S C), s.lv = [] →
      (pubDig k i s >>= fun z => (simulateQ (cImpl sg mstar) oa).run' z.2) =ᵈ
        (simulateQ (cImpl sg mstar) oa).run' s := by
  intro k
  induction k with
  | zero => intro i s hlv; exact hEval_eager sg mstar oa _ s hlv
  | succ k ih =>
    intro i s hlv
    simp only [pubDig, bind_assoc]
    refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ fun z₁ hz₁ => ?_) (ih _ s hlv)
    have h₁ : z₁.2.lv = [] := by rw [(pubDig_state k _ s z₁ hz₁).1]; exact hlv
    refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ fun z₂ hz₂ => ?_) (ih _ z₁.2 h₁)
    have h₂ : z₂.2.lv = [] := by rw [(pubDig_state k _ z₁.2 z₂ hz₂).1]; exact h₁
    exact hEval_eager sg mstar oa _ z₂.2 h₂

lemma pubPhase_eager (l : ℕ → Option U) {α : Type} (oa : OracleComp (aspec U S C M) α) :
    ∀ (k i : ℕ) (s : St U S C), s.lv = [] →
      (pubPhase l k i s >>= fun z => (simulateQ (cImpl sg mstar) oa).run' z.2) =ᵈ
        (simulateQ (cImpl sg mstar) oa).run' s := by
  intro k
  induction k with
  | zero =>
    intro i s hlv
    simp only [pubPhase]
    split
    · simp only [pure_bind]; exact EvalDistEq.rfl
    · simp only [bind_assoc, pure_bind]
      exact pubDig_eager sg mstar oa 0 i s hlv
  | succ k ih =>
    intro i s hlv
    simp only [pubPhase]
    split
    · simp only [bind_assoc, pure_bind]
      refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ fun z₁ hz₁ => ?_) (ih _ s hlv)
      have h₁ : z₁.2.lv = [] := by rw [(pubPhase_state l k _ s z₁ hz₁).1]; exact hlv
      exact ih _ z₁.2 h₁
    · simp only [bind_assoc, pure_bind]
      exact pubDig_eager sg mstar oa (k + 1) i s hlv

variable [Inhabited C] (k₀ : ℕ) (certX : C → ProbComp X) {Ta : Type}
  (A₁ : OracleComp (aspec U S C M) Ta) (A₂ : Ta → X → OracleComp (aspec U S C M) Bool)

/-- `G₃`: a uniform root, nothing of the tree evaluated; no quorum anywhere. -/
def G3out : ProbComp Bool :=
  (simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
    (($ᵗ C) >>= certX) >>= fun x => (simulateQ (cImpl sg mstar) (A₂ z.1 x)).run' z.2

lemma G2_evalDistEq_G3 (l : ℕ → Option U) :
    Prod.fst <$> G2 sg mstar k₀ certX l A₁ A₂ =ᵈ G3out sg mstar certX A₁ A₂ := by
  simp only [G2, runG, certify₂, G3out, map_bind, bind_assoc, pure_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hlv : z.2.lv = [] := (cImpl_fixed sg mstar A₁ St.init z hz).1
  have e : (pubPhase l k₀ 0 z.2 >>= fun zp => ($ᵗ C) >>= fun R => certX R >>= fun x =>
        (simulateQ (cImpl sg mstar) (A₂ z.1 x)).run' zp.2) =
      (pubPhase l k₀ 0 z.2 >>= fun zp => (($ᵗ C) >>= certX) >>= fun x =>
        (simulateQ (cImpl sg mstar) (A₂ z.1 x)).run' zp.2) := by
    simp only [bind_assoc]
  simp only [StateT.run'_eq] at e ⊢
  rw [e]
  refine (EvalDistEq.bind_bind_swap (pubPhase l k₀ 0 z.2) (($ᵗ C) >>= certX) _).trans ?_
  simp only [bind_assoc]
  refine EvalDistEq.bind_congr_of_support ($ᵗ C) fun R _ => ?_
  refine EvalDistEq.bind_congr_of_support (certX R) fun x _ => ?_
  have := pubPhase_eager sg mstar l (A₂ z.1 x) k₀ 0 z.2 hlv
  simpa [StateT.run'_eq] using this

/-- **`G₂` does not depend on `β`** (`thm:hidden(b)`, proof: "In `G₂`, `μ` is the same for
`β = 0, 1` apart from `R`, which is independent of `β`, ... and the oracle is a plain random
oracle. So the advantage in `G₂` is `0`.")

For any two layouts `l₀`, `l₁` (the leaves of `Q₀` and of `Q₁`), the adversary's output in `G₂` has
the same distribution. The proof is lazy/eager commutation: `G₂`'s challenger evaluates `H` at the
absent-only subtrees, a set of points that depends on the quorum, and caching a fresh uniform
answer at an unqueried point is invisible (`eager_point`, iterated in `pubPhase_eager`); after that,
`G₂` is `G₃`, which uses no quorum.

Differences from the paper: as for `hop_G1_G2` (fixed quorums, one certificate between two
adversary phases, `certX` the certificate on the root with its own randomness). -/
theorem hop_G2_indep (l₀ l₁ : ℕ → Option U) :
    Prod.fst <$> G2 sg mstar k₀ certX l₀ A₁ A₂ =ᵈ Prod.fst <$> G2 sg mstar k₀ certX l₁ A₁ A₂ :=
  (G2_evalDistEq_G3 sg mstar k₀ certX A₁ A₂ l₀).trans
    (G2_evalDistEq_G3 sg mstar k₀ certX A₁ A₂ l₁).symm

end LeanGames.HChain
