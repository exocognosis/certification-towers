import LeanGames.BatchGames

/-!
# `cor:batch`: the end hybrids are the batched functionality and `Sim_batch`

* `run'_bG0_eq_real`: `G₀` projects exactly onto the batched functionality.
* `run'_bG2_evalDistEq_sim`: `G₂` projects onto `Sim_batch` in distribution under `lem:shift`
  (`hshift`), by induction over the attempts of a batch; attempts after `i*` are drawn and
  hidden in `G₂` and are plain uniform `c̃` in `Sim_batch`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Batch

open LeanGames.Rej

variable {M W C Z : Type} [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (S κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

lemma bnext_fst (acc : Option (ℕ × Z)) (i : ℕ) (r : Bool × Z) (x : M × W) (c : C)
    (vis hidB vis' hidB' : List ((M × W) × C)) :
    (bnext acc i r x c vis hidB).1 = (bnext acc i r x c vis' hidB').1 := by
  cases acc <;> simp only [bnext] <;> split_ifs <;> rfl

lemma view_bnext (acc : Option (ℕ × Z)) (i : ℕ) (r : Bool × Z) (x : M × W) (c : C)
    (vis hidB hidOld : List ((M × W) × C))
    (hc : view (hidB ++ hidOld) vis x = none ∨ view (hidB ++ hidOld) vis x = some c)
    (y : M × W) :
    view ((bnext acc i r x c vis hidB).2.2 ++ hidOld) (bnext acc i r x c vis hidB).2.1 y =
      if x = y then some c else view (hidB ++ hidOld) vis y := by
  cases acc with
  | some a =>
    have := view_rec (hidB ++ hidOld) vis x c ((false, r.2) : Bool × Z) hc y
    simpa [bnext, recGhost] using this
  | none =>
    have := view_rec (hidB ++ hidOld) vis x c r hc y
    cases hr : r.1 <;> simpa [bnext, recGhost, hr] using this

/-- `G₀`'s batch is the real batch, through the view of hidden and visible entries. -/
lemma ubatch_proj0 (μ : M) (k : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z)) (vis hidB hidOld),
    (fun r => (r.1, r.2.1, fun μ' w' => view (r.2.2.2 ++ hidOld) r.2.2.1 (μ', w'))) <$>
      ubatch commit wOf respond false μ k i acc vis hidB hidOld =
      rbatch commit wOf respond μ k i acc (fun μ' w' => view (hidB ++ hidOld) vis (μ', w')) := by
  induction k with
  | zero => intro i acc vis hidB hidOld; simp [ubatch, rbatch]
  | succ k ih =>
    intro i acc vis hidB hidOld
    simp only [ubatch, rbatch, map_bind]
    refine bind_congr fun y => ?_
    simp only [chalU, Bool.false_eq_true, ite_false, realChal]
    have key : ∀ c, view (hidB ++ hidOld) vis (μ, wOf y) = none ∨
        view (hidB ++ hidOld) vis (μ, wOf y) = some c →
        ((ubatch commit wOf respond false μ k (i + 1)
          (bnext acc i (respond y c) (μ, wOf y) c vis hidB).1
          (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.1
          (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.2 hidOld) >>= fun rest =>
            pure ((c :: rest.1, rest.2.1, fun μ' w' => view (rest.2.2.2 ++ hidOld) rest.2.2.1 (μ', w')) :
              List C × Option (ℕ × Z) × (M → W → Option C))) =
        (rbatch commit wOf respond μ k (i + 1) (bnext acc i (respond y c) (μ, wOf y) c [] []).1
          (upd (fun μ' w' => view (hidB ++ hidOld) vis (μ', w')) μ (wOf y) c) >>= fun rest =>
            pure (c :: rest.1, rest.2)) := by
      intro c hc
      have hf : upd (fun μ' w' => view (hidB ++ hidOld) vis (μ', w')) μ (wOf y) c =
          fun μ' w' => view ((bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.2 ++ hidOld)
            (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.1 (μ', w') := by
        funext μ' w'
        rw [view_bnext _ _ _ _ _ _ _ _ hc, upd_apply]
      rw [hf, bnext_fst acc i (respond y c) (μ, wOf y) c [] [] vis hidB, ← ih, bind_map_left]
    cases hv : view (hidB ++ hidOld) vis (μ, wOf y) with
    | none =>
      simp only
      refine bind_congr fun c => ?_
      rw [← key c (Or.inl hv)]
      simp only [map_pure]
    | some c =>
      simp only [pure_bind]
      rw [← key c (Or.inr hv)]
      simp only [map_pure]

/-- The real functionality's state seen in the batch hybrids. -/
def proj0B (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) : RState M W C (ℕ × Z) :=
  ⟨fun μ w => view s.2.1.flatten s.1.vis (μ, w), s.1.ctr, s.1.pend⟩

/-- `Sim_batch`'s state seen in the batch hybrids. -/
def proj2B (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) : RState M W C (ℕ × Z) :=
  ⟨fun μ w => lk s.1.vis (μ, w), s.1.ctr, s.1.pend⟩

lemma proj0B_step (t : Idx M W) (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) :
    Prod.map id proj0B <$> ((buImpl S κ commit wOf respond true false t).run s) =
      (brealImpl S κ commit wOf respond t).run (proj0B s) := by
  obtain ⟨v, h, f⟩ := s
  cases t with
  | coin n => simp only [buImpl, brealImpl, Prod.map, StateT.run_mk, map_bind, map_pure]; rfl
  | reveal => simp only [buImpl, brealImpl, Prod.map, proj0B, StateT.run_mk, map_pure]; rfl
  | hash μ w =>
    simp only [buImpl, brealImpl, StateT.run_mk, ite_true, realChal, proj0B]
    cases hh : lk h.flatten (μ, w) with
    | some c =>
      have hv : view h.flatten v.vis (μ, w) = some c := by simp [view, hh]
      simp only [hv, pure_bind, map_pure, Prod.map]
      congr 2
      simp only [proj0B, RState.mk.injEq, and_true]
      exact (upd_eq_self (fun μ w => view h.flatten v.vis (μ, w)) μ w c hv).symm
    | none =>
      have hv : view h.flatten v.vis (μ, w) = lk v.vis (μ, w) := by simp [view, hh]
      simp only [hv, visHash]
      cases hl : lk v.vis (μ, w) with
      | some c =>
        simp only [pure_bind, map_pure, Prod.map]
        congr 2
        simp only [proj0B, RState.mk.injEq, and_true]
        exact (upd_eq_self (fun μ w => view h.flatten v.vis (μ, w)) μ w c (by simp [hv, hl])).symm
      | none =>
        simp only [map_bind, map_pure, Prod.map]
        refine bind_congr fun c => ?_
        congr 2
        simp only [proj0B, RState.mk.injEq, and_true]
        funext μ' w'
        rw [upd_apply]
        simp only [view, lk_cons]
        by_cases hx : (μ, w) = (μ', w')
        · rw [← hx]; simp [hh]
        · simp [hx]
  | launch μ =>
    simp only [buImpl, brealImpl, StateT.run_mk, proj0B]
    split_ifs with hc
    · have := ubatch_proj0 commit wOf respond μ S 0 none v.vis [] h.flatten
      simp only [List.nil_append] at this
      rw [← this, Functor.map_map, Functor.map_map]
      rfl
    · simp only [Prod.map, map_pure]; rfl

/-- `G₀` is the batched functionality. -/
theorem run'_bG0_eq_real {α : Type} (oa : OracleComp (bspec M W C Z) α)
    (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) :
    (simulateQ (buImpl S κ commit wOf respond true false) oa).run' s =
      (simulateQ (brealImpl S κ commit wOf respond) oa).run' (proj0B s) :=
  run'_simulateQ_eq_of_query_map_eq _ _ proj0B (proj0B_step S κ commit wOf respond) oa s

section Sim

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

/-- `G₂`'s batch is `Sim_batch`'s in distribution, given `lem:shift`. -/
lemma ubatch_proj2
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (μ : M) (k : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z)) (vis hidB hidOld),
    ((fun r => (r.1, r.2.1, fun μ' w' => lk r.2.2.1 (μ', w'))) <$>
      ubatch commit wOf respond true μ k i acc vis hidB hidOld) =ᵈ
      sbatch simAtt simPoint μ k i acc (fun μ' w' => lk vis (μ', w')) := by
  induction k with
  | zero => intro i acc vis hidB hidOld; exact eq_to_evalDistEq (by simp [ubatch, sbatch])
  | succ k ih =>
    intro i acc vis hidB hidOld
    let cons : C → List C × Option (ℕ × Z) × (M → W → Option C) →
        List C × Option (ℕ × Z) × (M → W → Option C) := fun c r => (c :: r.1, r.2)
    -- the continuation after one attempt, in projected form
    have hcont : ∀ y c, ((ubatch commit wOf respond true μ k (i + 1)
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).1
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.1
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.2 hidOld) >>= fun rest =>
          pure ((c :: rest.1, rest.2.1, fun μ' w' => lk rest.2.2.1 (μ', w')) :
            List C × Option (ℕ × Z) × (M → W → Option C))) =ᵈ
        (cons c <$> sbatch simAtt simPoint μ k (i + 1)
          (bnext acc i (respond y c) (μ, wOf y) c vis hidB).1
          (fun μ' w' => lk (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.1 (μ', w'))) := by
      intro y c
      have := (ih (i + 1) (bnext acc i (respond y c) (μ, wOf y) c vis hidB).1
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.1
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.2 hidOld).map (cons c)
      simpa only [Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
        pure_bind] using this
    simp only [ubatch, sbatch, chalU, ite_true, map_bind, map_pure]
    refine (EvalDistEq.bind_right commit fun y => EvalDistEq.bind_right _ fun c => hcont y c).trans ?_
    refine (EvalDistEq.bind_bind_swap commit ($ᵗ C) _).trans ?_
    refine EvalDistEq.bind_right _ fun c => ?_
    cases acc with
    | some a =>
      simp only [bnext, pure_bind, simCache]
      refine (EvalDistEq.bind_const commit _).trans (eq_to_evalDistEq ?_)
      simp [cons, map_eq_bind_pure_comp]
    | none =>
      let K : Option (Z × W) → ProbComp (List C × Option (ℕ × Z) × (M → W → Option C)) :=
        fun o => cons c <$> sbatch simAtt simPoint μ k (i + 1) (o.map fun p => (i, p.1))
          (cacheOf (fun μ' w' => lk vis (μ', w')) μ c o)
      have hK : ∀ y, (cons c <$> sbatch simAtt simPoint μ k (i + 1)
          (bnext none i (respond y c) (μ, wOf y) c vis hidB).1
          (fun μ' w' => lk (bnext none i (respond y c) (μ, wOf y) c vis hidB).2.1 (μ', w'))) =
          K (realOut wOf respond y c) := by
        intro y
        simp only [K, realOut, bnext]
        cases hr : (respond y c).1
        · simp [cacheOf]
        · simp only [ite_true, Option.map_some, cacheOf]
          congr 2
          funext μ' w'
          rw [upd_apply, lk_cons]
      simp only [hK]
      have h1 : (commit >>= fun y => K (realOut wOf respond y c)) =
          ((fun y => realOut wOf respond y c) <$> commit) >>= K := by
        rw [bind_map_left]
      rw [h1]
      refine ((hshift c).bind_left K).trans (eq_to_evalDistEq ?_)
      rw [bind_map_left]
      refine bind_congr fun o => ?_
      cases o with
      | none => simp [K, cons, cacheOf, simCache, map_eq_bind_pure_comp]
      | some z => simp [K, cons, cacheOf, simCache, map_eq_bind_pure_comp]

lemma proj2B_step
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (t : Idx M W) (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) :
    (Prod.map id proj2B <$> ((buImpl S κ commit wOf respond false true t).run s)) =ᵈ
      ((bsimImpl S κ simAtt simPoint t).run (proj2B s)) := by
  obtain ⟨v, h, f⟩ := s
  cases t with
  | coin n =>
    exact eq_to_evalDistEq (by
      simp only [buImpl, bsimImpl, Prod.map, StateT.run_mk, map_bind, map_pure]; rfl)
  | reveal =>
    exact eq_to_evalDistEq (by
      simp only [buImpl, bsimImpl, Prod.map, proj2B, StateT.run_mk, map_pure]; rfl)
  | hash μ w =>
    refine eq_to_evalDistEq ?_
    simp only [buImpl, bsimImpl, StateT.run_mk, Bool.false_eq_true, ite_false, realChal, proj2B,
      visHash]
    cases hl : lk v.vis (μ, w) with
    | some c =>
      simp only [pure_bind, map_pure, Prod.map]
      congr 2
      simp only [proj2B, RState.mk.injEq, and_true]
      exact (upd_eq_self (fun μ w => lk v.vis (μ, w)) μ w c (by simp [hl])).symm
    | none =>
      simp only [map_bind, map_pure, Prod.map]
      refine bind_congr fun c => ?_
      congr 2
      simp only [proj2B, RState.mk.injEq, and_true]
      funext μ' w'
      rw [upd_apply, lk_cons]
  | launch μ =>
    simp only [buImpl, bsimImpl, StateT.run_mk, proj2B]
    split_ifs with hc
    · have := (ubatch_proj2 commit wOf respond simAtt simPoint hshift μ S 0 none v.vis []
        h.flatten).map (fun r => ((some r.1 : (bspec M W C Z).Range (.launch μ)),
          (⟨r.2.2, addS v.ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z))))
      simp only [Functor.map_map] at this
      simp only [Functor.map_map, Prod.map, id, proj2B]
      exact this
    · exact eq_to_evalDistEq (by simp only [Prod.map, map_pure]; rfl)

/-- `G₂` is `Sim_batch` in distribution, given `lem:shift`. -/
theorem run'_bG2_evalDistEq_sim
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    {α : Type} (oa : OracleComp (bspec M W C Z) α)
    (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) :
    ((simulateQ (buImpl S κ commit wOf respond false true) oa).run' s) =ᵈ
      ((simulateQ (bsimImpl S κ simAtt simPoint) oa).run' (proj2B s)) := by
  have h := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ proj2B
    (proj2B_step S κ commit wOf respond simAtt simPoint hshift) oa s
  have h' := h.map Prod.fst
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id] using h'

end Sim

end LeanGames.Batch
