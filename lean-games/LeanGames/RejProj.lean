import LeanGames.RejGames

/-!
# `thm:rej`: the end hybrids are the real functionality and the simulator

* `G₀` projects exactly onto `F^leak` (`run'_real_eq_G0`): hidden and visible entries together
  form the lazily sampled oracle.
* `G₂` projects onto `Sim` in distribution (`run'_G2_evalDistEq_sim`), under the `lem:shift`
  hypothesis `hshift`: for every challenge seed, the accept bit, `z` and the programmed point of a
  real attempt have the simulator's joint distribution.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Rej

variable {M W C Z : Type} [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

lemma lk_cons {P : Type} [DecidableEq P] (l : List (P × C)) (x' x : P) (c : C) :
    lk ((x', c) :: l) x = if x' = x then some c else lk l x := by
  by_cases h : x' = x <;> simp [lk, List.find?_cons, h]

lemma upd_eq_self (f : M → W → Option C) (μ : M) (w : W) (c : C) (h : f μ w = some c) :
    upd f μ w c = f := by
  funext μ' w'
  by_cases hx : μ' = μ ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := hx; simp [upd, h]
  · simp [upd, hx]

lemma upd_apply (f : M → W → Option C) (μ μ' : M) (w w' : W) (c : C) :
    upd f μ w c μ' w' = if (μ, w) = (μ', w') then some c else f μ' w' := by
  by_cases hx : μ' = μ ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := hx; simp [upd]
  · simp only [upd, hx, ite_false]
    rw [if_neg]
    rintro h
    simp only [Prod.mk.injEq] at h
    exact hx ⟨h.1.symm, h.2.symm⟩

/-- The real functionality's state seen in the hybrids: hidden and visible entries together. -/
def proj0 (s : VS M W C Z × List ((M × W) × C) × Bool) : RState M W C Z :=
  ⟨fun μ w => view s.2.1 s.1.vis (μ, w), s.1.ctr, s.1.pend⟩

/-- The simulator's state seen in the hybrids: visible entries only. -/
def proj2 (s : VS M W C Z × List ((M × W) × C) × Bool) : RState M W C Z :=
  ⟨fun μ w => lk s.1.vis (μ, w), s.1.ctr, s.1.pend⟩

lemma view_rec (h vis : List ((M × W) × C)) (x : M × W) (c : C) (r : Bool × Z)
    (hc : view h vis x = none ∨ view h vis x = some c) (y : M × W) :
    view ((recGhost x c r).toList ++ h) (if r.1 then (x, c) :: vis else vis) y =
      if x = y then some c else view h vis y := by
  cases hr : r.1
  · simp only [recGhost, hr, Bool.false_eq_true, ite_false, Option.toList_some,
      List.singleton_append, view, lk_cons]
    by_cases hxy : x = y <;> simp [hxy]
  · simp only [recGhost, hr, ite_true, Option.toList_none, List.nil_append, view, lk_cons]
    by_cases hxy : x = y
    · subst hxy
      cases hh : lk h x with
      | none => simp
      | some c' =>
        simp only [view, hh] at hc
        simp only [ite_true]
        rcases hc with hc | hc
        · exact absurd hc (by simp)
        · exact hc
    · simp [hxy]

lemma proj0_hash (μ : M) (w : W) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    Prod.map id proj0 <$> ((uImpl κ commit wOf respond true false (.hash μ w)).run s) =
      (realImpl κ commit wOf respond (.hash μ w)).run (proj0 s) := by
  obtain ⟨v, h, f⟩ := s
  simp only [uImpl, realImpl, StateT.run_mk, ite_true, realChal, proj0]
  cases hh : lk h (μ, w) with
  | some c =>
    have hv : view h v.vis (μ, w) = some c := by simp [view, hh]
    simp only [hv, pure_bind, map_pure, Prod.map]
    congr 2
    simp only [proj0, RState.mk.injEq, and_true]
    exact (upd_eq_self (fun μ w => view h v.vis (μ, w)) μ w c hv).symm
  | none =>
    have hv : view h v.vis (μ, w) = lk v.vis (μ, w) := by simp [view, hh]
    simp only [hv, visHash]
    cases hl : lk v.vis (μ, w) with
    | some c =>
      simp only [pure_bind, map_pure, Prod.map]
      congr 2
      simp only [proj0, RState.mk.injEq, and_true]
      exact (upd_eq_self (fun μ w => view h v.vis (μ, w)) μ w c (by simp [hv, hl])).symm
    | none =>
      simp only [map_bind, map_pure, Prod.map]
      refine bind_congr fun c => ?_
      congr 2
      simp only [proj0, RState.mk.injEq, and_true]
      funext μ' w'
      rw [upd_apply]
      simp only [view, lk_cons]
      by_cases hx : (μ, w) = (μ', w')
      · rw [← hx]; simp [hh]
      · simp [hx]

lemma proj0_launch (μ : M) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    Prod.map id proj0 <$> ((uImpl κ commit wOf respond true false (.launch μ)).run s) =
      (realImpl κ commit wOf respond (.launch μ)).run (proj0 s) := by
  obtain ⟨v, h, f⟩ := s
  simp only [uImpl, realImpl, StateT.run_mk, proj0]
  split_ifs with hc
  · simp only [map_bind, map_pure]
    refine bind_congr fun y => ?_
    simp only [chalU, Bool.false_eq_true, ite_false, realChal]
    cases hv : view h v.vis (μ, wOf y) with
    | none =>
      simp only
      refine bind_congr fun c => ?_
      simp only [Prod.map, id, recState]
      congr 2
      simp only [proj0, RState.mk.injEq, and_true]
      funext μ' w'
      rw [view_rec h v.vis (μ, wOf y) c (respond y c) (Or.inl hv), upd_apply]
    | some c =>
      simp only [pure_bind, Prod.map, id, recState]
      congr 2
      simp only [proj0, RState.mk.injEq, and_true]
      funext μ' w'
      rw [view_rec h v.vis (μ, wOf y) c (respond y c) (Or.inr hv), upd_apply]
  · simp only [Prod.map, proj0, map_pure]; rfl

lemma proj0_step (t : Idx M W) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    Prod.map id proj0 <$> ((uImpl κ commit wOf respond true false t).run s) =
      (realImpl κ commit wOf respond t).run (proj0 s) := by
  cases t with
  | coin n => simp only [uImpl, realImpl, Prod.map, StateT.run_mk, map_bind, map_pure]; rfl
  | hash μ w => exact proj0_hash κ commit wOf respond μ w s
  | launch μ => exact proj0_launch κ commit wOf respond μ s
  | reveal => simp only [uImpl, realImpl, Prod.map, proj0, StateT.run_mk, map_pure]; rfl

/-- `G₀` is `F^leak`: outputs agree from corresponding states. -/
theorem run'_G0_eq_real {α : Type} (oa : OracleComp (spec M W C Z) α)
    (s : VS M W C Z × List ((M × W) × C) × Bool) :
    (simulateQ (uImpl κ commit wOf respond true false) oa).run' s =
      (simulateQ (realImpl κ commit wOf respond) oa).run' (proj0 s) :=
  run'_simulateQ_eq_of_query_map_eq _ _ proj0 (proj0_step κ commit wOf respond) oa s

section Sim

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

/-- A real attempt's opening with its commitment point: `some (z, w)` if accepted. -/
def realOut (y : St) (c : C) : Option (Z × W) :=
  if (respond y c).1 then some ((respond y c).2, wOf y) else none

/-- Programming the accepted point of an opening. -/
def cacheOf (cache : M → W → Option C) (μ : M) (c : C) : Option (Z × W) → M → W → Option C
  | some (_, w) => upd cache μ w c
  | none => cache

lemma eq_to_evalDistEq {β : Type} {mx my : ProbComp β} (h : mx = my) : mx =ᵈ my := h ▸ EvalDistEq.rfl

lemma proj2_hash (μ : M) (w : W) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    Prod.map id proj2 <$> ((uImpl κ commit wOf respond false true (.hash μ w)).run s) =
      (simImpl κ simAtt simPoint (.hash μ w)).run (proj2 s) := by
  obtain ⟨v, h, f⟩ := s
  simp only [uImpl, simImpl, StateT.run_mk, Bool.false_eq_true, ite_false, realChal, proj2,
    visHash]
  cases hl : lk v.vis (μ, w) with
  | some c =>
    simp only [pure_bind, map_pure, Prod.map]
    congr 2
    simp only [proj2, RState.mk.injEq, and_true]
    exact (upd_eq_self (fun μ w => lk v.vis (μ, w)) μ w c (by simp [hl])).symm
  | none =>
    simp only [map_bind, map_pure, Prod.map]
    refine bind_congr fun c => ?_
    congr 2
    simp only [proj2, RState.mk.injEq, and_true]
    funext μ' w'
    rw [upd_apply, lk_cons]

lemma proj2_launch
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (μ : M) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    (Prod.map id proj2 <$> ((uImpl κ commit wOf respond false true (.launch μ)).run s)) =ᵈ
      ((simImpl κ simAtt simPoint (.launch μ)).run (proj2 s)) := by
  obtain ⟨v, h, f⟩ := s
  simp only [uImpl, simImpl, StateT.run_mk, proj2, chalU, ite_true]
  split_ifs with hc
  · let K : C → Option (Z × W) → (spec M W C Z).Range (.launch μ) × RState M W C Z := fun c o =>
      (some c, ⟨cacheOf (fun μ w => lk v.vis (μ, w)) μ c o, incr v.ctr μ, some (o.map Prod.fst)⟩)
    have hmid : (commit >>= fun y => ($ᵗ C) >>= fun c =>
        (pure (K c (realOut wOf respond y c)) : ProbComp _)) =ᵈ
        (($ᵗ C) >>= fun c => K c <$> ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c)) := by
      refine (EvalDistEq.bind_bind_swap commit ($ᵗ C) _).trans ?_
      refine EvalDistEq.bind_right _ fun c => ?_
      have := (hshift c).map (K c)
      simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using this
    convert hmid using 1
    · simp only [map_bind, map_pure]
      refine bind_congr fun y => bind_congr fun c => ?_
      simp only [Prod.map, id, K, realOut, recState, proj2]
      cases hr : (respond y c).1
      · simp [outcome, hr, cacheOf]
      · simp only [hr, ite_true, cacheOf, outcome, Option.map_some]
        congr 2
        simp only [RState.mk.injEq, and_true]
        funext μ' w'
        rw [upd_apply, lk_cons]
    · refine bind_congr fun c => ?_
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun o => ?_
      cases o <;> simp [K, cacheOf, simCache]
  · exact eq_to_evalDistEq (by simp only [Prod.map, proj2, map_pure]; rfl)

lemma proj2_step
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (t : Idx M W) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    (Prod.map id proj2 <$> ((uImpl κ commit wOf respond false true t).run s)) =ᵈ
      ((simImpl κ simAtt simPoint t).run (proj2 s)) := by
  cases t with
  | coin n =>
    exact eq_to_evalDistEq (by
      simp only [uImpl, simImpl, Prod.map, StateT.run_mk, map_bind, map_pure]; rfl)
  | hash μ w => exact eq_to_evalDistEq (proj2_hash κ commit wOf respond simAtt simPoint μ w s)
  | launch μ => exact proj2_launch κ commit wOf respond simAtt simPoint hshift μ s
  | reveal =>
    exact eq_to_evalDistEq (by
      simp only [uImpl, simImpl, Prod.map, proj2, StateT.run_mk, map_pure]; rfl)

/-- `G₂` is `Sim` in distribution, given `lem:shift` (`hshift`). -/
theorem run'_G2_evalDistEq_sim
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    {α : Type} (oa : OracleComp (spec M W C Z) α) (s : VS M W C Z × List ((M × W) × C) × Bool) :
    ((simulateQ (uImpl κ commit wOf respond false true) oa).run' s) =ᵈ
      ((simulateQ (simImpl κ simAtt simPoint) oa).run' (proj2 s)) := by
  have h := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ proj2
    (proj2_step κ commit wOf respond simAtt simPoint hshift) oa s
  have h' := h.map Prod.fst
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id] using h'

end Sim

end LeanGames.Rej
