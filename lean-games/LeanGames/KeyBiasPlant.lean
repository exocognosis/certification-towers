import LeanGames.Tools
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# `prop:keybias`: planting a value of a lazily sampled oracle at time 0

A lazily sampled oracle on points `x : X` with answers in `R x`, each drawn from `D x` on the
first query and cached (`lazyImpl`), alongside uniform coins. The cache is a dependent function
`(x : X) → Option (R x)`.

* `plant_core`: fixing the value at a point `x` that is not yet cached to a fresh sample
  `c ← D x` before the computation starts leaves the output distribution unchanged. No answer is
  ever changed and no event is excluded: a query at `x` receives `c`, as it would receive the
  lazily drawn value.
* `plant_view`: for a guess `j` drawn uniformly from `Fin M`, planting at a point chosen from
  `j` (e.g. the `j`-th run's seed) gives the pair `(j, view)` the distribution of an
  independent uniform `j` and the unplanted view.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.KeyBias

/-- Queries of the core game: uniform coins and the lazily sampled oracle. -/
inductive CIdx (X : Type) where
  | coin (n : ℕ)
  | ro (x : X)

/-- Answers: a uniform `Fin (n+1)` for a coin, `R x` at point `x`. -/
def cspec (X : Type) (R : X → Type) : OracleSpec (CIdx X) := fun
  | .coin n => Fin (n + 1)
  | .ro x => R x

variable {X : Type} {R : X → Type} [DecidableEq X]

/-- The cache of the lazily sampled oracle. -/
abbrev Cache (X : Type) (R : X → Type) := (x : X) → Option (R x)

/-- The empty cache. -/
def Cache.empty : Cache X R := fun _ => none

/-- The lazily sampled oracle: on the first query at `x` it draws from `D x` and caches it. -/
def lazyImpl (D : (x : X) → ProbComp (R x)) :
    QueryImpl (cspec X R) (StateT (Cache X R) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .ro x => StateT.mk fun s =>
      match s x with
      | some c => pure (c, s)
      | none => do
          let c ← D x
          pure (c, Function.update s x (some c))

variable (D : (x : X) → ProbComp (R x))

/-- One query step of the lazy oracle, unfolded (a helper for `plant_core`, `prop:keybias`). -/
lemma lazy_run'_query_bind {α : Type} (t : CIdx X) (k : (cspec X R).Range t → OracleComp (cspec X R) α)
    (s : Cache X R) :
    (simulateQ (lazyImpl D) (liftM (OracleSpec.query (spec := cspec X R) t) >>= k)).run' s =
      ((lazyImpl D t).run s >>= fun us => (simulateQ (lazyImpl D) (k us.1)).run' us.2) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run'_eq, StateT.run_bind, map_bind]

/-- **Planting (`prop:keybias`, time-0 presampling).** Fixing the oracle's value at a point `x`
not yet cached to a fresh sample `c ← D x` before the computation runs leaves the output
distributed as with lazy sampling.

Differences from the paper (`prop:keybias`): one lazily sampled oracle with answers from `D`
stands for ExpandA (and, in `KeyBiasGame`, for the runs' keys); the ideal `F^(R_key)`,
`ε_MPC^Key` and corruption (static or adaptive) are not modelled here; the paper's "no answer is
changed, a later run with `ρ_i = ρ` receives `A*`" is the statement for every computation, with
no collision hypothesis. -/
theorem plant_core {α : Type} (oa : OracleComp (cspec X R) α) :
    ∀ (s : Cache X R) (x : X), s x = none →
      (do let c ← D x; (simulateQ (lazyImpl D) oa).run' (Function.update s x (some c))) =ᵈ
        (simulateQ (lazyImpl D) oa).run' s := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s x _
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact EvalDistEq.bind_const _ _
  | query_bind t k ih =>
    intro s x hx
    simp only [lazy_run'_query_bind]
    cases t with
    | coin n =>
      simp only [lazyImpl, StateT.run_mk, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun i => ih i s x hx
    | ro y =>
      by_cases hy : y = x
      · subst hy
        simp only [lazyImpl, StateT.run_mk, hx, Function.update_self, pure_bind, bind_assoc]
        exact EvalDistEq.rfl
      · have hux : ∀ c : R x, Function.update s x (some c) y = s y := fun c =>
          Function.update_of_ne hy _ _
        cases hsy : s y with
        | some c' =>
          simp only [lazyImpl, StateT.run_mk, hux, hsy, pure_bind]
          exact ih c' s x hx
        | none =>
          simp only [lazyImpl, StateT.run_mk, hux, hsy, bind_assoc, pure_bind]
          refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
          refine EvalDistEq.bind_right _ fun c' => ?_
          have hx' : Function.update s y (some c') x = none := by
            rw [Function.update_of_ne (Ne.symm hy)]; exact hx
          refine EvalDistEq.trans ?_ (ih c' _ x hx')
          refine EvalDistEq.bind_right _ fun c => ?_
          rw [Function.update_comm hy]

/-- **Planting with a uniform guess (`prop:keybias`).** Draw the guess `j` uniformly from
`Fin M` and the designated points `ρ ← pts` (any distribution, e.g. the runs' seeds), then fix
the oracle's value at `ρ j` to an external sample `A ← D (ρ j)` before the computation runs.
The pair `(j, view)` is distributed as an independent uniform `j` and the view of the unplanted
game. The computation may depend on all the points (it reveals them when it chooses).

Differences from the paper (`prop:keybias`): one lazily sampled oracle with answers from `D`
stands for ExpandA (and, in `KeyBiasGame`, for the runs' keys); the ideal `F^(R_key)`,
`ε_MPC^Key` and corruption (static or adaptive) are not modelled here; the paper's "no answer is
changed, a later run with `ρ_i = ρ` receives `A*`" is the statement for every computation, with
no collision hypothesis.
Here the designated points are drawn eagerly by `pts`; `KeyBiasGame` instead draws them lazily
through the oracle itself and proves the time-0 draw of run `j`'s point (`msis_plant_eq`). -/
theorem plant_view {M : ℕ} [NeZero M] {Pt α : Type} (pts : ProbComp Pt) (pt : Pt → Fin M → X)
    (oa : Pt → OracleComp (cspec X R) α) :
    (do let j ← $ᵗ Fin M
        let ρ ← pts
        let A ← D (pt ρ j)
        let z ← (simulateQ (lazyImpl D) (oa ρ)).run' (Function.update Cache.empty (pt ρ j) (some A))
        pure (j, z)) =ᵈ
      (do let j ← $ᵗ Fin M
          let z ← (do let ρ ← pts; (simulateQ (lazyImpl D) (oa ρ)).run' Cache.empty)
          pure (j, z)) := by
  refine EvalDistEq.bind_right _ fun j => ?_
  simp only [bind_assoc]
  refine EvalDistEq.bind_right _ fun ρ => ?_
  have h := plant_core D (oa ρ) Cache.empty (pt ρ j) rfl
  simpa only [bind_assoc] using EvalDistEq.bind_left h fun z => pure (j, z)

end LeanGames.KeyBias
