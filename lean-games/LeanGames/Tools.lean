import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import VCVio.OracleComp.EvalDist.Sum
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Generic tools for the game hops

* `size_le_of_queryBound`: a state size that grows by at most one on two kinds of query stays
  below its start plus the two query bounds.
* `prEvent_exists_list_le`: union bound over a list.
* `measureETVDist_bind_le_prEvent`: two continuations that agree off an event are within that
  event's probability.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames

universe u

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α σ : Type}

/-- A size that grows by at most one on queries in `S₁` or `S₂` and never otherwise ends below
its start plus the two query bounds, on every reachable output. -/
theorem size_le_of_queryBound
    (impl : QueryImpl spec (StateT σ ProbComp)) (sz : σ → ℕ)
    (S₁ S₂ : ι → Prop) [DecidablePred S₁] [DecidablePred S₂]
    (hstep : ∀ t s, ∀ z ∈ support ((impl t).run s),
      sz z.2 ≤ sz s + (if S₁ t then 1 else 0) + (if S₂ t then 1 else 0))
    (oa : OracleComp spec α) {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP S₁ n₁) (h₂ : oa.IsQueryBoundP S₂ n₂) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s₀), sz z.2 ≤ sz s₀ + n₁ + n₂ := by
  induction oa using OracleComp.inductionOn generalizing s₀ n₁ n₂ with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    show sz s₀ ≤ _
    omega
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    have h := ih us.1 (h₁.2 us.1) (h₂.2 us.1) us.2 z hz
    have hs := hstep t s₀ us hus
    split_ifs at h hs with ha hb hb
    · have := h₁.1.resolve_left (not_not.2 ha)
      have := h₂.1.resolve_left (not_not.2 hb)
      omega
    · have := h₁.1.resolve_left (not_not.2 ha)
      omega
    · have := h₂.1.resolve_left (not_not.2 hb)
      omega
    · omega

/-- Union bound over a list. -/
theorem prEvent_exists_list_le {β : Type} (mx : ProbComp α) (L : List β) (p : β → α → Prop) :
    Pr{let x ← mx}[∃ b ∈ L, p b x] ≤ (L.map fun b => Pr{let x ← mx}[p b x]).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (prEvent_or_le mx _ _).trans (add_le_add le_rfl ih)

/-- A list sum of terms each at most `ε` is at most `length * ε`. -/
theorem list_sum_map_le {β : Type} (L : List β) (f : β → ℝ≥0∞) {ε : ℝ≥0∞}
    (h : ∀ b ∈ L, f b ≤ ε) : (L.map f).sum ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm (L.length * ε)]
    exact add_le_add (h b (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Two continuations of a common draw that agree off an event are within that event's
probability in total variation. -/
theorem measureETVDist_bind_le_prEvent {β : Type} [MeasurableSpace β] (mx : ProbComp α)
    (f g : α → ProbComp β) (bad : α → Prop) (hfg : ∀ a, ¬ bad a → f a = g a) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ Pr{let x ← mx}[bad x] := by
  classical
  refine (measureETVDist_bind_left_le_tsum mx f g).trans ?_
  rw [prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : bad a
  · simp only [ha, ite_true]
    exact mul_le_of_le_one_right' (measureETVDist_le_one _ _)
  · simp [ha, hfg a ha]

end LeanGames
