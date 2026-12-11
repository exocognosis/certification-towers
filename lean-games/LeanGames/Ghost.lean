import LeanGames.Tools

/-!
# Ghost points hit by later probes

A game whose state is a visible part `v : V`, a list of ghost values and a flag. Each query runs a
visible step `step t v`, which returns the answer, the next visible state and possibly one new
ghost value; the flag is raised when the query `t` probes (`probe t g`) a ghost value `g` already
in the list. Ghost values never influence answers or visible states.

`prEvent_ghost_flag_le`: if each new ghost value is, conditionally on the step's visible outcome
(answer and next visible state), probed by any fixed query with probability at most `δ`, then a
computation making at most `q` probing queries and at most `A` ghost-creating queries raises the
flag with probability at most `q * A * δ`.

This is the conditional union bound used in the hop that stops programming rejected attempts:
a rejected attempt's commitment point is a ghost value, and the visible outcome of the attempt
(its challenge seed and the accept bit `0`) conditions it.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α V G : Type}

/-- The ghost game handler built from a visible step and a probe predicate. -/
def ghostImpl (step : (t : ι) → V → ProbComp (spec.Range t × V × Option G))
    (probe : ι → G → Bool) : QueryImpl spec (StateT (V × List G × Bool) ProbComp) :=
  fun t => StateT.mk fun s =>
    (fun z => (z.1, (z.2.1, z.2.2.toList ++ s.2.1, s.2.2 || s.2.1.any (probe t)))) <$>
      step t s.1

/-- Probability that the flag is raised, from visible state `v`, ghost list `h`, flag down. -/
noncomputable def ghostF (step : (t : ι) → V → ProbComp (spec.Range t × V × Option G))
    (probe : ι → G → Bool) (oa : OracleComp spec α) (v : V) (h : List G) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (ghostImpl step probe) oa).run (v, h, false)}[z.2.2.2 = true]

variable (step : (t : ι) → V → ProbComp (spec.Range t × V × Option G)) (probe : ι → G → Bool)

lemma ghost_run_query_bind (t : ι) (k : spec.Range t → OracleComp spec α) (s : V × List G × Bool) :
    (simulateQ (ghostImpl step probe) (liftM (spec.query t) >>= k)).run s =
      step t s.1 >>= fun z => (simulateQ (ghostImpl step probe) (k z.1)).run
        (z.2.1, z.2.2.toList ++ s.2.1, s.2.2 || s.2.1.any (probe t)) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]
  simp [ghostImpl, StateT.run_mk, bind_map_left]

/-- One-step recurrence for the flag probability. -/
lemma ghostF_query_bind_le (t : ι) (k : spec.Range t → OracleComp spec α) (v : V) (h : List G) :
    ghostF step probe (liftM (spec.query t) >>= k) v h ≤
      (h.countP (probe t) : ℝ≥0∞) +
        ∑' z, Pr{let x ← step t v}[x = z] * ghostF step probe (k z.1) z.2.1 (z.2.2.toList ++ h) := by
  unfold ghostF
  rw [ghost_run_query_bind, prEvent_bind_eq_tsum]
  have key : ∀ z : spec.Range t × V × Option G,
      Pr{let y ← (simulateQ (ghostImpl step probe) (k z.1)).run (z.2.1, z.2.2.toList ++ h,
          false || h.any (probe t))}[y.2.2.2 = true] ≤
        (h.countP (probe t) : ℝ≥0∞) + ghostF step probe (k z.1) z.2.1 (z.2.2.toList ++ h) := by
    intro z
    cases hb : h.any (probe t)
    · simp [ghostF]
    · have h1 : 1 ≤ (h.countP (probe t) : ℝ≥0∞) := by
        have : 0 < h.countP (probe t) := List.countP_pos_iff.2 (by simpa using hb)
        exact_mod_cast this
      exact (prEvent_le_one _).trans (h1.trans le_self_add)
  exact (tsum_le_tsum fun z => mul_le_mul' le_rfl (key z)).trans
    (tsum_prEvent_mul_le_add_of_le (step t v) fun z => le_rfl)

/-- An event on the two first components and a predicate on the third, as a sum over the third. -/
lemma prEvent_triple_eq_tsum {R O : Type} (mx : ProbComp (R × V × O)) (u : R) (v' : V)
    (Q : O → Prop) [DecidablePred Q] :
    Pr{let z ← mx}[z.1 = u ∧ z.2.1 = v' ∧ Q z.2.2] =
      ∑' g, if Q g then Pr{let z ← mx}[z = (u, v', g)] else 0 := by
  classical
  rw [prEvent_eq_tsum_ite, tsum_prod', tsum_eq_single u, tsum_prod',
    tsum_eq_single v']
  · refine tsum_congr fun g => ?_
    simp
  · intro b hb
    exact tsum_eq_zero_iff.2 fun g => by simp [hb]
  · intro b hb
    exact tsum_eq_zero_iff.2 fun p => by simp [hb]

/-- The two first components, as a sum over the third. -/
lemma prEvent_pair_eq_tsum {R O : Type} (mx : ProbComp (R × V × O)) (u : R) (v' : V) :
    Pr{let z ← mx}[z.1 = u ∧ z.2.1 = v'] = ∑' g, Pr{let z ← mx}[z = (u, v', g)] := by
  have h := prEvent_triple_eq_tsum mx u v' (fun _ => True)
  simpa using h

lemma ghostF_pure (a : α) (v : V) (h : List G) : ghostF step probe (pure a : OracleComp spec α) v h = 0 := by
  simp [ghostF]

lemma nat_budget (Sp Sg : Prop) [Decidable Sp] [Decidable Sg] (n q A : ℕ)
    (hq : ¬ Sp ∨ 0 < q) (hA : ¬ Sg ∨ 0 < A) :
    (if Sp then n else 0) + ((if Sg then n + 1 else n) + (if Sg then A - 1 else A)) *
      (if Sp then q - 1 else q) ≤ (n + A) * q := by
  by_cases hp : Sp <;> by_cases hg : Sg
  · have hq' : 0 < q := hq.resolve_left (not_not.2 hp)
    have hA' : 0 < A := hA.resolve_left (not_not.2 hg)
    simp only [hp, hg, ite_true]
    obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
    obtain ⟨A₀, rfl⟩ : ∃ A₀, A = A₀ + 1 := ⟨A - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  · have hq' : 0 < q := hq.resolve_left (not_not.2 hp)
    simp only [hp, hg, ite_true, ite_false]
    obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  · have hA' : 0 < A := hA.resolve_left (not_not.2 hg)
    simp only [hp, hg, ite_true, ite_false]
    obtain ⟨A₀, rfl⟩ : ∃ A₀, A = A₀ + 1 := ⟨A - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  · simp [hp, hg]

/-- Contribution of a new ghost value to later probes, summed over the ghost component. -/
lemma tsum_step_countP_le (Sg : ι → Prop) [DecidablePred Sg] {δ : ℝ≥0∞}
    (hng : ∀ t, ¬ Sg t → ∀ v, ∀ z ∈ support (step t v), z.2.2 = none)
    (hspread : ∀ t v (u : spec.Range t) (v' : V) (t₀ : ι),
      Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v' ∧ ∃ g, z.2.2 = some g ∧ probe t₀ g = true] ≤
        δ * Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v'])
    (t : ι) (v : V) (u : spec.Range t) (v' : V) (t₀ : ι) :
    ∑' g : Option G, Pr{let z ← step t v}[z = (u, v', g)] * (g.toList.countP (probe t₀) : ℝ≥0∞) ≤
      (if Sg t then δ else 0) * ∑' g : Option G, Pr{let z ← step t v}[z = (u, v', g)] := by
  classical
  have hrw : ∑' g : Option G, Pr{let z ← step t v}[z = (u, v', g)] *
      (g.toList.countP (probe t₀) : ℝ≥0∞) =
      Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v' ∧ ∃ g, z.2.2 = some g ∧ probe t₀ g = true] := by
    rw [prEvent_triple_eq_tsum (step t v) u v' (fun o => ∃ g, o = some g ∧ probe t₀ g = true)]
    refine tsum_congr fun o => ?_
    cases o with
    | none => simp
    | some g => cases hg : probe t₀ g <;> simp [hg]
  rw [hrw, ← prEvent_pair_eq_tsum]
  split_ifs with hS
  · exact hspread t v u v' t₀
  · rw [prEvent_eq_zero_of_forall_mem_support]
    · simp
    · intro z hz ⟨_, _, g, hg, _⟩
      rw [hng t hS v z hz] at hg
      exact absurd hg (by simp)

lemma tsum_reindex {K : Type} (F : (V × Option G) × K → ℝ≥0∞) :
    ∑' p, F p = ∑' k, ∑' v', ∑' g, F ((v', g), k) := by
  rw [tsum_prod', tsum_comm]
  exact tsum_congr fun k => tsum_prod'

/-- Main induction: weighted initial states whose ghost lists are hit by any fixed probe with
weight at most `n * δ` (against every test function of the visible state). -/
theorem ghost_weighted_le (Sp Sg : ι → Prop) [DecidablePred Sp] [DecidablePred Sg] {δ : ℝ≥0∞}
    (hnp : ∀ t, ¬ Sp t → ∀ g, probe t g = false)
    (hng : ∀ t, ¬ Sg t → ∀ v, ∀ z ∈ support (step t v), z.2.2 = none)
    (hspread : ∀ t v (u : spec.Range t) (v' : V) (t₀ : ι),
      Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v' ∧ ∃ g, z.2.2 = some g ∧ probe t₀ g = true] ≤
        δ * Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v'])
    (oa : OracleComp spec α) :
    ∀ {K : Type} (w : K → ℝ≥0∞) (vk : K → V) (hk : K → List G) (n q A : ℕ),
      oa.IsQueryBoundP Sp q → oa.IsQueryBoundP Sg A →
      (∀ t₀ (f : V → ℝ≥0∞), ∑' k, w k * ((hk k).countP (probe t₀) : ℝ≥0∞) * f (vk k) ≤
        n * δ * ∑' k, w k * f (vk k)) →
      ∑' k, w k * ghostF step probe oa (vk k) (hk k) ≤
        (((n + A) * q : ℕ) : ℝ≥0∞) * δ * ∑' k, w k := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro K w vk hk n q A _ _ _
    simp [ghostF_pure]
  | query_bind t k ih =>
    intro K w vk hk n q A hq hA hc
    rw [isQueryBoundP_query_bind_iff] at hq hA
    set n' := if Sg t then n + 1 else n with hn'
    set q' := if Sp t then q - 1 else q with hq'
    set A' := if Sg t then A - 1 else A with hA'
    -- notation for the step's singleton masses
    let P : K → spec.Range t × V × Option G → ℝ≥0∞ := fun k z => Pr{let x ← step t (vk k)}[x = z]
    let M : ℝ≥0∞ := ∑' k, w k
    -- weights for the continuation at answer `u`
    let wu : spec.Range t → (V × Option G) × K → ℝ≥0∞ := fun u p => w p.2 * P p.2 (u, p.1)
    let vku : (V × Option G) × K → V := fun p => p.1.1
    let hku : (V × Option G) × K → List G := fun p => p.1.2.toList ++ hk p.2
    -- condition for the continuation
    have hcu : ∀ u, ∀ t₀ (f : V → ℝ≥0∞), ∑' p, wu u p * ((hku p).countP (probe t₀) : ℝ≥0∞) *
        f (vku p) ≤ n' * δ * ∑' p, wu u p * f (vku p) := by
      intro u t₀ f
      have hsplit : ∀ p : (V × Option G) × K, wu u p * ((hku p).countP (probe t₀) : ℝ≥0∞) *
          f (vku p) = w p.2 * ((hk p.2).countP (probe t₀) : ℝ≥0∞) * (P p.2 (u, p.1) * f p.1.1) +
            w p.2 * (P p.2 (u, p.1) * (p.1.2.toList.countP (probe t₀) : ℝ≥0∞) * f p.1.1) := by
        intro p
        simp only [wu, hku, vku, List.countP_append, Nat.cast_add]
        ring
      simp only [hsplit]
      rw [tsum_add]
      -- first part: the existing ghosts, through the hypothesis with a pushed test function
      have h1 : ∑' p : (V × Option G) × K, w p.2 * ((hk p.2).countP (probe t₀) : ℝ≥0∞) *
          (P p.2 (u, p.1) * f p.1.1) ≤ n * δ * ∑' p, wu u p * f (vku p) := by
        have := hc t₀ (fun v => ∑' x : V × Option G,
          Pr{let y ← step t v}[y = (u, x)] * f x.1)
        rw [tsum_prod', tsum_comm]
        simp only [ENNReal.tsum_mul_left] at this ⊢
        refine this.trans_eq ?_
        rw [tsum_prod', tsum_comm]
        simp only [wu, vku, P, mul_assoc, ENNReal.tsum_mul_left]
      -- second part: the new ghost of this step
      have h2 : ∑' p : (V × Option G) × K,
          w p.2 * (P p.2 (u, p.1) * (p.1.2.toList.countP (probe t₀) : ℝ≥0∞) * f p.1.1) ≤
          (if Sg t then δ else 0) * ∑' p, wu u p * f (vku p) := by
        rw [tsum_reindex, tsum_reindex (fun p => wu u p * f (vku p))]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun v' => ?_
        have := tsum_step_countP_le step probe Sg hng hspread t (vk k) u v' t₀
        calc ∑' g : Option G, w k * (P k (u, v', g) *
              ((g.toList.countP (probe t₀) : ℕ) : ℝ≥0∞) * f v')
            = w k * f v' * ∑' g : Option G, Pr{let z ← step t (vk k)}[z = (u, v', g)] *
              ((g.toList.countP (probe t₀) : ℕ) : ℝ≥0∞) := by
              rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun g => ?_; simp only [P]; ring
          _ ≤ w k * f v' * ((if Sg t then δ else 0) *
              ∑' g : Option G, Pr{let z ← step t (vk k)}[z = (u, v', g)]) := by gcongr
          _ = (if Sg t then δ else 0) * ∑' g : Option G, wu u ((v', g), k) * f (vku ((v', g), k)) := by
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun g => ?_; simp only [wu, vku, P]; ring
      calc _ ≤ n * δ * ∑' p, wu u p * f (vku p) +
            (if Sg t then δ else 0) * ∑' p, wu u p * f (vku p) := add_le_add h1 h2
        _ = n' * δ * ∑' p, wu u p * f (vku p) := by
            simp only [hn']; split_ifs <;> push_cast <;> ring
    -- the induction hypothesis at each answer
    have hih : ∀ u, ∑' p, wu u p * ghostF step probe (k u) (vku p) (hku p) ≤
        (((n' + A') * q' : ℕ) : ℝ≥0∞) * δ * ∑' p, wu u p :=
      fun u => ih u (wu u) vku hku n' q' A' (hq.2 u) (hA.2 u) (hcu u)
    -- total mass of the continuation weights
    have hmass : ∑' u, ∑' p, wu u p = M := by
      simp only [wu, M, tsum_reindex]
      rw [tsum_comm]
      refine tsum_congr fun kk => ?_
      simp only [ENNReal.tsum_mul_left]
      conv_rhs => rw [← mul_one (w kk)]
      congr 1
      rw [← tsum_prEvent_eq_one (step t (vk kk)), tsum_prod']
      refine tsum_congr fun u => ?_
      rw [tsum_prod']
    -- the first term: probes of existing ghosts
    have hT1 : ∑' kk, w kk * ((hk kk).countP (probe t) : ℝ≥0∞) ≤
        ((if Sp t then n else 0 : ℕ) : ℝ≥0∞) * δ * M := by
      by_cases hS : Sp t
      · have := hc t (fun _ => 1)
        simp only [mul_one] at this
        rw [ite_eq_left_of_eq_true _ _ (eq_true hS)]
        exact this
      · have h0 : ∀ kk, (hk kk).countP (probe t) = 0 := fun kk =>
          List.countP_eq_zero.2 fun g _ => by simp [hnp t hS g]
        simp [h0]
    -- the second term, reorganized by answer
    have hT2 : ∑' kk, w kk * ∑' z, P kk z *
        ghostF step probe (k z.1) z.2.1 (z.2.2.toList ++ hk kk) =
        ∑' u, ∑' p, wu u p * ghostF step probe (k u) (vku p) (hku p) := by
      simp only [wu, vku, hku, tsum_reindex]
      rw [tsum_comm]
      refine tsum_congr fun kk => ?_
      rw [← ENNReal.tsum_mul_left, tsum_prod']
      refine tsum_congr fun u => ?_
      rw [tsum_prod']
      refine tsum_congr fun v' => tsum_congr fun g => ?_
      ring
    calc ∑' kk, w kk * ghostF step probe (liftM (spec.query t) >>= k) (vk kk) (hk kk)
        ≤ ∑' kk, (w kk * ((hk kk).countP (probe t) : ℝ≥0∞) + w kk * ∑' z, P kk z *
            ghostF step probe (k z.1) z.2.1 (z.2.2.toList ++ hk kk)) :=
          tsum_le_tsum fun kk => by
            rw [← mul_add]
            exact mul_le_mul' le_rfl (ghostF_query_bind_le step probe t k (vk kk) (hk kk))
      _ = ∑' kk, w kk * ((hk kk).countP (probe t) : ℝ≥0∞) + ∑' u, ∑' p, wu u p *
            ghostF step probe (k u) (vku p) (hku p) := by rw [tsum_add, hT2]
      _ ≤ ((if Sp t then n else 0 : ℕ) : ℝ≥0∞) * δ * M +
            ∑' u, (((n' + A') * q' : ℕ) : ℝ≥0∞) * δ * ∑' p, wu u p :=
          add_le_add hT1 (tsum_le_tsum hih)
      _ = (((if Sp t then n else 0) + (n' + A') * q' : ℕ) : ℝ≥0∞) * δ * M := by
          rw [ENNReal.tsum_mul_left, hmass]; push_cast; ring
      _ ≤ (((n + A) * q : ℕ) : ℝ≥0∞) * δ * M := by
          gcongr
          exact nat_budget (Sp t) (Sg t) n q A hq.1 hA.1

/-- **Ghost hits.** Starting with no ghost value and the flag down, a computation making at most
`q` probing queries (`Sp`) and at most `A` ghost-creating queries (`Sg`) raises the flag with
probability at most `A * q * δ`, provided that every new ghost value is probed by any fixed query
with probability at most `δ` times the probability of the step's visible outcome
(`hspread`), queries outside `Sp` probe nothing and queries outside `Sg` create no ghost value. -/
theorem prEvent_ghost_flag_le (Sp Sg : ι → Prop) [DecidablePred Sp] [DecidablePred Sg]
    {δ : ℝ≥0∞}
    (hnp : ∀ t, ¬ Sp t → ∀ g, probe t g = false)
    (hng : ∀ t, ¬ Sg t → ∀ v, ∀ z ∈ support (step t v), z.2.2 = none)
    (hspread : ∀ t v (u : spec.Range t) (v' : V) (t₀ : ι),
      Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v' ∧ ∃ g, z.2.2 = some g ∧ probe t₀ g = true] ≤
        δ * Pr{let z ← step t v}[z.1 = u ∧ z.2.1 = v'])
    (oa : OracleComp spec α) {q A : ℕ} (hq : oa.IsQueryBoundP Sp q)
    (hA : oa.IsQueryBoundP Sg A) (v₀ : V) :
    Pr{let z ← (simulateQ (ghostImpl step probe) oa).run (v₀, [], false)}[z.2.2.2 = true] ≤
      (A * q : ℝ≥0∞) * δ := by
  have h := ghost_weighted_le step probe Sp Sg hnp hng hspread oa (K := Unit) (fun _ => 1)
    (fun _ => v₀) (fun _ => []) 0 q A hq hA (fun t₀ f => by simp)
  simpa [ghostF] using h

end LeanGames
