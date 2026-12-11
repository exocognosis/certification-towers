import LeanGames.RejProj

/-!
# `thm:rej`: the hops `G₀ → G₁` and `G₁ → G₂`

* `tv_G0_G1_le`: attempts program a fresh `c̃` instead of reading `H(μ ‖ w)`; the worlds differ
  only when an attempt's point is already defined, at most `A (q + A) ε`.
* `tv_G2_G1_le_flag` and `prEvent_G2_flag_le`: rejected attempts stop programming; the worlds
  differ only when a hash query hits a rejected attempt's point, which the ghost lemma bounds by
  `A q δ` with `δ` the conditional point probability given rejection.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Rej

variable {M W C Z : Type} [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

/-- Size of the defined part of the oracle in the hybrids. -/
def usize (s : VS M W C Z × List ((M × W) × C) × Bool) : ℕ := s.1.vis.length + s.2.1.length

lemma uImpl_size_le (readHid prog : Bool) (t : Idx M W) (s : VS M W C Z × List ((M × W) × C) × Bool)
    (z) (hz : z ∈ support ((uImpl κ commit wOf respond readHid prog t).run s)) :
    usize s ≤ usize z.2 ∧
      usize z.2 ≤ usize s + (if t.isHash then 1 else 0) + (if t.isLaunch then 1 else 0) := by
  obtain ⟨v, h, f⟩ := s
  cases t with
  | coin n =>
    simp only [uImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp [Idx.isHash, Idx.isLaunch]
  | hash μ w =>
    simp only [uImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [usize, Idx.isHash, Idx.isLaunch]
    · simp only [visHash] at hz
      split at hz
      · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp [usize, Idx.isHash, Idx.isLaunch]
      · simp only [map_bind, map_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨c, _, rfl⟩ := hz
        simp [usize, Idx.isHash, Idx.isLaunch]; omega
  | launch μ =>
    simp only [uImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, _, c, _, rfl⟩ := hz
      simp only [usize, recState, recGhost, Idx.isHash, Idx.isLaunch]
      cases (respond y c).1 <;> simp <;> omega
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [Idx.isHash, Idx.isLaunch]
  | reveal =>
    simp only [uImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [usize, Idx.isHash, Idx.isLaunch]

/-- **Hop `G₀ → G₁`.** With `Pr[wOf y = w] ≤ ε` for every `w`, at most `q` hash queries and at
most `A` launches, `G₀` and `G₁` are within `A (q + A) ε` in total variation. -/
theorem tv_G0_G1_le {α : Type} [MeasurableSpace α] {ε : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (oa : OracleComp (spec M W C Z) α) {q A : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch A)
    (u₀ : VS M W C Z × List ((M × W) × C) × Bool) (hu₀ : usize u₀ = 0) :
    measureETVDist ((simulateQ (uImpl κ commit wOf respond true false) oa).run' u₀)
      ((simulateQ (uImpl κ commit wOf respond true true) oa).run' u₀) ≤ A * ((q + A) * ε) := by
  have h := measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad
    (uImpl κ commit wOf respond true false) (uImpl κ commit wOf respond true true)
    (fun s => q + A < usize s) Idx.isLaunch (ε := (q + A) * ε) ?_ ?_ ?_ oa hA u₀
  · have h0 : Pr{let z ← ((simulateQ (uImpl κ commit wOf respond true false) oa).run u₀)}[
        q + A < usize z.2] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
        have := size_le_of_queryBound (uImpl κ commit wOf respond true false) usize Idx.isHash
          Idx.isLaunch (fun t s z hz => (uImpl_size_le κ commit wOf respond true false t s z hz).2)
          oa hq hA u₀ z hz
        omega
    rwa [h0, add_zero] at h
  · intro t ht s hs
    cases t with
    | coin n => exact absurd ht (by simp [Idx.isLaunch])
    | hash μ w => exact absurd ht (by simp [Idx.isLaunch])
    | reveal => exact absurd ht (by simp [Idx.isLaunch])
    | launch μ =>
      let : MeasurableSpace ((spec M W C Z).Range (Idx.launch μ) ×
        (VS M W C Z × List ((M × W) × C) × Bool)) := ⊤
      obtain ⟨v, h, f⟩ := s
      simp only [uImpl, StateT.run_mk]
      split_ifs with hc
      · refine (measureETVDist_bind_le_prEvent commit _ _
          (fun y => view h v.vis (μ, wOf y) ≠ none) ?_).trans ?_
        · intro y hy
          simp only [ne_eq, not_not] at hy
          simp [chalU, hy]
        · have hor : Pr{let y ← commit}[view h v.vis (μ, wOf y) ≠ none] ≤
              Pr{let y ← commit}[lk h (μ, wOf y) ≠ none ∨ lk v.vis (μ, wOf y) ≠ none] :=
            prEvent_mono _ _ _ fun y hy => by
              by_cases hh : lk h (μ, wOf y) = none
              · right; simpa [view, hh] using hy
              · left; exact hh
          have hpt : ∀ x : M × W, Pr{let y ← commit}[(μ, wOf y) = x] ≤ ε := fun x =>
            (prEvent_mono _ _ _ fun y hy => by rw [← hy]).trans (hent x.2)
          refine hor.trans ((prEvent_or_le _ _ _).trans ?_)
          refine (add_le_add (prEvent_lk_ne_none_le commit (fun y => (μ, wOf y)) hpt h)
            (prEvent_lk_ne_none_le commit (fun y => (μ, wOf y)) hpt v.vis)).trans ?_
          rw [← add_mul]
          refine mul_le_mul' ?_ le_rfl
          simp only [usize, not_lt] at hs
          have : (h.length : ℝ≥0∞) + v.vis.length = ((v.vis.length + h.length : ℕ) : ℝ≥0∞) := by
            push_cast; ring
          rw [this]
          exact_mod_cast hs
      · simp
  · intro t ht s _
    cases t with
    | coin n => rfl
    | hash μ w => rfl
    | reveal => rfl
    | launch μ => exact absurd trivial ht
  · intro t s hs z hz
    exact lt_of_lt_of_le hs (uImpl_size_le κ commit wOf respond true false t s z hz).1

lemma any_probe_of_lk (h : List ((M × W) × C)) (x : M × W) (hx : lk h x ≠ none) :
    h.any (probe (.hash x.1 x.2)) = true := by
  obtain ⟨e, he, hex⟩ := exists_of_lk_ne_none hx
  simp only [List.any_eq_true, probe, decide_eq_true_eq]
  exact ⟨e, he, by simpa using hex⟩

lemma uImpl_flag_mono (readHid prog : Bool) (t : Idx M W)
    (s : VS M W C Z × List ((M × W) × C) × Bool) (hs : s.2.2 = true)
    (z) (hz : z ∈ support ((uImpl κ commit wOf respond readHid prog t).run s)) : z.2.2.2 = true := by
  obtain ⟨v, h, f⟩ := s
  simp only at hs
  subst hs
  cases t with
  | coin n =>
    simp only [uImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  | hash μ w =>
    simp only [uImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      simp
  | launch μ =>
    simp only [uImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, _, c, _, rfl⟩ := hz; rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
  | reveal =>
    simp only [uImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

/-- **Hop `G₁ → G₂`, identical until bad.** `G₂` and `G₁` agree until a hash query hits a hidden
(rejected) entry. -/
theorem tv_G2_G1_le_flag {α : Type} [MeasurableSpace α] (oa : OracleComp (spec M W C Z) α)
    (u₀ : VS M W C Z × List ((M × W) × C) × Bool) :
    measureETVDist ((simulateQ (uImpl κ commit wOf respond false true) oa).run' u₀)
      ((simulateQ (uImpl κ commit wOf respond true true) oa).run' u₀) ≤
      Pr{let z ← (simulateQ (uImpl κ commit wOf respond false true) oa).run u₀}[z.2.2.2 = true] := by
  refine measureETVDist_simulateQ_run'_le_prEvent_bad _ _ (fun s => s.2.2 = true) ?_
    (fun t s hs z hz => uImpl_flag_mono κ commit wOf respond false true t s hs z hz)
    (fun t s hs z hz => uImpl_flag_mono κ commit wOf respond true true t s hs z hz) oa u₀
  intro t s hs Q
  obtain ⟨v, h, f⟩ := s
  cases t with
  | coin n => rfl
  | launch μ => rfl
  | reveal => rfl
  | hash μ w =>
    by_cases hh : lk h (μ, w) = none
    · congr 1
      simp [uImpl, hh]
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hh
      have hany := any_probe_of_lk h (μ, w) hh
      rw [prEvent_eq_zero_of_forall_mem_support, prEvent_eq_zero_of_forall_mem_support]
      · intro z hz
        simp only [uImpl, StateT.run_mk, ite_true, hc, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
      · intro z hz
        simp only [uImpl, StateT.run_mk, Bool.false_eq_true, ite_false, support_map,
          Set.mem_image] at hz
        obtain ⟨y, _, rfl⟩ := hz
        simp [hany]

end LeanGames.Rej
