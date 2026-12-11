import LeanGames.BatchProj

/-!
# `cor:batch`: the hop `G₀ → G₁` (per-batch collision bound)

`tv_ubatch_le`: within a batch, programming fresh values instead of reading the oracle changes
the batch's output by at most `k (L + k) ε` in total variation, `L` being the number of entries
defined before the batch (induction over the `k` draws). `tv_bG0_bG1_le` sums it over launches:
`A (q + A + S) ε` with `A = S · A_b` attempts.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Batch

open LeanGames.Rej

variable {M W C Z : Type} [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (S κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

/-- A size growing by at most `1` on `S₁` queries and at most `c₂` on `S₂` queries. -/
theorem size_le_of_queryBound_w {ι : Type} {spec : OracleSpec.{0, 0} ι} {α σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (sz : σ → ℕ)
    (S₁ S₂ : ι → Prop) [DecidablePred S₁] [DecidablePred S₂] (c₂ : ℕ)
    (hstep : ∀ t s, ∀ z ∈ support ((impl t).run s),
      sz z.2 ≤ sz s + (if S₁ t then 1 else 0) + (if S₂ t then c₂ else 0))
    (oa : OracleComp spec α) {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP S₁ n₁) (h₂ : oa.IsQueryBoundP S₂ n₂) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s₀), sz z.2 ≤ sz s₀ + n₁ + c₂ * n₂ := by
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
      have : c₂ * (n₂ - 1) + c₂ = c₂ * n₂ := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    · have := h₁.1.resolve_left (not_not.2 ha)
      omega
    · have := h₂.1.resolve_left (not_not.2 hb)
      have : c₂ * (n₂ - 1) + c₂ = c₂ * n₂ := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    · omega

/-- The entries written by a batch: exactly one per attempt. -/
lemma ubatch_length (prog : Bool) (μ : M) (k : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z)) (vis hidB hidOld)
    (r) (hr : r ∈ support (ubatch commit wOf respond prog μ k i acc vis hidB hidOld)),
    r.2.2.1.length + r.2.2.2.length = vis.length + hidB.length + k := by
  induction k with
  | zero =>
    intro i acc vis hidB hidOld r hr
    simp only [ubatch, support_pure, Set.mem_singleton_iff] at hr
    subst hr; simp
  | succ k ih =>
    intro i acc vis hidB hidOld r hr
    simp only [ubatch, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨y, _, c, _, rest, hrest, rfl⟩ := hr
    have := ih _ _ _ _ _ rest hrest
    simp only at this ⊢
    rw [this]
    cases acc with
    | some a => simp [bnext]; omega
    | none =>
      simp only [bnext]
      split_ifs <;> simp <;> omega

/-- **Per-batch collision bound.** Programming fresh values (`prog = true`) instead of reading the
oracle changes a batch of `k` attempts by at most `k (L + k) ε`, where `L` counts the entries
defined before it. -/
theorem tv_ubatch_le {ε : ℝ≥0∞} (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε) (μ : M)
    [MeasurableSpace (List C × Option (ℕ × Z) × List ((M × W) × C) × List ((M × W) × C))]
    [DiscreteMeasurableSpace (List C × Option (ℕ × Z) × List ((M × W) × C) × List ((M × W) × C))]
    (k : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z)) (vis hidB hidOld : List ((M × W) × C)),
    measureETVDist (ubatch commit wOf respond false μ k i acc vis hidB hidOld)
      (ubatch commit wOf respond true μ k i acc vis hidB hidOld) ≤
      k * ((vis.length + hidB.length + hidOld.length + k : ℕ) * ε) := by
  induction k with
  | zero => intro i acc vis hidB hidOld; simp [ubatch]
  | succ k ih =>
    intro i acc vis hidB hidOld
    set L := vis.length + hidB.length + hidOld.length with hL
    let V : VS M W C (ℕ × Z) := ⟨vis, fun _ => 0, none⟩
    let R : Bool → St → C → ProbComp (List C × Option (ℕ × Z) × List ((M × W) × C) ×
        List ((M × W) × C)) := fun prog y c =>
      ubatch commit wOf respond prog μ k (i + 1)
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).1
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.1
        (bnext acc i (respond y c) (μ, wOf y) c vis hidB).2.2 hidOld >>= fun rest =>
          pure (c :: rest.1, rest.2)
    have hX : ∀ prog, ubatch commit wOf respond prog μ (k + 1) i acc vis hidB hidOld =
        commit >>= fun y => chalU prog V (hidB ++ hidOld) (μ, wOf y) >>= fun c => R prog y c :=
      fun prog => rfl
    rw [hX, hX]
    -- first part: reading versus programming at the first draw
    have h1 : measureETVDist
        (commit >>= fun y => chalU false V (hidB ++ hidOld) (μ, wOf y) >>= fun c => R false y c)
        (commit >>= fun y => chalU true V (hidB ++ hidOld) (μ, wOf y) >>= fun c => R false y c) ≤
        L * ε := by
      refine (measureETVDist_bind_le_prEvent commit _ _
        (fun y => view (hidB ++ hidOld) vis (μ, wOf y) ≠ none) ?_).trans ?_
      · intro y hy
        simp only [ne_eq, not_not] at hy
        simp [chalU, V, hy]
      · have hor : Pr{let y ← commit}[view (hidB ++ hidOld) vis (μ, wOf y) ≠ none] ≤
            Pr{let y ← commit}[lk (hidB ++ hidOld) (μ, wOf y) ≠ none ∨ lk vis (μ, wOf y) ≠ none] :=
          prEvent_mono _ _ _ fun y hy => by
            by_cases hh : lk (hidB ++ hidOld) (μ, wOf y) = none
            · right; simpa [view, hh] using hy
            · left; exact hh
        have hpt : ∀ x : M × W, Pr{let y ← commit}[(μ, wOf y) = x] ≤ ε := fun x =>
          (prEvent_mono _ _ _ fun y hy => by rw [← hy]).trans (hent x.2)
        refine hor.trans ((prEvent_or_le _ _ _).trans ?_)
        refine (add_le_add (prEvent_lk_ne_none_le commit (fun y => (μ, wOf y)) hpt _)
          (prEvent_lk_ne_none_le commit (fun y => (μ, wOf y)) hpt vis)).trans_eq ?_
        rw [← add_mul, hL]
        push_cast
        simp only [List.length_append]
        push_cast
        ring
    -- second part: the rest of the batch, by induction
    have h2 : measureETVDist
        (commit >>= fun y => chalU true V (hidB ++ hidOld) (μ, wOf y) >>= fun c => R false y c)
        (commit >>= fun y => chalU true V (hidB ++ hidOld) (μ, wOf y) >>= fun c => R true y c) ≤
        k * ((L + 1 + k : ℕ) * ε) := by
      refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun y => ?_
      refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun c => ?_
      refine (measureETVDist_bind_right_le _ _ _).trans ?_
      refine (ih _ _ _ _ _).trans_eq ?_
      congr 3
      cases acc with
      | some a => simp [bnext, hL]; omega
      | none =>
        simp only [bnext]
        split_ifs <;> simp [hL] <;> omega
    refine (measureETVDist_triangle _ _ _).trans ((add_le_add h1 h2).trans ?_)
    have hc : (L : ℝ≥0∞) ≤ ((L + (k + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_add_right _ _
    have he : L + 1 + k = L + (k + 1) := by omega
    rw [he]
    calc (L : ℝ≥0∞) * ε + k * ((L + (k + 1) : ℕ) * ε)
        ≤ ((L + (k + 1) : ℕ) : ℝ≥0∞) * ε + k * ((L + (k + 1) : ℕ) * ε) :=
          add_le_add (mul_le_mul' hc le_rfl) le_rfl
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((L + (k + 1) : ℕ) * ε) := by push_cast; ring

/-- Size of the defined part of the oracle in the batch hybrids. -/
def bsize (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) : ℕ :=
  s.1.vis.length + s.2.1.flatten.length

lemma buImpl_size_le (readHid prog : Bool) (t : Idx M W)
    (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool)
    (z) (hz : z ∈ support ((buImpl S κ commit wOf respond readHid prog t).run s)) :
    bsize s ≤ bsize z.2 ∧
      bsize z.2 ≤ bsize s + (if t.isHash then 1 else 0) + (if t.isLaunch then S else 0) := by
  obtain ⟨v, h, f⟩ := s
  cases t with
  | coin n =>
    simp only [buImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp [Idx.isHash, Idx.isLaunch]
  | hash μ w =>
    simp only [buImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [bsize, Idx.isHash, Idx.isLaunch]
    · simp only [visHash] at hz
      split at hz
      · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp [bsize, Idx.isHash, Idx.isLaunch]
      · simp only [map_bind, map_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨c, _, rfl⟩ := hz
        simp [bsize, Idx.isHash, Idx.isLaunch]; omega
  | launch μ =>
    simp only [buImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      have := ubatch_length commit wOf respond _ μ S 0 none v.vis [] h.flatten r hr
      simp only [List.length_nil, add_zero] at this
      simp only [bsize, List.flatten_cons, List.length_append, Idx.isHash, Idx.isLaunch]
      simp; omega
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [Idx.isHash, Idx.isLaunch]
  | reveal =>
    simp only [buImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [bsize, Idx.isHash, Idx.isLaunch]

/-- **Hop `G₀ → G₁` for batches.** With at most `q` hash queries and at most `Ab` launches of
`S` attempts each (`A = S · Ab`), `G₀` and `G₁` are within `Ab · S (q + A + S) ε`. -/
theorem tv_bG0_bG1_le {α : Type} [MeasurableSpace α] {ε : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (oa : OracleComp (bspec M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch Ab)
    (u₀ : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) (hu₀ : bsize u₀ = 0) :
    measureETVDist ((simulateQ (buImpl S κ commit wOf respond true false) oa).run' u₀)
      ((simulateQ (buImpl S κ commit wOf respond true true) oa).run' u₀) ≤
      Ab * (S * ((q + S * Ab + S : ℕ) * ε)) := by
  have h := measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad
    (buImpl S κ commit wOf respond true false) (buImpl S κ commit wOf respond true true)
    (fun s => q + S * Ab < bsize s) Idx.isLaunch (ε := S * ((q + S * Ab + S : ℕ) * ε))
    ?_ ?_ ?_ oa hA u₀
  · have h0 : Pr{let z ← ((simulateQ (buImpl S κ commit wOf respond true false) oa).run u₀)}[
        q + S * Ab < bsize z.2] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
        have := size_le_of_queryBound_w (buImpl S κ commit wOf respond true false) bsize
          Idx.isHash Idx.isLaunch S
          (fun t s z hz => (buImpl_size_le S κ commit wOf respond true false t s z hz).2)
          oa hq hA u₀ z hz
        omega
    rwa [h0, add_zero] at h
  · intro t ht s hs
    cases t with
    | coin n => exact absurd ht (by simp [Idx.isLaunch])
    | hash μ w => exact absurd ht (by simp [Idx.isLaunch])
    | reveal => exact absurd ht (by simp [Idx.isLaunch])
    | launch μ =>
      let : MeasurableSpace ((bspec M W C Z).Range (Idx.launch μ) ×
        (VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool)) := ⊤
      let : MeasurableSpace (List C × Option (ℕ × Z) × List ((M × W) × C) ×
        List ((M × W) × C)) := ⊤
      obtain ⟨v, h, f⟩ := s
      simp only [buImpl, StateT.run_mk]
      split_ifs with hc
      · simp only [map_eq_bind_pure_comp]
        refine (measureETVDist_bind_right_le _ _ _).trans ?_
        refine (tv_ubatch_le commit wOf respond hent μ S 0 none v.vis [] h.flatten).trans ?_
        simp only [bsize, not_lt] at hs
        simp only [List.length_nil, add_zero]
        exact mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.2 (by omega)) le_rfl)
      · simp
  · intro t ht s _
    cases t with
    | coin n => rfl
    | hash μ w => rfl
    | reveal => rfl
    | launch μ => exact absurd trivial ht
  · intro t s hs z hz
    exact lt_of_lt_of_le hs (buImpl_size_le S κ commit wOf respond true false t s z hz).1

end LeanGames.Batch
