import LeanGames.HChainA1

/-!
# `thm:hidden(b)`, hop `G₁ → G₂`: the adversary after the certificate

`realF` reads the whole table, `idealF` the table without the ghost entries; both raise the flag
on a query at a ghost preimage. `tv_A2_le`: they are identical until the flag. `realF` is `G₁`'s
oracle and `idealF` is `G₂`'s once the ghost entries are dropped (`realF_proj`, `idealF_proj`).
`idealF_flag`: the flag means a logged query is a ghost preimage.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

/-- A query at a ghost (hidden-node) preimage. -/
def flHid (s : St U S C) (x : TP U S C) : Bool := (lk s.hid x).isSome

variable (sg : U → M → ProbComp S) (mstar : M)

/-- After the certificate, `G₁`'s oracle with the guess flag. -/
abbrev realF := aImpl (C := C) sg mstar vAll flHid

/-- After the certificate, `G₂`'s oracle (ghost entries not read) with the guess flag. -/
abbrev idealF := aImpl (C := C) sg mstar vNoHid flHid

lemma lk_append {P C : Type} [DecidableEq P] (a b : List (P × C)) (x : P) :
    lk (a ++ b) x = (lk a x).or (lk b x) := by
  simp only [lk, List.find?_append, Option.map_or]

lemma lk_skip {P C : Type} [DecidableEq P] (a b c : List (P × C)) (x : P) (h : lk b x = none) :
    lk (a ++ b ++ c) x = lk (a ++ c) x := by
  simp only [lk_append, h, Option.or_none]

omit [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M] [SampleableType C] in
lemma vAll_flag (s : St U S C) (b : Bool) : vAll { s with flag := b } = vAll s := rfl

/-- `realF` is `G₁`'s oracle once the flag is dropped. -/
lemma realF_proj (t : AIdx U S C M) (s : St U S C) :
    Prod.map id (fun s : St U S C => { s with flag := false }) <$> ((realF sg mstar) t).run s =
      ((cImpl sg mstar) t).run { s with flag := false } := by
  cases t with
  | coin n => simp [aImpl, Prod.map]; rfl
  | hash x =>
    simp only [aImpl, StateT.run_mk, vAll_flag]
    cases lk (vAll s) x <;> simp [Prod.map] <;> rfl
  | sign v m => simp only [aImpl, StateT.run_mk]; split <;> simp [Prod.map] <;> rfl

/-- `idealF` is `G₂`'s oracle once the ghost entries and the flag are dropped. -/
lemma idealF_proj (t : AIdx U S C M) (s : St U S C) :
    Prod.map id (fun s : St U S C => { s with hid := [], flag := false }) <$>
        ((idealF sg mstar) t).run s =
      ((cImpl sg mstar) t).run { s with hid := [], flag := false } := by
  cases t with
  | coin n => simp [aImpl, Prod.map]; rfl
  | hash x =>
    have : vAll ({ s with hid := [], flag := false } : St U S C) = vNoHid s := by
      simp [vAll, vNoHid]
    simp only [aImpl, StateT.run_mk, this]
    cases lk (vNoHid s) x <;> simp [Prod.map] <;> rfl
  | sign v m => simp only [aImpl, StateT.run_mk]; split <;> simp [Prod.map] <;> rfl

lemma aImpl_hash_flag (vw : St U S C → List (TP U S C × C)) (fl : St U S C → TP U S C → Bool)
    (x : TP U S C) (s : St U S C) (h : (s.flag || fl s x) = true) :
    ∀ z ∈ support (((aImpl sg mstar vw fl) (.hash x)).run s), z.2.flag = true := by
  intro z hz
  simp only [aImpl, StateT.run_mk] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact h

/-- **The adversary after the certificate: identical until a guess.** -/
lemma tv_A2_le {α : Type} (oa : OracleComp (aspec U S C M) α) (s : St U S C) :
    let : MeasurableSpace α := ⊤
    measureETVDist ((simulateQ (realF sg mstar) oa).run' s)
        ((simulateQ (idealF sg mstar) oa).run' s) ≤
      Pr{let r ← (simulateQ (idealF sg mstar) oa).run s}[r.2.flag = true] := by
  intro
  rw [measureETVDist_comm]
  refine measureETVDist_simulateQ_run'_le_prEvent_bad (idealF sg mstar) (realF sg mstar) (fun s => s.flag = true)
    (fun t s hs q => ?_) (fun t s hs z hz => ?_) (fun t s hs z hz => ?_) oa s
  · cases t with
    | coin n => rfl
    | sign v m => rfl
    | hash x =>
      by_cases hx : flHid s x = true
      · have hb : (s.flag || flHid s x) = true := by simp [hx]
        rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
            h.2 (aImpl_hash_flag sg mstar _ _ x s hb z hz),
          prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
            h.2 (aImpl_hash_flag sg mstar _ _ x s hb z hz)]
      · have hn : lk s.hid x = none := by simpa [flHid] using hx
        have : lk (vNoHid s) x = lk (vAll s) x := (lk_skip _ _ _ x hn).symm
        simp only [aImpl, StateT.run_mk, this]
  all_goals
    cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact hs
    | sign v m =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hs
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; exact hs
    | hash x =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [hs]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [hs]

/-- **A guess is a logged query at a ghost preimage.** Along `idealF`, `hid` is fixed, and the flag
is raised only if it was up or some logged query is a ghost preimage. -/
lemma idealF_flag {α : Type} (oa : OracleComp (aspec U S C M) α) (s : St U S C) :
    ∀ r ∈ support ((simulateQ (idealF sg mstar) oa).run s),
      r.2.flag = true → s.flag = true ∨ ∃ x ∈ r.2.log, lk s.hid x ≠ none := by
  have key := forall_mem_support_simulateQ_run_of_bad (idealF sg mstar)
    (fun r : St U S C => r.hid = s.hid ∧
      (r.flag = true → s.flag = true ∨ ∃ x ∈ r.log, lk s.hid x ≠ none))
    (fun t r hr z hz => ?_) oa ⟨rfl, Or.inl⟩
  · exact fun r hr => (key r hr).2
  · obtain ⟨hh, hf⟩ := hr
    cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact ⟨hh, hf⟩
    | sign v m =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨hh, hf⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; exact ⟨hh, hf⟩
    | hash x =>
      have step : ∀ (z' : St U S C), z'.hid = r.hid → z'.log = x :: r.log →
          z'.flag = (r.flag || flHid r x) →
          z'.hid = s.hid ∧ (z'.flag = true → s.flag = true ∨ ∃ y ∈ z'.log, lk s.hid y ≠ none) := by
        intro z' e₁ e₂ e₃
        refine ⟨e₁.trans hh, fun h => ?_⟩
        rw [e₃, Bool.or_eq_true] at h
        rcases h with h | h
        · rcases hf h with h | ⟨y, hy, hy'⟩
          · exact Or.inl h
          · exact Or.inr ⟨y, by rw [e₂]; exact List.mem_cons_of_mem _ hy, hy'⟩
        · refine Or.inr ⟨x, by rw [e₂]; exact List.mem_cons_self, ?_⟩
          rw [← hh]; simpa [flHid, Option.isSome_iff_ne_none] using h
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
        exact step _ rfl rfl rfl
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz
        exact step _ rfl rfl rfl

/-- The log grows by one per hash query. -/
lemma log_length_le {α : Type} (vw : St U S C → List (TP U S C × C))
    (fl : St U S C → TP U S C → Bool) (oa : OracleComp (aspec U S C M) α) {q : ℕ}
    (hq : oa.IsQueryBoundP AIdx.isHash q) (s : St U S C) :
    ∀ r ∈ support ((simulateQ (aImpl sg mstar vw fl) oa).run s),
      r.2.log.length ≤ s.log.length + q := by
  intro r hr
  have := size_le_of_queryBound (aImpl sg mstar vw fl) (fun s => s.log.length) AIdx.isHash
    (fun _ => False) (fun t s z hz => ?_) oa hq (LeanGames.Hidden.queryBoundP_false oa) s r hr
  · simpa using this
  · cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; simp
    | sign v m =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp
    | hash x =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [AIdx.isHash]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [AIdx.isHash]

/-- The real oracles never touch `lv`, `hid` or the flag. -/
lemma cImpl_fixed {α : Type} (oa : OracleComp (aspec U S C M) α) (s : St U S C) :
    ∀ r ∈ support ((simulateQ (cImpl sg mstar) oa).run s),
      r.2.lv = s.lv ∧ r.2.hid = s.hid ∧ r.2.flag = s.flag := by
  have key := forall_mem_support_simulateQ_run_of_bad (cImpl sg mstar)
    (fun r : St U S C => r.lv = s.lv ∧ r.hid = s.hid ∧ r.flag = s.flag)
    (fun t r hr z hz => ?_) oa ⟨rfl, rfl, rfl⟩
  · exact key
  · obtain ⟨h₁, h₂, h₃⟩ := hr
    cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact ⟨h₁, h₂, h₃⟩
    | sign v m =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨h₁, h₂, h₃⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; exact ⟨h₁, h₂, h₃⟩
    | hash x =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [h₁, h₂, h₃]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [h₁, h₂, h₃]

end LeanGames.HChain
