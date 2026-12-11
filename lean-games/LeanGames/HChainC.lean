import LeanGames.HChainC1

/-!
# `thm:hidden(b)`, hop `G₀ → G₁`: identical until `bad`

`G₀'` = (`A₁`; certification with signed votes, fresh vote-leaf digests kept in `lv`; `A₂` on the
table without `lv`). `G₀` and `G₀'` are identical until `bad` (a logged query containing a valid
vote on `(h, B)` by a validator of `Q₀ ∪ Q₁`), and `G₀'` without `lv` is `G₁`.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

variable (sg : U → M → ProbComp S) (mstar : M) (QQ : Finset U) (ok : U → S → Bool)

/-! ### The public phase adds no `bad` point -/

omit [DecidableEq M] in
lemma hEval_nobad (x : TP U S C) (hx : badPt QQ ok x = false) (s : St U S C) :
    ∀ z ∈ support (hEval x s), ∀ e ∈ z.2.main, e ∈ s.main ∨ badPt QQ ok e.1 = false := by
  intro z hz e he
  simp only [hEval] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl he
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact Or.inr hx
    · exact Or.inl he

omit [DecidableEq M] in
lemma pubDig_nobad : ∀ (k i : ℕ) (s : St U S C), ∀ z ∈ support (pubDig k i s),
    ∀ e ∈ z.2.main, e ∈ s.main ∨ badPt QQ ok e.1 = false := by
  intro k
  induction k with
  | zero => intro i s z hz; exact hEval_nobad QQ ok _ (by simp [badPt]) s z hz
  | succ k ih =>
    intro i s z hz e he
    simp only [pubDig, mem_support_bind_iff] at hz
    obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
    rcases hEval_nobad QQ ok _ (by simp [badPt]) _ z hz e he with he | he
    · rcases ih _ _ z₂ hz₂ e he with he | he
      · exact ih _ _ z₁ hz₁ e he
      · exact Or.inr he
    · exact Or.inr he

omit [DecidableEq M] in
lemma pubPhase_nobad (l : ℕ → Option U) : ∀ (k i : ℕ) (s : St U S C),
    ∀ z ∈ support (pubPhase l k i s), ∀ e ∈ z.2.main, e ∈ s.main ∨ badPt QQ ok e.1 = false := by
  intro k
  induction k with
  | zero =>
    intro i s z hz e he
    simp only [pubPhase] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl he
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨z₁, hz₁, rfl⟩ := hz
      exact pubDig_nobad QQ ok 0 i s z₁ hz₁ e he
  | succ k ih =>
    intro i s z hz e he
    simp only [pubPhase] at hz
    split at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
      rcases ih _ _ z₂ hz₂ e he with he | he
      · exact ih _ _ z₁ hz₁ e he
      · exact Or.inr he
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨z₁, hz₁, rfl⟩ := hz
      exact pubDig_nobad QQ ok (k + 1) i s z₁ hz₁ e he

/-! ### Certification -/

variable [Inhabited C] (k₀ : ℕ) (certX : C → ProbComp X) (l : ℕ → Option U)

/-- **`G₀`'s and `G₀'`'s certifications agree** from a state with no `bad` point in the table. -/
lemma certify_real_ghost (hl : ∀ i v, l i = some v → v ∈ QQ)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sg v mstar), ok v σ = true) (s : St U S C)
    (hlv : s.lv = []) (hhid : s.hid = []) (hm : ∀ e ∈ s.main, badPt QQ ok e.1 = false) :
    certify l k₀ (realLeaf sg mstar) realNode certX s =ᵈ
      certify l k₀ (ghostLeaf sg mstar) realNode certX s := by
  simp only [certify]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  obtain ⟨ez, _⟩ := pubPhase_state l k₀ 0 s z hz
  have inv : InvC QQ ok k₀ 0 z.2 := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
    · rcases pubPhase_nobad QQ ok l k₀ 0 s z hz e he with he | he
      · exact hm e he
      · exact he
    · rw [ez, hhid] at he; simp at he
    · rw [ez, hlv] at he; simp at he
  exact EvalDistEq.bind (hidP_real_ghost sg mstar QQ ok l _ hl hcorr k₀ 0 z.2 inv).1
    fun _ => EvalDistEq.rfl

omit [DecidableEq M] [Inhabited C] in
/-- `G₀'`'s vote-leaf entries are valid votes, and the hidden phase leaves the log alone. -/
lemma hidP_ghost_lv (hl : ∀ i v, l i = some v → v ∈ QQ)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sg v mstar), ok v σ = true) (pt : ℕ → ℕ → C) :
    ∀ (k i : ℕ) (s : St U S C), ∀ z ∈ support (hidP l pt (ghostLeaf sg mstar) realNode k i s),
      z.2.log = s.log ∧ ∀ e ∈ z.2.lv, e ∈ s.lv ∨ badPt QQ ok e.1 = true := by
  intro k
  induction k with
  | zero =>
    intro i s z hz
    simp only [hidP] at hz
    split at hz
    · rename_i v hv
      simp only [ghostLeaf, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨σ, hσ, d, _, rfl⟩ := hz
      refine ⟨rfl, fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inr (by simp [badPt, hl i v hv, hcorr v (hl i v hv) σ hσ])
      · exact Or.inl he
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun e he => Or.inl he⟩
  | succ k ih =>
    intro i s z hz
    simp only [hidP] at hz
    split at hz
    · simp only [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
      obtain ⟨g₁, l₁⟩ := ih _ _ z₁ hz₁
      obtain ⟨g₂, l₂⟩ := ih _ _ z₂ hz₂
      have hn : z.2 = { z₂.2 with hid := z.2.hid } := by
        simp only [realNode] at hz
        split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, _, rfl⟩ := hz; rfl
      refine ⟨by rw [hn]; simp [g₂, g₁], fun e he => ?_⟩
      rw [hn] at he
      rcases l₂ e he with he | he
      · exact l₁ e he
      · exact Or.inr he
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun e he => Or.inl he⟩

omit [DecidableEq M] in
lemma certify_ghost_post (hl : ∀ i v, l i = some v → v ∈ QQ)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sg v mstar), ok v σ = true) (s : St U S C)
    (hlv : s.lv = []) :
    ∀ w ∈ support (certify l k₀ (ghostLeaf sg mstar) realNode certX s),
      w.2.log = s.log ∧ ∀ e ∈ w.2.lv, badPt QQ ok e.1 = true := by
  intro w hw
  simp only [certify, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨z, hz, w', hw', x, _, rfl⟩ := hw
  obtain ⟨ez, _⟩ := pubPhase_state l k₀ 0 s z hz
  obtain ⟨g, lv⟩ := hidP_ghost_lv sg mstar QQ ok l hl hcorr _ k₀ 0 z.2 w' hw'
  refine ⟨by simp only; rw [g, ez], fun e he => ?_⟩
  rcases lv e he with he | he
  · rw [ez, hlv] at he; simp at he
  · exact he

/-! ### The adversary after the certificate -/

/-- `G₀'`'s oracle after the certificate: the table without the vote-leaf entries. -/
abbrev idealC := aImpl (C := C) sg mstar vNoLv (fun _ _ => false)

/-- The `bad` event, with the bookkeeping that every vote-leaf entry holds a valid vote. -/
def badC (s : St U S C) : Prop :=
  (∃ x ∈ s.log, badPt QQ ok x = true) ∨ ∃ e ∈ s.lv, badPt QQ ok e.1 = false

lemma aImpl_post (vw : St U S C → List (TP U S C × C)) (fl : St U S C → TP U S C → Bool)
    (t : AIdx U S C M) (s : St U S C) :
    ∀ z ∈ support (((aImpl sg mstar vw fl) t).run s),
      z.2.lv = s.lv ∧ (∀ x ∈ s.log, x ∈ z.2.log) ∧
        (∀ x, t = .hash x → x ∈ z.2.log) := by
  intro z hz
  cases t with
  | coin n =>
    simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, fun x hx => hx, fun x h => by cases h⟩
  | sign v m =>
    simp only [aImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun x hx => hx, fun x h => by cases h⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨rfl, fun x hx => hx, fun x h => by cases h⟩
  | hash y =>
    simp only [aImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, fun x hx => List.mem_cons_of_mem _ hx, fun x h => by cases h; simp⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨rfl, fun x hx => List.mem_cons_of_mem _ hx, fun x h => by cases h; simp⟩

lemma badC_mono (vw : St U S C → List (TP U S C × C)) (fl : St U S C → TP U S C → Bool)
    (t : AIdx U S C M) (s : St U S C) (hs : badC QQ ok s) :
    ∀ z ∈ support (((aImpl sg mstar vw fl) t).run s), badC QQ ok z.2 := by
  intro z hz
  obtain ⟨hlv, hlog, _⟩ := aImpl_post sg mstar vw fl t s z hz
  rcases hs with ⟨x, hx, hb⟩ | ⟨e, he, hb⟩
  · exact Or.inl ⟨x, hlog x hx, hb⟩
  · exact Or.inr ⟨e, hlv ▸ he, hb⟩

/-- **The adversary after the certificate: identical until `bad`.** -/
lemma tv_A2c_le {α : Type} (oa : OracleComp (aspec U S C M) α) (s : St U S C) :
    let : MeasurableSpace α := ⊤
    measureETVDist ((simulateQ (cImpl sg mstar) oa).run' s)
        ((simulateQ (idealC sg mstar) oa).run' s) ≤
      Pr{let r ← (simulateQ (idealC sg mstar) oa).run s}[badC QQ ok r.2] := by
  intro
  rw [measureETVDist_comm]
  refine measureETVDist_simulateQ_run'_le_prEvent_bad (idealC sg mstar) (cImpl sg mstar)
    (badC QQ ok) (fun t s hs q => ?_) (badC_mono sg mstar QQ ok _ _) (badC_mono sg mstar QQ ok _ _)
    oa s
  cases t with
  | coin n => rfl
  | sign v m => rfl
  | hash x =>
    by_cases hx : badPt QQ ok x = true
    · have hb : ∀ (vw : St U S C → List (TP U S C × C)),
          ∀ z ∈ support (((aImpl sg mstar vw (fun _ _ => false)) (.hash x)).run s),
            badC QQ ok z.2 := fun vw z hz =>
        Or.inl ⟨x, (aImpl_post sg mstar vw _ (.hash x) s z hz).2.2 x rfl, hx⟩
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (hb _ z hz),
        prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (hb _ z hz)]
    · have hlv : lk s.lv x = none := by
        refine lk_none_of_forall _ _ fun e he hex => ?_
        have : badPt QQ ok e.1 = true := by
          by_contra hc
          exact hs (Or.inr ⟨e, he, by simpa using hc⟩)
        rw [hex] at this; exact hx this
      have : lk (vNoLv s) x = lk (vAll s) x := by
        simp only [vNoLv, vAll, lk_append, hlv, Option.none_or]
      simp only [aImpl, StateT.run_mk, this]

/-! ### `G₀'` and its projection onto `G₁` -/

/-- The real oracles keep every `main` point in the log. -/
lemma cImpl_mainlog {α : Type} (oa : OracleComp (aspec U S C M) α) (s : St U S C)
    (hs : ∀ e ∈ s.main, e.1 ∈ s.log) :
    ∀ r ∈ support ((simulateQ (cImpl sg mstar) oa).run s), ∀ e ∈ r.2.main, e.1 ∈ r.2.log := by
  refine forall_mem_support_simulateQ_run_of_bad (cImpl sg mstar)
    (fun r : St U S C => ∀ e ∈ r.main, e.1 ∈ r.log) (fun t r hr z hz => ?_) oa hs
  intro e he
  have hlog := (aImpl_post sg mstar vAll (fun _ _ => false) t r z hz).2.1
  cases t with
  | coin n =>
    simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hr e he
  | sign v m =>
    simp only [aImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hr e he
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact hr e he
  | hash x =>
    simp only [aImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact List.mem_cons_of_mem _ (hr e he)
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨c, _, rfl⟩ := hz
      simp only [List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (hr e he)

/-- The log only grows. -/
lemma aImpl_log_mono {α : Type} (vw : St U S C → List (TP U S C × C))
    (fl : St U S C → TP U S C → Bool) (oa : OracleComp (aspec U S C M) α) (s : St U S C) :
    ∀ r ∈ support ((simulateQ (aImpl sg mstar vw fl) oa).run s), ∀ x ∈ s.log, x ∈ r.2.log :=
  forall_mem_support_simulateQ_run_of_bad (aImpl sg mstar vw fl)
    (fun r : St U S C => ∀ x ∈ s.log, x ∈ r.log)
    (fun t r hr z hz x hx => (aImpl_post sg mstar vw fl t r z hz).2.1 x (hr x hx)) oa
    (fun _ hx => hx)

/-- The vote-leaf entries are fixed after the certificate. -/
lemma aImpl_lv {α : Type} (vw : St U S C → List (TP U S C × C))
    (fl : St U S C → TP U S C → Bool) (oa : OracleComp (aspec U S C M) α) (s : St U S C) :
    ∀ r ∈ support ((simulateQ (aImpl sg mstar vw fl) oa).run s), r.2.lv = s.lv :=
  forall_mem_support_simulateQ_run_of_bad (aImpl sg mstar vw fl)
    (fun r : St U S C => r.lv = s.lv)
    (fun t r hr z hz => (aImpl_post sg mstar vw fl t r z hz).1.trans hr) oa rfl

omit [Inhabited C] in
lemma idealC_proj (t : AIdx U S C M) (s : St U S C) :
    Prod.map id (fun s : St U S C => { s with lv := [] }) <$> ((idealC sg mstar) t).run s =
      ((cImpl sg mstar) t).run { s with lv := [] } := by
  cases t with
  | coin n => simp [aImpl, Prod.map]; rfl
  | hash x =>
    have : vAll ({ s with lv := [] } : St U S C) = vNoLv s := by simp [vAll, vNoLv]
    simp only [aImpl, StateT.run_mk, this]
    cases lk (vNoLv s) x <;> simp [Prod.map] <;> rfl
  | sign v m => simp only [aImpl, StateT.run_mk]; split <;> simp [Prod.map] <;> rfl

omit [DecidableEq M] [Inhabited C] in
lemma hidP_ghost_proj (pt : ℕ → ℕ → C) : ∀ (k i : ℕ) (s : St U S C),
    (fun z => (z.1, ({ z.2 with lv := [] } : St U S C))) <$>
        hidP l pt (ghostLeaf sg mstar) realNode k i s =ᵈ
      hidP l pt unifLeaf realNode k i { s with lv := [] } := by
  intro k
  induction k with
  | zero =>
    intro i s
    simp only [hidP]
    split
    · simp only [ghostLeaf, unifLeaf, map_bind, map_pure]
      exact EvalDistEq.bind_const _ _
    · simp only [map_pure]; exact EvalDistEq.rfl
  | succ k ih =>
    intro i s
    simp only [hidP]
    split
    · have hnode : ∀ (x : TP U S C) (s' : St U S C),
          (fun z => (z.1, ({ z.2 with lv := [] } : St U S C))) <$> realNode x s' =
            realNode x { s' with lv := [] } := by
        intro x s'
        simp only [realNode, vNoLv]
        cases lk (s'.hid ++ s'.main) x <;> simp
      simp only [map_bind, hnode]
      calc (hidP l pt (ghostLeaf sg mstar) realNode k (2 * i) s >>= fun z₁ =>
            hidP l pt (ghostLeaf sg mstar) realNode k (2 * i + 1) z₁.2 >>= fun z₂ =>
              realNode (.node z₁.1 z₂.1) { z₂.2 with lv := [] })
          = (hidP l pt (ghostLeaf sg mstar) realNode k (2 * i) s >>= fun z₁ =>
              ((fun z => (z.1, ({ z.2 with lv := [] } : St U S C))) <$>
                hidP l pt (ghostLeaf sg mstar) realNode k (2 * i + 1) z₁.2) >>= fun z₂ =>
                  realNode (.node z₁.1 z₂.1) z₂.2) := by
            simp only [bind_map_left]
        _ =ᵈ (hidP l pt (ghostLeaf sg mstar) realNode k (2 * i) s >>= fun z₁ =>
              hidP l pt unifLeaf realNode k (2 * i + 1) { z₁.2 with lv := [] } >>= fun z₂ =>
                realNode (.node z₁.1 z₂.1) z₂.2) :=
            EvalDistEq.bind EvalDistEq.rfl fun z₁ => (ih _ z₁.2).bind fun _ => EvalDistEq.rfl
        _ = (((fun z => (z.1, ({ z.2 with lv := [] } : St U S C))) <$>
              hidP l pt (ghostLeaf sg mstar) realNode k (2 * i) s) >>= fun z₁ =>
              hidP l pt unifLeaf realNode k (2 * i + 1) z₁.2 >>= fun z₂ =>
                realNode (.node z₁.1 z₂.1) z₂.2) := by
            simp only [bind_map_left]
        _ =ᵈ _ := (ih _ s).bind fun _ => EvalDistEq.rfl
    · simp only [map_pure]; exact EvalDistEq.rfl

omit [DecidableEq M] in
lemma certify_ghost_proj (s : St U S C) (hlv : s.lv = []) :
    (fun w => (w.1, ({ w.2 with lv := [] } : St U S C))) <$>
        certify l k₀ (ghostLeaf sg mstar) realNode certX s =ᵈ
      certify l k₀ unifLeaf realNode certX s := by
  simp only [certify, map_bind, map_pure]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  obtain ⟨ez, _⟩ := pubPhase_state l k₀ 0 s z hz
  have hz2 : ({ z.2 with lv := [] } : St U S C) = z.2 := by
    rw [ez, hlv]
  calc (hidP l (ptOf z.1) (ghostLeaf sg mstar) realNode k₀ 0 z.2 >>= fun w =>
        certX w.1 >>= fun x => pure (x, ({ w.2 with lv := [] } : St U S C)))
      = ((fun w => (w.1, ({ w.2 with lv := [] } : St U S C))) <$>
          hidP l (ptOf z.1) (ghostLeaf sg mstar) realNode k₀ 0 z.2) >>= fun w =>
            certX w.1 >>= fun x => pure (x, w.2) := by
        simp only [bind_map_left]
    _ =ᵈ hidP l (ptOf z.1) unifLeaf realNode k₀ 0 { z.2 with lv := [] } >>= fun w =>
            certX w.1 >>= fun x => pure (x, w.2) :=
        (hidP_ghost_proj sg mstar l _ k₀ 0 z.2).bind fun _ => EvalDistEq.rfl
    _ = _ := by rw [hz2]

variable {Ta : Type} (A₁ : OracleComp (aspec U S C M) Ta)
  (A₂ : Ta → X → OracleComp (aspec U S C M) Bool)

/-- **`G₀'`**: signed votes, fresh vote-leaf digests kept in `lv`, `A₂` on the table without `lv`. -/
def G0' : ProbComp (Bool × St U S C) :=
  runG (cImpl sg mstar) (idealC sg mstar) (certify l k₀ (ghostLeaf sg mstar) realNode certX) A₁ A₂

/-- `G₀'` without `lv` is `G₁`. -/
lemma G0'_proj :
    Prod.map id (fun s : St U S C => { s with lv := [] }) <$> G0' sg mstar k₀ certX l A₁ A₂ =ᵈ
      G1 sg mstar k₀ certX l A₁ A₂ := by
  simp only [G0', G1, runG, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hlv : z.2.lv = [] := (cImpl_fixed sg mstar A₁ St.init z hz).1
  have e : ∀ w : X × St U S C,
      Prod.map id (fun s : St U S C => { s with lv := [] }) <$>
          (simulateQ (idealC sg mstar) (A₂ z.1 w.1)).run w.2 =
        (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run { w.2 with lv := [] } :=
    fun w => map_run_simulateQ_eq_of_query_map_eq _ _ _ (idealC_proj sg mstar) _ _
  simp only [e]
  calc (certify l k₀ (ghostLeaf sg mstar) realNode certX z.2 >>= fun w =>
        (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run { w.2 with lv := [] })
      = ((fun w => (w.1, ({ w.2 with lv := [] } : St U S C))) <$>
          certify l k₀ (ghostLeaf sg mstar) realNode certX z.2) >>= fun w =>
            (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run w.2 := by
        rw [bind_map_left]
    _ =ᵈ _ := (certify_ghost_proj sg mstar k₀ certX l z.2 hlv).bind fun _ => EvalDistEq.rfl

/-- In `G₀'`, `badC` is exactly a logged `bad` query, with the probability it has in `G₁`. -/
lemma G0'_bad (hl : ∀ i v, l i = some v → v ∈ QQ)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sg v mstar), ok v σ = true) :
    Pr{let r ← G0' sg mstar k₀ certX l A₁ A₂}[badC QQ ok r.2] =
      Pr{let r ← G1 sg mstar k₀ certX l A₁ A₂}[∃ x ∈ r.2.log, badPt QQ ok x = true] := by
  have h₁ : Pr{let r ← G0' sg mstar k₀ certX l A₁ A₂}[badC QQ ok r.2] =
      Pr{let r ← G0' sg mstar k₀ certX l A₁ A₂}[∃ x ∈ r.2.log, badPt QQ ok x = true] := by
    refine prEvent_congr_of_support _ _ _ fun r hr => ⟨fun h => ?_, Or.inl⟩
    rcases h with h | ⟨e, he, hb⟩
    · exact h
    · exfalso
      simp only [G0', runG, mem_support_bind_iff] at hr
      obtain ⟨z, hz, w, hw, hr⟩ := hr
      have hlv : z.2.lv = [] := (cImpl_fixed sg mstar A₁ St.init z hz).1
      rw [aImpl_lv sg mstar _ _ _ _ r hr] at he
      have := (certify_ghost_post sg mstar QQ ok k₀ certX l hl hcorr z.2 hlv w hw).2 e he
      rw [this] at hb; exact absurd hb (by simp)
  rw [h₁]
  have h₂ := (G0'_proj sg mstar k₀ certX l A₁ A₂).prEvent_eq
    (fun r : Bool × St U S C => ∃ x ∈ r.2.log, badPt QQ ok x = true)
  rw [Functor.map_map] at h₂
  exact h₂

/-- **Hop `G₀ → G₁` of `thm:hidden(b)`** (paper.tex, proof of `thm:hidden`(b): "until `bad` its
digest in `G₀` is an unqueried oracle value, uniform and independent of the view, and `G₀` and
`G₁` are identical until `bad`").

The adversary's output in `G₀` and in `G₁` are within the probability, in `G₁`, that some hash
query of the adversary (before or after the certificate) contains a valid vote on `(h, B)`
(`ok v σ`) by a validator `v ∈ QQ = Q₀ ∪ Q₁`. Hypotheses: every vote leaf of the layout is a
validator of `QQ` (`hl`), and signing is correct: every vote `sg v mstar` produces is valid
(`hcorr`).

Differences from the paper:
* `G₁` does not program `H` at a vote preimage; a query there is answered lazily (it is `bad`, so
  either answer is allowed);
* `bad` is a predicate on the adversary's logged hash queries only; signing never queries the tree
  hash (domain separation), and the signing oracle refuses the vote message `mstar`;
* fixed quorums, one certificate between two adversary phases, as for `hop_G1_G2`. -/
theorem hop_G0_G1 (hl : ∀ i v, l i = some v → v ∈ QQ)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sg v mstar), ok v σ = true) :
    measureETVDist (Prod.fst <$> G0 sg mstar k₀ certX l A₁ A₂)
        (Prod.fst <$> G1 sg mstar k₀ certX l A₁ A₂) ≤
      Pr{let r ← G1 sg mstar k₀ certX l A₁ A₂}[∃ x ∈ r.2.log, badPt QQ ok x = true] := by
  have hproj : Prod.fst <$> G0' sg mstar k₀ certX l A₁ A₂ =ᵈ
      Prod.fst <$> G1 sg mstar k₀ certX l A₁ A₂ := by
    have := (G0'_proj sg mstar k₀ certX l A₁ A₂).map Prod.fst
    rw [Functor.map_map] at this
    exact this
  rw [← measureETVDist_congr_right hproj, ← G0'_bad sg mstar QQ ok k₀ certX l A₁ A₂ hl hcorr]
  have e0 : Prod.fst <$> G0 sg mstar k₀ certX l A₁ A₂ =
      ((simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
        certify l k₀ (realLeaf sg mstar) realNode certX z.2 >>= fun w =>
          Prod.fst <$> (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run w.2) := by
    simp only [G0, runG, map_bind]
  have e1 : Prod.fst <$> G0' sg mstar k₀ certX l A₁ A₂ =
      ((simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
        certify l k₀ (ghostLeaf sg mstar) realNode certX z.2 >>= fun w =>
          Prod.fst <$> (simulateQ (idealC sg mstar) (A₂ z.1 w.1)).run w.2) := by
    simp only [G0', runG, map_bind]
  have e2 : G0' sg mstar k₀ certX l A₁ A₂ =
      ((simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
        certify l k₀ (ghostLeaf sg mstar) realNode certX z.2 >>= fun w =>
          (simulateQ (idealC sg mstar) (A₂ z.1 w.1)).run w.2) := rfl
  rw [e0, e1, e2]
  refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
  rw [prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support ((simulateQ (cImpl sg mstar) A₁).run St.init)
  · refine mul_le_mul' le_rfl ?_
    obtain ⟨hlv, hhid, _⟩ := cImpl_fixed sg mstar A₁ St.init z hz
    by_cases hb : ∃ x ∈ z.2.log, badPt QQ ok x = true
    · refine (measureETVDist_le_one _ _).trans (le_of_eq ?_)
      refine (prEvent_eq_one_of_forall_mem_support _ _ fun r hr => ?_).symm
      simp only [mem_support_bind_iff] at hr
      obtain ⟨w, hw, hr⟩ := hr
      obtain ⟨x, hx, hbx⟩ := hb
      have hwlog := (certify_ghost_post sg mstar QQ ok k₀ certX l hl hcorr z.2 hlv w hw).1
      exact Or.inl ⟨x, aImpl_log_mono sg mstar _ _ _ _ r hr x (hwlog ▸ hx), hbx⟩
    · have hm : ∀ e ∈ z.2.main, badPt QQ ok e.1 = false := by
        intro e he
        have := cImpl_mainlog sg mstar A₁ St.init (by simp [St.init]) z hz e he
        by_contra hc
        exact hb ⟨e.1, this, by simpa using hc⟩
      have hc := certify_real_ghost sg mstar QQ ok k₀ certX l hl hcorr z.2 hlv hhid hm
      rw [measureETVDist_congr_left (hc.bind fun _ => EvalDistEq.rfl)]
      refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
      rw [prEvent_bind_eq_tsum]
      refine tsum_le_tsum fun w => mul_le_mul' le_rfl ?_
      have := tv_A2c_le sg mstar QQ ok (A₂ z.1 w.1) w.2
      simpa [StateT.run'_eq] using this
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun r hr (e : r = z) => hz (e ▸ hr),
      zero_mul, zero_mul]

end LeanGames.HChain
