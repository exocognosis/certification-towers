import LeanGames.H6Verify

/-!
# `thm:comp`, `H₆`: the SelfTargetMSIS step

* `hspec`, `roImpl`: the random oracle alone (coins and `H`), lazily sampled.
* `stGame`, `stVf`: SelfTargetMSIS in verification form: given `(A, t)` (`A ← AD₀`, `t` uniform)
  and `H`, the adversary outputs `(μ, c̃, z, h)`; it wins iff `z` is short and
  `c̃ = H(μ ‖ W(A, t, c̃, z, h))`, `H` queried by the challenger.
* `redImpl`, `redST`: the reduction `B'`: it runs the `simEuf` adversary, keeps the points
  `Sim_batch` programs in its own table (programming as `Sim_batch` does), and forwards `H` at
  every other point to the challenger.
* `red_step`: the reduction composed with the challenger's oracle is `Sim_batch(A, t)` on the
  merged table (programmed points over the challenger's oracle), step by step.
* `prog_inv`: a programmed point is at a message with a charged attempt, so a fresh message has
  no programmed point: there the simulator's table is the challenger's oracle.
* `hop_stmsis`: `Pr_{G_unif}[forge] ≤ Adv_STMSIS(B')`.
* `stmsis_link`: the link to the textbook form `[A | t₁·2^d | I]` as a named hypothesis.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-! ## The random oracle alone -/

/-- Queries to the random oracle alone: coins and `H(μ ‖ w)`. -/
inductive HIdx (M W : Type) where
  | coin (n : ℕ)
  | hash (μ : M) (w : W)

/-- Answers. -/
def hspec (M W C : Type) : OracleSpec (HIdx M W) := fun
  | .coin n => Fin (n + 1)
  | .hash _ _ => C

section RO

variable {M W C : Type} [DecidableEq M] [DecidableEq W] [SampleableType C]

/-- The lazily sampled random oracle (`realChal`, as in every game of the model). -/
def roImpl : QueryImpl (hspec M W C) (StateT (M → W → Option C) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun h => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, h)
  | .hash μ w => StateT.mk fun h => do
      let c ← realChal h μ w
      pure (c, upd h μ w c)

/-- Coins of the oracle interface. -/
def coinH : QueryImpl unifSpec (OracleComp (hspec M W C)) := fun n =>
  liftM (OracleSpec.query (spec := hspec M W C) (.coin n))

/-- A `ProbComp` run on the interface's coins. -/
def liftH {α : Type} (pc : ProbComp α) : OracleComp (hspec M W C) α :=
  simulateQ (coinH (M := M) (W := W) (C := C)) pc

lemma run_hquery {σ : Type} (h : QueryImpl (hspec M W C) (StateT σ ProbComp))
    (t : HIdx M W) (s : σ) :
    (simulateQ h (liftM (OracleSpec.query (spec := hspec M W C) t))).run s = (h t).run s := by
  simp

theorem run_liftH {α : Type} (pc : ProbComp α) (h : M → W → Option C) :
    (simulateQ (roImpl (M := M) (W := W) (C := C)) (liftH pc)).run h =
      (fun a => (a, h)) <$> pc := by
  induction pc using OracleComp.inductionOn generalizing h with
  | pure a => simp [liftH]
  | query_bind n k ih =>
    simp only [liftH, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind] at ih ⊢
    rw [show (simulateQ roImpl (coinH (M := M) (W := W) (C := C) n)).run h =
      (roImpl (.coin n)).run h from run_hquery roImpl (.coin n) h, map_bind]
    simp only [roImpl, StateT.run_mk, ih]
    rfl

/-- A hash query to the challenger. -/
def hq (μ : M) (w : W) : OracleComp (hspec M W C) C :=
  liftM (OracleSpec.query (spec := hspec M W C) (.hash μ w))

lemma run_hq (μ : M) (w : W) (h : M → W → Option C) :
    (simulateQ roImpl (hq μ w)).run h = (do let c ← realChal h μ w; pure (c, upd h μ w c)) := by
  simp only [hq]
  erw [run_hquery]
  rfl

end RO

/-! ## SelfTargetMSIS -/

section ST

variable {Msg W C AM Tv : Type} [DecidableEq Msg] [DecidableEq W] [SampleableType C]
  [DecidableEq C]

/-- **SelfTargetMSIS, generic form.** `A ← AD₀`, `t ← TU`; the adversary gets `(A, t)` and the
random oracle and outputs `(μ, y)`; it wins iff `ok y` and the challenger's query
`H(μ ‖ pt (A, t) y)` answers `cl y`. -/
def stGame {Y : Type} (AD₀ : ProbComp AM) (TU : ProbComp Tv) (ok : Y → Bool)
    (pt : AM × Tv → Y → W) (cl : Y → C) (B : AM × Tv → OracleComp (hspec Msg W C) (Msg × Y)) :
    ProbComp Bool := do
  let A ← AD₀
  let t ← TU
  let r ← (simulateQ roImpl (B (A, t))).run (fun _ _ => none)
  let c ← realChal r.2 r.1.1 (pt (A, t) r.1.2)
  pure (ok r.1.2 && decide (c = cl r.1.2))

/-- **SelfTargetMSIS in verification form (`thm:comp`, `H₆`).** Given uniform `(A, t)` and `H`, the
adversary outputs `(μ, c̃, z, h)`; it wins iff `z` is short and `c̃ = H(μ ‖ W(A, t, c̃, z, h))`
(`mlVf` with the challenger's oracle). -/
def stVf {Zv Hn : Type} (AD₀ : ProbComp AM) (TU : ProbComp Tv) (short : Zv → Bool)
    (Wf : AM × Tv → C → Zv → Hn → W)
    (B : AM × Tv → OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn))) : ProbComp Bool :=
  stGame AD₀ TU (fun y => short y.2.1) (fun pk y => Wf pk y.1 y.2.1 y.2.2) (fun y => y.1) B

/-- **The link to the textbook form (`thm:comp`, `H₆`; [KLS18], [Barbosa et al. 2023, Lemma 7]).**
The textbook SelfTargetMSIS asks for a short `y` and `μ` with `H(μ ‖ [A | t₁·2^d | I] y) = c(y)`;
here it is `stGame` with `(okT, ptT, clT)`. The named hypothesis `hlink` is the reduction from the
verification form to it (absorbing `t₀` and the hint into the short part); with `hTB` bounding the
textbook form, the verification form is bounded by the same advantage. -/
theorem stmsis_link {Zv Hn Y : Type} (AD₀ : ProbComp AM) (TU : ProbComp Tv) (short : Zv → Bool)
    (Wf : AM × Tv → C → Zv → Hn → W) (okT : Y → Bool) (ptT : AM × Tv → Y → W) (clT : Y → C)
    (AdvSTMSIS : ℝ≥0∞)
    (hlink : ∀ B : AM × Tv → OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn)),
      ∃ B' : AM × Tv → OracleComp (hspec Msg W C) (Msg × Y),
        Pr{let b ← stVf AD₀ TU short Wf B}[b = true] ≤
          Pr{let b ← stGame AD₀ TU okT ptT clT B'}[b = true])
    (hTB : ∀ B' : AM × Tv → OracleComp (hspec Msg W C) (Msg × Y),
      Pr{let b ← stGame AD₀ TU okT ptT clT B'}[b = true] ≤ AdvSTMSIS)
    (B : AM × Tv → OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn))) :
    Pr{let b ← stVf AD₀ TU short Wf B}[b = true] ≤ AdvSTMSIS := by
  obtain ⟨B', h⟩ := hlink B
  exact h.trans (hTB B')

end ST

/-! ## The reduction -/

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

section Merge

/-- The programmed table over the challenger's oracle. -/
def mergeC (c h : Msg → W → Option C) : Msg → W → Option C := fun μ w =>
  match c μ w with
  | some x => some x
  | none => h μ w

lemma mergeC_upd (c h : Msg → W → Option C) (μ : Msg) (w : W) (x : C) :
    mergeC (upd c μ w x) h = upd (mergeC c h) μ w x := by
  funext μ' w'
  unfold mergeC upd
  split_ifs <;> rfl

lemma mergeC_upd_none (c h : Msg → W → Option C) (μ : Msg) (w : W) (x : C) (hc : c μ w = none) :
    mergeC c (upd h μ w x) = upd (mergeC c h) μ w x := by
  funext μ' w'
  unfold mergeC upd
  by_cases e : μ' = μ ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := e
    simp [hc]
  · simp only [e, ite_false]

lemma upd_of_some (f : Msg → W → Option C) (μ : Msg) (w : W) (x : C) (h : f μ w = some x) :
    upd f μ w x = f := by
  funext μ' w'
  unfold upd
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e; exact h.symm
  · rfl

lemma realChal_congr (f g : Msg → W → Option C) (μ : Msg) (w : W) (h : f μ w = g μ w) :
    realChal f μ w = realChal g μ w := by
  unfold realChal; rw [h]

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

lemma simCache_merge (c h : Msg → W → Option C) (μ : Msg) (x : C) (o : Option Z) :
    simCache simPoint (mergeC c h) μ x o = mergeC (simCache simPoint c μ x o) h := by
  cases o with
  | none => rfl
  | some z => exact (mergeC_upd c h μ _ x).symm

/-- `Sim_batch` writes its table without reading it, so it commutes with the merge. -/
lemma sbatch_merge (μ : Msg) (h : Msg → W → Option C) : ∀ (k i : ℕ) (acc : Option (ℕ × Z))
    (c : Msg → W → Option C),
    sbatch simAtt simPoint μ k i acc (mergeC c h) =
      (fun r => (r.1, r.2.1, mergeC r.2.2 h)) <$> sbatch simAtt simPoint μ k i acc c
  | 0, i, acc, c => by simp [sbatch]
  | k + 1, i, acc, c => by
    simp only [sbatch, map_bind, map_pure]
    refine bind_congr fun x => bind_congr fun o => ?_
    rw [simCache_merge, sbatch_merge μ h k, bind_map_left]

/-- `Sim_batch` programs only at the launched message, and only if it runs an attempt. -/
lemma sbatch_cache (μ : Msg) : ∀ (k i : ℕ) (acc : Option (ℕ × Z)) (c : Msg → W → Option C),
    ∀ y ∈ support (sbatch simAtt simPoint μ k i acc c), ∀ μ' w,
      y.2.2 μ' w ≠ none → c μ' w ≠ none ∨ (μ' = μ ∧ k ≠ 0)
  | 0, i, acc, c => by
    intro y hy μ' w hw
    simp only [sbatch, support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact Or.inl hw
  | k + 1, i, acc, c => by
    intro y hy μ' w hw
    simp only [sbatch, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨x, -, o, -, rest, hrest, rfl⟩ := hy
    rcases sbatch_cache μ k _ _ _ rest hrest μ' w hw with h | h
    · cases o with
      | none => exact Or.inl h
      | some z =>
        simp only [simCache, upd] at h
        split_ifs at h with e
        · exact Or.inr ⟨e.1, by omega⟩
        · exact Or.inl h
    · exact Or.inr ⟨h.1, by omega⟩

end Merge

section Red

variable (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-- **The reduction's handler for the `simEuf` adversary.** Its state is `Sim_batch`'s, its table
holding the programmed points only. Coins, launches and reveals are `Sim_batch(A, t)`'s (on the
challenger's coins); a hash query is answered from the table at a programmed point and forwarded
to the challenger's `H` at every other point. -/
def redImpl (pk : AM × Tv) : QueryImpl (bspec Msg W C Z)
    (StateT (RState Msg W C (ℕ × Z)) (OracleComp (hspec Msg W C))) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => liftH ((simOf P pk (.coin n)).run s)
  | .hash μ w => StateT.mk fun s =>
      match s.cache μ w with
      | some c => pure (c, s)
      | none => (fun c => (c, s)) <$> hq μ w
  | .launch μ => StateT.mk fun s => liftH ((simOf P pk (.launch μ)).run s)
  | .reveal => StateT.mk fun s => liftH ((simOf P pk .reveal).run s)

/-- The merged state: `Sim_batch`'s state with the programmed table over the challenger's oracle. -/
def projR (p : RState Msg W C (ℕ × Z) × (Msg → W → Option C)) : RState Msg W C (ℕ × Z) :=
  ⟨mergeC p.1.cache p.2, p.1.ctr, p.1.pend⟩

/-- Programmed points are at messages with a charged attempt. -/
def ProgInv (s : RState Msg W C (ℕ × Z)) : Prop := ∀ μ w, s.cache μ w ≠ none → s.ctr μ ≠ 0

lemma composeSt_run' {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ τ : Type}
    (h₁ : QueryImpl spec (StateT σ (OracleComp spec'))) (h₂ : QueryImpl spec' (StateT τ ProbComp))
    (t : ι) (p : σ × τ) :
    (HChain.composeSt h₁ h₂ t).run p =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ h₂ ((h₁ t).run p.1)).run p.2 := rfl

lemma projR_init : projR (Msg := Msg) (W := W) (C := C) (Z := Z) (rInit, fun _ _ => none) = rInit :=
  rfl

lemma comp_lift (pk : AM × Tv) (t : Rej.Idx Msg W) (ht : ∀ μ w, t ≠ .hash μ w)
    (p : RState Msg W C (ℕ × Z) × (Msg → W → Option C)) :
    (HChain.composeSt (redImpl P pk) roImpl t).run p =
      (fun a => (a.1, (a.2, p.2))) <$> (simOf P pk t).run p.1 := by
  rw [composeSt_run']
  cases t with
  | hash μ w => exact absurd rfl (ht μ w)
  | coin n => simp only [redImpl, StateT.run_mk, run_liftH, Functor.map_map]
  | launch μ => simp only [redImpl, StateT.run_mk, run_liftH, Functor.map_map]
  | reveal => simp only [redImpl, StateT.run_mk, run_liftH, Functor.map_map]

/-- **The reduction is `Sim_batch` on the merged table, step by step.** Running a query through the
reduction and then the challenger's oracle, and merging the two tables, is running it through
`Sim_batch(A, t)` on the merged state. -/
theorem red_step (pk : AM × Tv) (t : Rej.Idx Msg W)
    (p : RState Msg W C (ℕ × Z) × (Msg → W → Option C)) :
    Prod.map id (projR (Msg := Msg) (W := W) (C := C) (Z := Z)) <$>
        (HChain.composeSt (redImpl P pk) roImpl t).run p =
      (simOf P pk t).run (projR p) := by
  obtain ⟨s, h⟩ := p
  cases t with
  | coin n =>
    rw [comp_lift P pk _ (fun _ _ e => by cases e), Functor.map_map]
    simp [simOf, bsimImpl, projR]
  | reveal =>
    rw [comp_lift P pk _ (fun _ _ e => by cases e), Functor.map_map]
    simp [simOf, bsimImpl, projR]
  | launch μ =>
    rw [comp_lift P pk _ (fun _ _ e => by cases e), Functor.map_map]
    simp only [simOf, bsimImpl, StateT.run_mk, projR]
    split_ifs
    · rw [sbatch_merge, Functor.map_map, Functor.map_map]
      rfl
    · rfl
  | hash μ w =>
    rw [composeSt_run']
    cases hc : s.cache μ w with
    | some c =>
      simp only [redImpl, StateT.run_mk, hc]
      erw [simulateQ_pure, StateT.run_pure, map_pure]
      have hm : (projR (s, h)).cache μ w = some c := by simp [projR, mergeC, hc]
      simp only [simOf, bsimImpl, StateT.run_mk]
      erw [realChal_congr _ (fun _ _ => some c) μ w hm]
      simp only [realChal, pure_bind]
      simp only [Prod.map, id, upd_of_some _ μ w c hm]
    | none =>
      simp only [redImpl, StateT.run_mk, hc]
      erw [simulateQ_map, StateT.run_map, run_hq (C := C)]
      have hm : (projR (s, h)).cache μ w = h μ w := by simp [projR, mergeC, hc]
      simp only [simOf, bsimImpl, StateT.run_mk]
      erw [realChal_congr (C := C) _ h μ w hm]
      show Prod.map id projR <$> ((fun r : (C × RState Msg W C (ℕ × Z)) × (Msg → W → Option C) =>
          (r.1.1, (r.1.2, r.2))) <$>
          ((fun p : C × (Msg → W → Option C) => ((p.1, s), p.2)) <$>
            (realChal h μ w >>= fun c => pure (c, upd h μ w c)))) =
        (realChal h μ w >>= fun c => pure (c, (⟨upd (projR (s, h)).cache μ w c,
          (projR (s, h)).ctr, (projR (s, h)).pend⟩ : RState Msg W C (ℕ × Z))))
      rw [Functor.map_map, Functor.map_map, map_bind]
      refine bind_congr fun x => ?_
      simp only [map_pure, projR, Prod.map, id]
      rw [mergeC_upd_none s.cache h μ w x hc]

/-- **Programmed points stay at charged messages** under every step of the composed reduction. -/
theorem prog_inv (pk : AM × Tv) (t : Rej.Idx Msg W)
    (p : RState Msg W C (ℕ × Z) × (Msg → W → Option C)) (hp : ProgInv p.1)
    (y) (hy : y ∈ support ((HChain.composeSt (redImpl P pk) roImpl t).run p)) :
    ProgInv y.2.1 := by
  obtain ⟨s, h⟩ := p
  cases t with
  | hash μ w =>
    rw [composeSt_run'] at hy
    cases hc : s.cache μ w with
    | some c =>
      simp only [redImpl, StateT.run_mk, hc, simulateQ_pure, StateT.run_pure, map_pure,
        support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact hp
    | none =>
      simp only [redImpl, StateT.run_mk, hc] at hy
      erw [simulateQ_map, StateT.run_map] at hy
      simp only [Functor.map_map, support_map, Set.mem_image] at hy
      obtain ⟨_, _, rfl⟩ := hy; exact hp
  | coin n =>
    rw [comp_lift P pk _ (fun _ _ e => by cases e)] at hy
    simp only [simOf, bsimImpl, StateT.run_mk, map_bind, map_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact hp
  | reveal =>
    rw [comp_lift P pk _ (fun _ _ e => by cases e)] at hy
    simp only [simOf, bsimImpl, StateT.run_mk, map_pure, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy; exact hp
  | launch μ =>
    rw [comp_lift P pk _ (fun _ _ e => by cases e)] at hy
    simp only [simOf, bsimImpl, StateT.run_mk] at hy
    split_ifs at hy
    · simp only [Functor.map_map, support_map, Set.mem_image] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      intro μ' w hw
      rcases sbatch_cache _ _ μ _ _ _ _ r hr μ' w hw with e | e
      · have := hp μ' w e
        simp only at this ⊢
        simp only [addS]
        by_cases hμ : μ' = μ
        · subst hμ; simp only [Function.update_self]; omega
        · simpa [Function.update_of_ne hμ] using this
      · obtain ⟨rfl, hk⟩ := e
        simp only [addS, Function.update_self]; omega
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact hp

end Red

/-! ## The SelfTargetMSIS bound -/

section Bound

variable {Zv Hn : Type} {short : Zv → Bool}
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn (MLSig C Zv Hn short))

/-- **The SelfTargetMSIS reduction `B'` (`thm:comp`, `H₆`).** It runs the `simEuf` adversary on its
challenge `(A, t)` through `redImpl` (programming as `Sim_batch` does, forwarding `H` at every
unprogrammed point) and outputs the forgery `(μ, c̃, z, h)`. -/
def redST (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × MLSig C Zv Hn short))
    (pk : AM × Tv) : OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn)) := do
  let x ← (simulateQ (redImpl P pk) (B pk)).run' rInit
  pure (x.1, (x.2.1, x.2.2.1.val, x.2.2.2))

lemma prEvent_bind_mono_supp {β γ δ : Type} (mx : ProbComp β) (f : β → ProbComp γ)
    (g : β → ProbComp δ) (p : γ → Prop) (q : δ → Prop)
    (h : ∀ x ∈ support mx, Pr{let z ← f x}[p z] ≤ Pr{let z ← g x}[q z]) :
    Pr{let z ← mx >>= f}[p z] ≤ Pr{let z ← mx >>= g}[q z] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (hzx : z = x) => hx (hzx ▸ hz)]
    simp

/-- The SelfTargetMSIS bound for a fixed public key. -/
theorem stmsis_pk (Wf : AM × Tv → C → Zv → Hn → W) (hver : P.verPt = mlVerPt Wf)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × MLSig C Zv Hn short)) (pk : AM × Tv) :
    Pr{let b ← eufQAt P B pk}[b = true] ≤
      Pr{let b ← (do
        let r ← (simulateQ roImpl (redST P B pk)).run (fun _ _ => none)
        let c ← realChal r.2 r.1.1 (Wf pk r.1.2.1 r.1.2.2.1 r.1.2.2.2)
        pure (short r.1.2.2.1 && decide (c = r.1.2.1)))}[b = true] := by
  set R := (simulateQ (HChain.composeSt (redImpl P pk) roImpl) (B pk)).run
    (rInit, fun _ _ => none) with hR
  have h1 : (simulateQ (simOf P pk) (B pk)).run rInit = Prod.map id projR <$> R :=
    by rw [← projR_init]
       exact (map_run_simulateQ_eq_of_query_map_eq _ _ projR (red_step P pk) (B pk) _).symm
  have h2 : (simulateQ roImpl (redST P B pk)).run (fun _ _ => none) =
      (fun q => ((q.1.1, (q.1.2.1, q.1.2.2.1.val, q.1.2.2.2)), q.2.2)) <$> R := by
    have hc := HChain.run_simulateQ_compose (redImpl P pk) roImpl (B pk) rInit (fun _ _ => none)
    rw [redST, StateT.run'_eq, bind_map_left, bind_pure_comp, simulateQ_map, StateT.run_map, hc,
      Functor.map_map]
  have hinv : ∀ q ∈ support R, ProgInv q.2.1 :=
    simulateQ_run_preserves_inv_of_query _ (fun p => ProgInv p.1)
      (fun t p hp y hy => prog_inv P pk t p hp y hy) (B pk) _ (fun _ _ h => absurd rfl h)
  unfold eufQAt
  rw [h1, h2, bind_map_left, bind_map_left]
  refine prEvent_bind_mono_supp R _ _ _ _ fun q hq => ?_
  obtain ⟨⟨m, σ⟩, s, h⟩ := q
  have hI := hinv _ hq
  simp only [Prod.map, id, hver, mlVerPt] at hI ⊢
  by_cases hm : s.ctr m = 0
  · have hn : s.cache m (Wf pk σ.1 σ.2.1.val σ.2.2) = none := by
      by_contra e; exact hI _ _ e hm
    rw [show (projR (s, h)).cache = mergeC s.cache h from rfl,
      realChal_congr (mergeC s.cache h) h m _ (by simp [mergeC, hn])]
    simp [projR, hm, σ.2.1.property]
  · simp [projR, hm]

/-- **The SelfTargetMSIS step of `H₆` (`thm:comp`; [KLS18], [Barbosa et al. 2023, Lemma 7]).**
With ML-DSA-shaped verification (`hver`) and `t` uniform, a forgery in the `H₆` game (verification
by query, fresh message) is a win of the reduction `B' = redST B` in SelfTargetMSIS (verification
form): `Pr_{G_unif}[forge] ≤ Adv_STMSIS(B')`.

Proof: the reduction composed with the challenger's oracle is `Sim_batch(A, t)` on the merged
table (`red_step`); a fresh message has no programmed point (`prog_inv`), so the game's query at
`(μ, w')` is the challenger's query (`stmsis_pk`).

Differences from the paper: the shortness test is carried by the signature type (`MLSig`); the
oracle is on `(μ, w)` with `μ` the key-separated message of the model; `W` is abstract. -/
theorem hop_stmsis (Wf : AM × Tv → C → Zv → Hn → W) (hver : P.verPt = mlVerPt Wf)
    (AD₀ : ProbComp AM) (TU : ProbComp Tv)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × MLSig C Zv Hn short)) :
    Pr{let b ← gUnif P AD₀ TU B}[b = true] ≤
      Pr{let b ← stVf AD₀ TU short Wf (redST P B)}[b = true] := by
  unfold gUnif pkUnif stVf stGame
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_mono _ _ _ _ _ fun A => prEvent_bind_mono _ _ _ _ _ fun t => ?_
  have := stmsis_pk P Wf hver B (A, t)
  simpa only [bind_assoc, pure_bind] using this

end Bound

end LeanGames.Comp
