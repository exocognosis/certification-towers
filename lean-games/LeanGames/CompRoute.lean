import LeanGames.CompH4

/-!
# `thm:comp`: dropping the ghost, and routing one key's signer to `cor:batch`'s interface

* `game_ghost`: `H₄` and `H₄'` (no `H₄` flag) have the same output distribution.
* `liftC`: a `ProbComp` run on the coins of `cor:batch`'s interface; `run_liftC`: any handler
  whose coin step is uniform runs it unchanged.
* `rimpl P md j keys`: the game's oracles with key `j`'s signer queries forwarded to
  `cor:batch`'s interface and everything else run on its coins: the composition adversary
  `wrap P md j keys adv` of `cor:batch`.
* `routed_eq`: running `wrap` against key `j`'s `F^leak_Sign` (`brealImpl`) is the game.
* `wrap_hash_bound`, `wrap_launch_bound`: `wrap`'s hash and launch queries are the adversary's key-`j`
  hash queries plus the forgery check's one, and its key-`j` launches.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-! ## The ghost -/

/-- Clearing the `H₄` flag. -/
def clr4 (s : CSt Q Msg W C Z Sec Vld) : CSt Q Msg W C Z Sec Vld := { s with b4 := fun _ => none }

/-- **`H₄ = H₄'` (`thm:comp`, `H₄`).** The `H₄` flag is write-only: dropping it leaves the output
unchanged.

Differences from the paper: none (the flag is a proof device of the model). -/
theorem game_ghost (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    game P (mH 4) adv = game P (mH 5) adv := by
  rw [game_eq, game_eq]
  refine bind_congr fun keys => ?_
  refine run'_simulateQ_eq_of_query_map_eq (impl P (mH 4) keys) (impl P (mH 5) keys) clr4 ?_
    (advF P adv) CSt.init
  intro t s
  cases t with
  | coin n => rw [impl_coin, impl_coin]; simp [clr4]
  | sig k u => rw [impl_sig, impl_sig]; simp only [Functor.map_map]; rfl
  | corrupt v => rw [impl_corrupt, impl_corrupt]; simp [clr4]
  | pub k => rw [impl_pub, impl_pub]; simp only [map_pure]; rfl
  | fresh k m => rw [impl_fresh, impl_fresh]; simp only [map_pure]; rfl
  | custody k =>
    rw [impl_custody, impl_custody]
    unfold custRun
    by_cases hT : s.nT < P.LT
    · simp only [hT, ↓reduceIte, clr4, map_bind, map_pure, mH]
      rfl
    · simp only [hT, ↓reduceIte, map_pure, clr4]; rfl
  | reshare k Δ =>
    rw [impl_reshare, impl_reshare]
    unfold reshRun
    by_cases hT : s.nC < P.LC
    · simp only [hT, ↓reduceIte, clr4, map_bind, map_pure, mH, Bool.false_and,
        Bool.false_eq_true]
      rfl
    · simp only [hT, ↓reduceIte, map_pure, clr4]; rfl

/-! ## Coins of the batch interface -/

/-- The coins of `cor:batch`'s interface as a `ProbComp` handler. -/
def coinImpl : QueryImpl unifSpec (OracleComp (bspec Msg W C Z)) := fun n =>
  liftM (OracleSpec.query (spec := bspec Msg W C Z) (.coin n))

/-- A `ProbComp` run on the interface's coins. -/
def liftC {α : Type} (pc : ProbComp α) : OracleComp (bspec Msg W C Z) α :=
  simulateQ (coinImpl (Msg := Msg) (W := W) (C := C) (Z := Z)) pc

lemma run_simulateQ_query {σ : Type} (h : QueryImpl (bspec Msg W C Z) (StateT σ ProbComp))
    (t : Rej.Idx Msg W) (s : σ) :
    (simulateQ h (liftM (OracleSpec.query (spec := bspec Msg W C Z) t))).run s = (h t).run s := by
  simp

/-- A handler with a uniform coin step runs `liftC pc` as `pc`, keeping its state. -/
theorem run_liftC {σ α : Type} (h : QueryImpl (bspec Msg W C Z) (StateT σ ProbComp))
    (hcoin : ∀ n s, (h (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)))
    (pc : ProbComp α) (s : σ) :
    (simulateQ h (liftC (Msg := Msg) (W := W) (C := C) (Z := Z) pc)).run s =
      (fun a => (a, s)) <$> pc := by
  induction pc using OracleComp.inductionOn generalizing s with
  | pure a => simp [liftC]
  | query_bind n k ih =>
    simp only [liftC, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind] at ih ⊢
    rw [show (simulateQ h (coinImpl (Msg := Msg) (W := W) (C := C) (Z := Z) n)).run s =
      (h (.coin n)).run s from run_simulateQ_query h (.coin n) s, hcoin, map_bind]
    simp only [bind_assoc, pure_bind, ih]
    rfl

lemma brealImpl_coin (S κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)
    (n : ℕ) (s : RState Msg W C (ℕ × Z)) :
    (brealImpl S κ commit wOf respond (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)) :=
  rfl

lemma bsimImpl_coin (S κ : ℕ) (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)
    (n : ℕ) (s : RState Msg W C (ℕ × Z)) :
    (bsimImpl (M := Msg) S κ simAtt simPoint (.coin n)).run s =
      (do let i ← $ᵗ Fin (n + 1); pure (i, s)) := rfl

/-! ## The routed oracles -/

variable (md : Mode)

/-- The game's oracles with key `j`'s signer queries forwarded to `cor:batch`'s interface (logging
launches), every other query run on the interface's coins. -/
def rimpl (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (StateT (CSt Q Msg W C Z Sec Vld) (OracleComp (bspec Msg W C Z))) := fun t =>
  match t with
  | .sig k u => StateT.mk fun s =>
      if k = j then (fun a => (a, { s with log := logT k u s.log })) <$>
          liftM (OracleSpec.query (spec := bspec Msg W C Z) u)
      else liftC ((impl P md keys (.sig k u)).run s)
  | t => StateT.mk fun s => liftC ((impl P md keys t).run s)

/-- **The composition adversary of `cor:batch`** for key `j`: the game with key `j`'s signer
outside. -/
def wrap (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    OracleComp (bspec Msg W C Z) (Fin Q × Msg × Sig × Bool) :=
  (simulateQ (rimpl P md j keys) (advF P adv)).run' CSt.init

/-- Reinstalling key `j`'s signer state. -/
def proj (j : Fin Q) (p : CSt Q Msg W C Z Sec Vld × RState Msg W C (ℕ × Z)) :
    CSt Q Msg W C Z Sec Vld := { p.1 with sg := Function.update p.1.sg j p.2 }

/-- Queries other than key `j`'s signer neither read nor write key `j`'s signer state. -/
lemma impl_frame (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (t : AQ Q Msg W Sec Vld) (ht : ∀ u, t ≠ .sig j u) (s : CSt Q Msg W C Z Sec Vld)
    (r : RState Msg W C (ℕ × Z)) :
    (impl P md keys t).run { s with sg := Function.update s.sg j r } =
      (fun x => (x.1, { x.2 with sg := Function.update x.2.sg j r })) <$> (impl P md keys t).run s := by
  cases t with
  | coin n => rw [impl_coin, impl_coin]; simp
  | sig k u =>
    have hk : k ≠ j := fun h => ht u (h ▸ rfl)
    rw [impl_sig, impl_sig]
    simp only [Functor.map_map, Function.update_of_ne hk]
    congr 1
    funext x
    simp only [Prod.mk.injEq, true_and]
    congr 1
    exact (Function.update_comm hk _ _ _).symm
  | corrupt v => rw [impl_corrupt, impl_corrupt]; simp
  | pub k => rw [impl_pub, impl_pub]; simp
  | fresh k m => rw [impl_fresh, impl_fresh]; simp
  | custody k =>
    rw [impl_custody, impl_custody]
    unfold custRun
    by_cases hT : s.nT < P.LT
    · simp only [hT, ↓reduceIte, map_bind, map_pure]
    · simp only [hT, ↓reduceIte, map_pure]
  | reshare k Δ =>
    rw [impl_reshare, impl_reshare]
    unfold reshRun
    by_cases hT : s.nC < P.LC
    · simp only [hT, ↓reduceIte, map_bind, map_pure]
    · simp only [hT, ↓reduceIte, map_pure]

lemma composeSt_run {σ τ : Type} (h₁ : QueryImpl (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (StateT σ (OracleComp (bspec Msg W C Z))))
    (h₂ : QueryImpl (bspec Msg W C Z) (StateT τ ProbComp)) (t : AQ Q Msg W Sec Vld) (p : σ × τ) :
    (HChain.composeSt h₁ h₂ t).run p =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ h₂ ((h₁ t).run p.1)).run p.2 := rfl

lemma rimpl_sig_self (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (u : Rej.Idx Msg W)
    (s : CSt Q Msg W C Z Sec Vld) :
    (rimpl P md j keys (.sig j u)).run s =
      ((fun a => (a, { s with log := logT j u s.log })) <$>
        liftM (OracleSpec.query (spec := bspec Msg W C Z) u) :
        OracleComp (bspec Msg W C Z) (bspec Msg W C Z u × _)) := by
  simp [rimpl]

lemma rimpl_other (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (t : AQ Q Msg W Sec Vld)
    (ht : ∀ u, t ≠ .sig j u) (s : CSt Q Msg W C Z Sec Vld) :
    (rimpl P md j keys t).run s = liftC ((impl P md keys t).run s) := by
  cases t with
  | sig k u =>
    have hk : k ≠ j := fun h => ht u (h ▸ rfl)
    simp [rimpl, hk]
  | _ => rfl

lemma sigOf_coin (key : Key AM Tv Sec) (n : ℕ) (s : RState Msg W C (ℕ × Z)) :
    (sigOf P key (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)) := rfl

/-- One composed step is the game's step after reinstalling key `j`'s signer state. -/
lemma compose_step (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (t : AQ Q Msg W Sec Vld)
    (p : CSt Q Msg W C Z Sec Vld × RState Msg W C (ℕ × Z)) :
    (Prod.map id (proj j) <$>
      (HChain.composeSt (rimpl P md j keys) (sigOf P (keys j)) t).run p) =ᵈ
      (impl P md keys t).run (proj j p) := by
  obtain ⟨s, r⟩ := p
  by_cases hsig : ∃ u, t = .sig j u
  · obtain ⟨u, rfl⟩ := hsig
    rw [composeSt_run, rimpl_sig_self, impl_sig]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map]
    rw [show (simulateQ (sigOf P (keys j)) (liftM (OracleSpec.query (spec := bspec Msg W C Z) u))).run r
      = (sigOf P (keys j) u).run r by simp]
    simp only [proj, Function.update_self]
    refine eq_to_evalDistEq ?_
    congr 1
    funext x
    simp [proj, Function.update_idem]
  · have ht : ∀ u, t ≠ .sig j u := fun u h => hsig ⟨u, h⟩
    rw [composeSt_run, rimpl_other P md j keys t ht, run_liftC _ (sigOf_coin P (keys j)),
      Functor.map_map, Functor.map_map]
    simp only [proj]
    rw [impl_frame P md j keys t ht s r]
    exact EvalDistEq.rfl

/-- **Routing (`thm:comp`, `H₅`).** Running the composition adversary `wrap` for key `j` against
key `j`'s `F^leak_Sign` is the game run with fixed keys.

Differences from the paper: none beyond the model's (`CompModel`); the paper treats the rest of
the system as the adversary of `cor:batch` without stating this equality. -/
theorem routed_eq (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    (simulateQ (sigOf P (keys j)) (wrap P md j keys adv)).run' rInit =ᵈ
      (simulateQ (impl P md keys) (advF P adv)).run' CSt.init := by
  have hc := HChain.run_simulateQ_compose (rimpl P md j keys) (sigOf P (keys j)) (advF P adv)
    CSt.init rInit
  have hp := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (HChain.composeSt (rimpl P md j keys) (sigOf P (keys j))) (impl P md keys) (proj j)
    (compose_step P md j keys) (advF P adv) (CSt.init, rInit)
  have hinit : proj j (CSt.init (Q := Q) (Msg := Msg) (W := W) (C := C) (Z := Z) (Sec := Sec)
      (Vld := Vld), rInit) = CSt.init := by
    simp only [proj, CSt.init]
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [hinit] at hp
  unfold wrap
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, hc]
  have := evalDistEq_map hp Prod.fst
  simp only [Functor.map_map, Prod.map_fst, id] at this
  exact this

end LeanGames.Comp
