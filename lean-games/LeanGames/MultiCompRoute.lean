import LeanGames.CompH6
import LeanGames.MultiMain

/-!
# `thm:comp`, hop `H₅` (signing) on one shared oracle, all keys at once

* `rimplAll P md keys`: the game's oracles with EVERY key's signer queries forwarded to the
  multi-key interface of `MultiBatch` (`sig k u ↦ sig k u`, logging launches), everything else run
  on the interface's coins; `wrapAll`: the composition adversary of `cor_batch_multi`.
* `routed_eq_all`: running `wrapAll` against the multi-key `F^leak_Sign` (`mreal`, the product of
  every key's `sigOf`) is the game.
* `wrapAll_hash`, `wrapAll_launch`: `wrapAll` makes at most `q_H + 1` hash queries and `A_all`
  launches when the adversary makes `q_H` hash queries and `A_all` launches over all keys.
* `hop_H5_shared`: replacing every key's signer by its `Sim_batch` at once changes `H₄'` by at most
  `ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`, from `MultiBatch.cor_batch_multi_six`.

The game state `CSt` keeps one `RState` per key (`sg`); `mreal` keeps the same: the oracle on
`((k, m), w)` with `cache k m w`, the counter per `(k, m)` and the pending batch per key. The
model's oracle is therefore already the shared oracle of `MultiBatch` in curried form, and no new
model is needed: `H₀ … H₄'` are the existing hops on `game P (mH n)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch LeanGames.MultiBatch

/-! ## Coins of the multi-key interface -/

section Coins
variable {K M W C Z : Type}

/-- The coins of the multi-key interface as a `ProbComp` handler. -/
def coinImplM : QueryImpl unifSpec (OracleComp (mspec K M W C Z)) := fun n =>
  liftM (OracleSpec.query (spec := mspec K M W C Z) (.coin n))

/-- A `ProbComp` run on the multi-key interface's coins. -/
def liftCM {α : Type} (pc : ProbComp α) : OracleComp (mspec K M W C Z) α :=
  simulateQ (coinImplM (K := K) (M := M) (W := W) (C := C) (Z := Z)) pc

/-- A handler with a uniform coin step runs `liftCM pc` as `pc`, keeping its state. -/
theorem run_liftCM {σ α : Type} (h : QueryImpl (mspec K M W C Z) (StateT σ ProbComp))
    (hcoin : ∀ n s, (h (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)))
    (pc : ProbComp α) (s : σ) :
    (simulateQ h (liftCM (K := K) (M := M) (W := W) (C := C) (Z := Z) pc)).run s =
      (fun a => (a, s)) <$> pc := by
  induction pc using OracleComp.inductionOn generalizing s with
  | pure a => simp [liftCM]
  | query_bind n k ih =>
    simp only [liftCM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind] at ih ⊢
    rw [show (simulateQ h (coinImplM (K := K) (M := M) (W := W) (C := C) (Z := Z) n)).run s =
      (h (.coin n)).run s by simp [coinImplM], hcoin, map_bind]
    simp only [bind_assoc, pure_bind, ih]
    rfl

lemma liftCM_bound {α : Type} (p' : MIdx K M W → Prop) [DecidablePred p']
    (hp : ∀ n, ¬ p' (.coin n)) (pc : ProbComp α) :
    (liftCM (K := K) (M := M) (W := W) (C := C) (Z := Z) pc).IsQueryBoundP p' 0 := by
  induction pc using OracleComp.inductionOn with
  | pure a => simp [liftCM]
  | query_bind n k ih =>
    simp only [liftCM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at ih ⊢
    show IsQueryBoundP ((liftM (OracleSpec.query (spec := mspec K M W C Z) (.coin n)) :
      OracleComp (mspec K M W C Z) (Fin (n + 1))) >>= fun u => liftCM (k u)) p' 0
    exact (isQueryBoundP_query_bind_iff (spec := mspec K M W C Z) p' (MIdx.coin n)
      (fun u => liftCM (k u)) 0).2 ⟨Or.inl (hp n), fun u => by simpa [hp n, liftCM] using ih u⟩

lemma composeSt_run_gen {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ τ : Type}
    (h₁ : QueryImpl spec (StateT σ (OracleComp spec'))) (h₂ : QueryImpl spec' (StateT τ ProbComp))
    (t : ι) (p : σ × τ) :
    (HChain.composeSt h₁ h₂ t).run p =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ h₂ ((h₁ t).run p.1)).run p.2 := rfl

end Coins

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-! ## The multi-key signers of the model -/

/-- Every key's batched `F^leak_Sign`, on the shared oracle (`MultiBatch.mrealImpl`). -/
def mreal (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (mspec (Fin Q) Msg W C Z) (StateT (Fin Q → RState Msg W C (ℕ × Z)) ProbComp) :=
  mrealImpl P.S P.κ (fun k => P.commit (keys k).1 (keys k).2) (fun k => P.wOf (keys k).1 (keys k).2)
    (fun k => P.respond (keys k).1 (keys k).2)

/-- Every key's `Sim_batch(A_k, t_k)`, on the shared oracle (`MultiBatch.msimImpl`). -/
def msim (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (mspec (Fin Q) Msg W C Z) (StateT (Fin Q → RState Msg W C (ℕ × Z)) ProbComp) :=
  msimImpl (M := Msg) P.S P.κ (fun k => P.simAtt (keys k).1) (fun k => P.simPoint (keys k).1)

lemma mreal_sig (keys : Fin Q → Key AM Tv Sec) (k : Fin Q) (u : Rej.Idx Msg W)
    (ms : Fin Q → RState Msg W C (ℕ × Z)) :
    (mreal P keys (.sig k u)).run ms =
      (fun r => (r.1, Function.update ms k r.2)) <$> (sigOf P (keys k) u).run (ms k) := rfl

lemma msim_sig (keys : Fin Q → Key AM Tv Sec) (k : Fin Q) (u : Rej.Idx Msg W)
    (ms : Fin Q → RState Msg W C (ℕ × Z)) :
    (msim P keys (.sig k u)).run ms =
      (fun r => (r.1, Function.update ms k r.2)) <$> (simOf P (keys k).1 u).run (ms k) := rfl

lemma mreal_coin (keys : Fin Q → Key AM Tv Sec) (n : ℕ) (ms : Fin Q → RState Msg W C (ℕ × Z)) :
    (mreal P keys (.coin n)).run ms = (do let i ← $ᵗ Fin (n + 1); pure (i, ms)) := rfl

lemma msim_coin (keys : Fin Q → Key AM Tv Sec) (n : ℕ) (ms : Fin Q → RState Msg W C (ℕ × Z)) :
    (msim P keys (.coin n)).run ms = (do let i ← $ᵗ Fin (n + 1); pure (i, ms)) := rfl

/-! ## The routed oracles -/

variable (md : Mode)

/-- The game's oracles with every key's signer queries forwarded to the multi-key interface
(logging launches), every other query run on the interface's coins. -/
def rimplAll (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (StateT (CSt Q Msg W C Z Sec Vld) (OracleComp (mspec (Fin Q) Msg W C Z))) := fun t =>
  match t with
  | .sig k u => StateT.mk fun s =>
      (fun a => (a, { s with log := logT k u s.log })) <$>
        liftM (OracleSpec.query (spec := mspec (Fin Q) Msg W C Z) (.sig k u))
  | t => StateT.mk fun s => liftCM ((impl P md keys t).run s)

/-- **The composition adversary of `cor_batch_multi`**: the game with every key's signer outside. -/
def wrapAll (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    OracleComp (mspec (Fin Q) Msg W C Z) (Fin Q × Msg × Sig × Bool) :=
  (simulateQ (rimplAll P md keys) (advF P adv)).run' CSt.init

/-- Installing the signers' state. -/
def projAll (p : CSt Q Msg W C Z Sec Vld × (Fin Q → RState Msg W C (ℕ × Z))) :
    CSt Q Msg W C Z Sec Vld := { p.1 with sg := p.2 }

/-- Queries other than signer queries neither read nor write the signers' state. -/
lemma impl_frame_all (keys : Fin Q → Key AM Tv Sec)
    (t : AQ Q Msg W Sec Vld) (ht : ∀ k u, t ≠ .sig k u) (s : CSt Q Msg W C Z Sec Vld)
    (r : Fin Q → RState Msg W C (ℕ × Z)) :
    (impl P md keys t).run { s with sg := r } =
      (fun x => (x.1, { x.2 with sg := r })) <$> (impl P md keys t).run s := by
  cases t with
  | coin n => rw [impl_coin, impl_coin]; simp
  | sig k u => exact absurd rfl (ht k u)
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

lemma rimplAll_sig (keys : Fin Q → Key AM Tv Sec) (k : Fin Q) (u : Rej.Idx Msg W)
    (s : CSt Q Msg W C Z Sec Vld) :
    (rimplAll P md keys (.sig k u)).run s =
      ((fun a => (a, { s with log := logT k u s.log })) <$>
        liftM (OracleSpec.query (spec := mspec (Fin Q) Msg W C Z) (.sig k u)) :
        OracleComp (mspec (Fin Q) Msg W C Z) (bspec Msg W C Z u × _)) := rfl

lemma rimplAll_other (keys : Fin Q → Key AM Tv Sec) (t : AQ Q Msg W Sec Vld)
    (ht : ∀ k u, t ≠ .sig k u) (s : CSt Q Msg W C Z Sec Vld) :
    (rimplAll P md keys t).run s = liftCM ((impl P md keys t).run s) := by
  cases t with
  | sig k u => exact absurd rfl (ht k u)
  | _ => rfl

/-- One composed step is the game's step after installing the signers' state. -/
lemma compose_step_all (keys : Fin Q → Key AM Tv Sec) (t : AQ Q Msg W Sec Vld)
    (p : CSt Q Msg W C Z Sec Vld × (Fin Q → RState Msg W C (ℕ × Z))) :
    (Prod.map id projAll <$>
      (HChain.composeSt (rimplAll P md keys) (mreal P keys) t).run p) =ᵈ
      (impl P md keys t).run (projAll p) := by
  obtain ⟨s, ms⟩ := p
  by_cases hsig : ∃ k u, t = .sig k u
  · obtain ⟨k, u, rfl⟩ := hsig
    rw [composeSt_run_gen, rimplAll_sig, impl_sig]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map]
    rw [show (simulateQ (mreal P keys)
        (liftM (OracleSpec.query (spec := mspec (Fin Q) Msg W C Z) (.sig k u)))).run ms
      = (mreal P keys (.sig k u)).run ms by simp, mreal_sig, Functor.map_map]
    exact EvalDistEq.rfl
  · have ht : ∀ k u, t ≠ .sig k u := fun k u h => hsig ⟨k, u, h⟩
    rw [composeSt_run_gen, rimplAll_other P md keys t ht, run_liftCM _ (mreal_coin P keys),
      Functor.map_map, Functor.map_map]
    simp only [projAll]
    rw [impl_frame_all P md keys t ht s ms]
    exact EvalDistEq.rfl

/-- **Routing all keys (`thm:comp`, `H₅`).** Running the composition adversary `wrapAll` against
every key's `F^leak_Sign` on the shared oracle is the game run with fixed keys.

Differences from the paper: none beyond the model's (`CompModel`). -/
theorem routed_eq_all (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    (simulateQ (mreal P keys) (wrapAll P md keys adv)).run' mInit =ᵈ
      (simulateQ (impl P md keys) (advF P adv)).run' CSt.init := by
  have hc := HChain.run_simulateQ_compose (rimplAll P md keys) (mreal P keys) (advF P adv)
    CSt.init mInit
  have hp := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (HChain.composeSt (rimplAll P md keys) (mreal P keys)) (impl P md keys) projAll
    (compose_step_all P md keys) (advF P adv) (CSt.init, mInit)
  have hinit : projAll (CSt.init (Q := Q) (Msg := Msg) (W := W) (C := C) (Z := Z) (Sec := Sec)
      (Vld := Vld), mInit) = CSt.init := rfl
  rw [hinit] at hp
  unfold wrapAll
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, hc]
  have := evalDistEq_map hp Prod.fst
  simp only [Functor.map_map, Prod.map_fst, id] at this
  exact this

/-! ## Query bounds -/

/-- Hash queries on any key. -/
def AQ.isHashAny : AQ Q Msg W Sec Vld → Prop
  | .sig _ (.hash _ _) => True
  | _ => False

/-- Launches on any key. -/
def AQ.isLaunchAny : AQ Q Msg W Sec Vld → Prop
  | .sig _ (.launch _) => True
  | _ => False

instance : DecidablePred (AQ.isHashAny (Q := Q) (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld)) :=
  fun t => by
    rcases t with _ | ⟨k, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ <;> simp only [AQ.isHashAny] <;>
      infer_instance

instance : DecidablePred (AQ.isLaunchAny (Q := Q) (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld)) :=
  fun t => by
    rcases t with _ | ⟨k, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ <;> simp only [AQ.isLaunchAny] <;>
      infer_instance

lemma rimplAll_step (keys : Fin Q → Key AM Tv Sec)
    (p : AQ Q Msg W Sec Vld → Prop) [DecidablePred p] (p' : MIdx (Fin Q) Msg W → Prop)
    [DecidablePred p'] (hp' : ∀ n, ¬ p' (.coin n)) (hpp : ∀ k u, p (.sig k u) ↔ p' (.sig k u))
    (t : AQ Q Msg W Sec Vld) (s : CSt Q Msg W C Z Sec Vld) :
    ((rimplAll P md keys t).run s).IsQueryBoundP p' (if p t then 1 else 0) := by
  by_cases ht : ∃ k u, t = .sig k u
  · obtain ⟨k, u, rfl⟩ := ht
    rw [rimplAll_sig, map_eq_bind_pure_comp]
    refine (isQueryBoundP_bind (n := if p' (.sig k u) then 1 else 0) (m := 0) ?_
      fun _ _ => by simp).mono (by simp [hpp k u])
    rw [isQueryBoundP_query_iff]; intro h; simp [h]
  · rw [rimplAll_other P md keys t fun k u h => ht ⟨k, u, h⟩]
    exact (liftCM_bound p' hp' _).mono (Nat.zero_le _)

lemma advF_bound_launchAny
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {n : ℕ}
    (hn : adv.IsQueryBoundP AQ.isLaunchAny n) :
    (advF P adv).IsQueryBoundP AQ.isLaunchAny n := by
  unfold advF
  refine (isQueryBoundP_bind (m := 0) hn fun r _ => ?_).mono (by omega)
  simp only [aq]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [AQ.isLaunchAny]), fun pk => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [AQ.isLaunchAny]), fun fr => ?_⟩
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2
    ⟨Or.inl (by simp [AQ.isLaunchAny]), fun c => by simp⟩

/-- The composition adversary's hash queries, over all keys. -/
theorem wrapAll_hash (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {q : ℕ}
    (hq : adv.IsQueryBoundP AQ.isHashAny q) :
    (wrapAll P md keys adv).IsQueryBoundP MIdx.isHash (q + 1) := by
  unfold wrapAll
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (m := 0) (run_isQueryBoundP _ AQ.isHashAny MIdx.isHash
    (rimplAll_step P md keys _ MIdx.isHash (fun n h => h) (fun k u => by
      cases u <;> simp [AQ.isHashAny, MIdx.isHash])) _
    (advF_bound P _ adv hq (fun k h => h) (fun k m h => h)) _) fun _ _ => by simp).mono le_rfl

/-- The composition adversary's launches, over all keys. -/
theorem wrapAll_launch (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {A : ℕ}
    (hA : adv.IsQueryBoundP AQ.isLaunchAny A) :
    (wrapAll P md keys adv).IsQueryBoundP MIdx.isLaunch A := by
  unfold wrapAll
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (m := 0) (run_isQueryBoundP _ AQ.isLaunchAny MIdx.isLaunch
    (rimplAll_step P md keys _ MIdx.isLaunch (fun n h => h) (fun k u => by
      cases u <;> simp [AQ.isLaunchAny, MIdx.isLaunch])) _
    (advF_bound_launchAny P adv hA) _) fun _ _ => by simp).mono le_rfl

/-! ## `H₅` on the shared oracle -/

/-- `H₄'` with every key's signer routed to the multi-key interface and run by `F^leak_Sign`. -/
def G5realAll
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp (Fin Q × Msg × Sig × Bool) := do
  let keys ← sampleFun (kgen P) Q
  (simulateQ (mreal P keys) (wrapAll P (mH 5) keys adv)).run' mInit

/-- **`H₅` (shared oracle)**: every key's signer replaced by its `Sim_batch(A_k, t_k)` at once. -/
def G5simAll
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp (Fin Q × Msg × Sig × Bool) := do
  let keys ← sampleFun (kgen P) Q
  (simulateQ (msim P keys) (wrapAll P (mH 5) keys adv)).run' mInit

/-- The routed game is `H₄'`. -/
theorem G5realAll_eq
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    G5realAll P adv =ᵈ game P (mH 5) adv := by
  rw [game_eq]
  exact EvalDistEq.bind_right _ fun keys => routed_eq_all P (mH 5) keys adv

/-- **`H₅` (signing), `thm:comp`, on one shared oracle.** Replacing every key's batched
`F^leak_Sign` by its `Sim_batch(A_k, t_k)` at once (`MultiBatch.cor_batch_multi_six`), the random
oracle shared by all keys, the adversary, the signers and the forgery check, changes `H₄'` by at
most `ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`, when the adversary makes at most `q_H` hash
queries and `A_all` launches in total over all keys, split among the keys adaptively (the `+1` is
the forgery check's query).

Hypotheses (those of `cor_batch_multi_six`, for every key in the support of `kgen`): `hent`
(`lem:minent`), `hp₀`, `hp3`, `hshift` (`thm:rej`).

Differences from the paper:
* `A_all` bounds the adversary's launch queries (refused ones included), each charging `S`
  attempts, not `κ_max Q_S`; counters are per `(key, μ)`, not per `(committee, μ)`;
* the oracle is on `((k, m), w)`: the key-binding of `μ = H(tr ‖ M)` is idealized as domain
  separation (as in `CompModel`). -/
theorem hop_H5_shared [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    {ε p₀ : ℝ≥0∞} {qH Aall : ℕ}
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall) :
    tv (G5realAll P adv) (G5simAll P adv) ≤
      6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε := by
  let _ : MeasurableSpace (Fin Q × Msg × Sig × Bool) := ⊤
  show measureETVDist _ _ ≤ _
  unfold G5realAll G5simAll
  refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
  calc ∑' keys, Pr{let z ← sampleFun (kgen P) Q}[z = keys] * measureETVDist
          ((simulateQ (mreal P keys) (wrapAll P (mH 5) keys adv)).run' mInit)
          ((simulateQ (msim P keys) (wrapAll P (mH 5) keys adv)).run' mInit)
      ≤ ∑' keys, Pr{let z ← sampleFun (kgen P) Q}[z = keys] *
          (6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε) := by
        refine tsum_le_tsum fun keys => ?_
        by_cases hk : keys ∈ support (sampleFun (kgen P) Q)
        · have hkey := fun k => mem_support_sampleFun _ Q keys hk k
          exact mul_le_mul' le_rfl (cor_batch_multi_six P.S P.κ _ _ _ _ _
            (fun k => hent _ (hkey k)) (fun k => hp₀ _ (hkey k)) hp3
            (fun k => hshift _ (hkey k)) _ (wrapAll_hash P (mH 5) keys adv hq)
            (wrapAll_launch P (mH 5) keys adv hA))
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = keys) => hk (e ▸ hz),
            zero_mul, zero_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

end LeanGames.Comp
