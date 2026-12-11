import LeanGames.HselMPC
import LeanGames.MPCShared
import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# `cor:depth0` and `thm:minority`(c) in the real-protocol world with a shared key

Premise (a): `π_Sign` and `π_share` realize `F^leak_Sign` and the sharing in the
`F_Key^(R_key)`-hybrid model (`MPC.Layer`, `MPC.Close.over` in `MPCShared`), and
`ε_MPC = ε^Key + ε^Sign + ε_share`.

* `FH`: the joint ideal functionality (`F_Key^(R_key)` + `F^leak_Sign` + custody) as one world with
  one state: a lazy key vector, the hybrid's state, and an honest check interface (`ckSpec`).
* `FH_lazy`, `FH_fixed`, `FH_run`: the lazy key state is the time-0 draw.
* `simLayer`, `envOf`, `simAdv`: a simulator attached to `FH`; the forgery environment (adversary,
  then the system's check); the hybrid adversary (adversary followed by the simulator).
* `ideal_eq_gameH`: the joint ideal world, on the forgery environment, is `gameH` against
  `simAdv S Adv` (equality in distribution of the check bit and the forgery bit), for every
  simulator. This is the former `hideal`, now proved.
* `real_le_gameH`, `cor_depth0_full'`, `minority_c_full'`: the bounds with the forgery event the
  system's own check, `ε_MPC` and `hsel` derived; the realizations (premise (a)) and the paper's
  premises are the hypotheses. The simulator's query budgets on `Adv` are part of `hSign`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Hsel

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Red LeanGames.MPC

/-! ### Generic tools -/

/-- Handlers that agree in distribution on every query agree in distribution on every program. -/
theorem sim_congr {ι σ α : Type} {spec : OracleSpec ι} (h₁ h₂ : QueryImpl spec (StateT σ ProbComp))
    (h : ∀ q s, (h₁ q).run s =ᵈ (h₂ q).run s) (oa : OracleComp spec α) :
    ∀ s, (simulateQ h₁ oa).run s =ᵈ (simulateQ h₂ oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s; exact EvalDistEq.rfl
  | query_bind q k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact (EvalDistEq.bind_left (h q s) _).trans (EvalDistEq.bind_right _ fun r => ih r.1 r.2)

/-- Two nested `StateT` simulations as one, on the joint state. -/
def combOf {ι₁ ι₂ σ τ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (red : QueryImpl spec₁ (StateT σ (OracleComp spec₂))) (impl : QueryImpl spec₂ (StateT τ ProbComp)) :
    QueryImpl spec₁ (StateT (τ × σ) ProbComp) := fun q =>
  StateT.mk fun p => (fun r => (r.1.1, (r.2, r.1.2))) <$> (simulateQ impl ((red q).run p.2)).run p.1

theorem combOf_run {ι₁ ι₂ σ τ α : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (red : QueryImpl spec₁ (StateT σ (OracleComp spec₂))) (impl : QueryImpl spec₂ (StateT τ ProbComp))
    (oa : OracleComp spec₁ α) (s : σ) (c : τ) :
    (simulateQ impl ((simulateQ red oa).run s)).run c =
      (fun r : α × τ × σ => ((r.1, r.2.2), r.2.1)) <$> (simulateQ (combOf red impl) oa).run (c, s) :=
  MPC.simulateQ_compose_swap red impl (combOf red impl) (fun q s c => by
    change _ = _ <$> ((fun r => (r.1.1, (r.2, r.1.2))) <$> (simulateQ impl ((red q).run s)).run c)
    rw [Functor.map_map]
    exact (id_map _).symm) oa s c

/-- A coin of `unifSpec` is a uniform sample. -/
theorem coin_eq_unif (n : ℕ) :
    (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) =ᵈ ($ᵗ Fin (n + 1)) := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]
  intro x
  have h1 : Pr{let y ← ProbComp.uniformFin n}[y = x] = (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [ProbComp.prEvent_uniformFin]
    rw [Finset.filter_eq' Finset.univ x]
    simp [div_eq_mul_inv]
  have h2 := SampleableType.prEvent_uniformSample_eq_singleton x
  rw [Fintype.card_fin] at h2
  push_cast at h2
  exact h1.trans h2.symm

/-! ### The joint ideal functionality: `F_Key^(R_key)`, `F_Sign^leak`, custody, with a check -/

/-- The honest check interface: the claim `(a, m, σ)`, answered by whether it is a forgery under an
installed run. -/
abbrev ckSpec (Q : ℕ) (Msg Sig : Type) : OracleSpec (Fin Q × Msg × Sig) := fun _ => Bool

/-- The joint functionality's interface: the check (honest) and the hybrid's oracles (adversary). -/
abbrev fspec (Q : ℕ) (Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig : Type) :=
  ckSpec Q Msg Sig + hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

variable (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (md : Mode) (bad : AM → Bool)

/-- The keys: the stored vector, or a fresh draw of all `Q` runs' keys (the lazy key state). -/
def fetch (o : Option (Fin Q → Key AM Tv Sec)) : ProbComp (Fin Q → Key AM Tv Sec) :=
  match o with
  | some k => pure k
  | none => sampleFun (kgen P) Q

/-- The functionality's oracles with fixed keys: the check, and `implH`. -/
def hK (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig)
      (StateT (CSt Q Msg W C Z Sec Vld × HSt Q) ProbComp)
  | .inl r => StateT.mk fun s => (fun ok => (s.2.installed r.1 && ok, s)) <$> checkH P keys r s.1
  | .inr q => implH P md bad keys q

/-- The joint functionality's state: the lazy key vector and the hybrid's state. -/
abbrev FHσ (Q : ℕ) (Msg W C Z AM Tv Sec Vld : Type) :=
  Option (Fin Q → Key AM Tv Sec) × (CSt Q Msg W C Z Sec Vld × HSt Q)

/-- The joint functionality's handler: fetch (or draw) the keys, then `hK`. -/
def FHh : QueryImpl (fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig)
    (StateT (FHσ Q Msg W C Z AM Tv Sec Vld) ProbComp) := fun q =>
  StateT.mk fun st => do
    let keys ← fetch P st.1
    (fun r => (r.1, (some keys, r.2))) <$> (hK P md bad keys q).run st.2

/-- **The joint ideal functionality** `F_Key^(R_key)` + `F^leak_Sign` + custody, one world with one
state: the key vector (lazy: drawn at the first query, then stored) and the hybrid's state. -/
def FH : MPC.World (fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig) where
  σ := FHσ Q Msg W C Z AM Tv Sec Vld
  init := (none, (CSt.init, HSt.init))
  h := FHh P md bad

/-- A coin query of a handler with coins. -/
theorem addC_inl {ι σ : Type} {spec : OracleSpec ι} (h : QueryImpl spec (StateT σ ProbComp))
    (n : ℕ) (s : σ) :
    ((coins σ + h) (.inl n)).run s =
      (fun x => (x, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) :=
  coins_run σ n s

/-- A non-coin query of a handler with coins. -/
theorem addC_inr {ι σ : Type} {spec : OracleSpec ι} (h : QueryImpl spec (StateT σ ProbComp))
    (q : ι) (s : σ) : ((coins σ + h) (.inr q)).run s = (h q).run s := rfl

/-- One step of a simulation in `StateT`. -/
theorem sim_step {ι σ α : Type} {spec : OracleSpec ι} (h : QueryImpl spec (StateT σ ProbComp))
    (q : ι) (k : spec.Range q → OracleComp spec α) (s : σ) :
    (simulateQ h (liftM (spec.query q) >>= k)).run s =
      (h q).run s >>= fun r => (simulateQ h (k r.1)).run r.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- With the keys stored, the functionality is `hK` with those keys. -/
theorem FH_fixed {α : Type} (oa : OracleComp (unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig) α)
    (keys : Fin Q → Key AM Tv Sec) :
    ∀ s, (simulateQ (coins (FHσ Q Msg W C Z AM Tv Sec Vld) + FHh (Q := Q) P md bad) oa).run
        (some keys, s) =
      (fun r => (r.1, (some keys, r.2))) <$>
        (simulateQ (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys) oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s; rfl
  | query_bind q k ih =>
    intro s
    simp only [sim_step]
    rcases q with n | q
    · rw [addC_inl, addC_inl, bind_map_left, bind_map_left, map_bind]
      exact bind_congr fun x => ih x s
    · rw [addC_inr, addC_inr, map_bind]
      simp only [FHh, fetch, StateT.run_mk, pure_bind, bind_map_left]
      exact bind_congr fun r => ih r.1 r.2

/-- **The lazy key state is the time-0 draw.** Run from no stored key, the functionality's output is
distributed as drawing all keys first (`sampleFun (kgen P) Q`) and running with them stored. -/
theorem FH_lazy {α : Type} (oa : OracleComp (unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig) α) :
    ∀ s, Prod.fst <$> (simulateQ (coins (FHσ Q Msg W C Z AM Tv Sec Vld) + FHh (Q := Q) P md bad) oa).run
        (none, s) =ᵈ
      (sampleFun (kgen P) Q >>= fun keys => Prod.fst <$>
        (simulateQ (coins (FHσ Q Msg W C Z AM Tv Sec Vld) + FHh (Q := Q) P md bad) oa).run
          (some keys, s)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact (EvalDistEq.bind_const _ _).symm
  | query_bind q k ih =>
    intro s
    simp only [sim_step, map_bind]
    rcases q with n | q
    · simp only [addC_inl, bind_map_left]
      refine (EvalDistEq.bind_right _ fun x => ih x s).trans ?_
      exact EvalDistEq.bind_bind_swap _ _ _
    · simp only [addC_inr, FHh, fetch, StateT.run_mk, pure_bind, bind_map_left, bind_assoc]
      exact EvalDistEq.rfl

/-- The functionality run against an environment: keys drawn at time 0, then `hK`. -/
theorem FH_run {α : Type} (Z' : OracleComp (unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig) α) :
    (FH (Q := Q) P md bad).run Z' =ᵈ (sampleFun (kgen P) Q >>= fun keys => Prod.fst <$>
      (simulateQ (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys) Z').run
        (CSt.init, HSt.init)) := by
  change Prod.fst <$> (simulateQ (coins (FHσ Q Msg W C Z AM Tv Sec Vld) + FHh (Q := Q) P md bad) Z').run
    (none, (CSt.init, HSt.init)) =ᵈ _
  refine (FH_lazy P md bad Z' _).trans (EvalDistEq.bind_right _ fun keys => ?_)
  rw [FH_fixed, Functor.map_map]

/-! ### The simulator, the environment and the hybrid adversary -/

section Sim

variable {ιA : Type} {A : OracleSpec ιA}

/-- The simulator's functionality queries, inside the joint functionality's interface. -/
def embB : QueryImpl (unifSpec + hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
    (OracleComp (unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig))
  | .inl n => liftM ((unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig).query (.inl n))
  | .inr b => liftM ((unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig).query (.inr (.inr b)))

/-- The ideal world's layer: honest check queries go to the functionality, adversary queries to
the simulator `S`, whose functionality queries go to the functionality's adversary interface. -/
abbrev simLayer (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)) :
    MPC.Layer (ckSpec Q Msg Sig + A) (fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig) where
  τ := S.τ
  init := S.init
  h
    | .inl r => StateT.mk fun t => (fun b => (b, t)) <$>
        (liftM ((unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig).query (.inr (.inl r))) :
          OracleComp _ Bool)
    | .inr a => StateT.mk fun t => simulateQ (embB (Sig := Sig)) ((S.h a).run t)

/-- The adversary's queries, inside the system's interface. -/
def embA : QueryImpl (unifSpec + A) (OracleComp (unifSpec + (ckSpec Q Msg Sig + A)))
  | .inl n => liftM ((unifSpec + (ckSpec Q Msg Sig + A)).query (.inl n))
  | .inr a => liftM ((unifSpec + (ckSpec Q Msg Sig + A)).query (.inr (.inr a)))

/-- **The forgery environment**: the adversary `Adv`, then the system's own check of its claim. -/
def envOf (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig)) :
    OracleComp (unifSpec + (ckSpec Q Msg Sig + A)) Bool :=
  simulateQ (embA (Q := Q) (Msg := Msg) (Sig := Sig)) Adv >>= fun r =>
    liftM ((unifSpec + (ckSpec Q Msg Sig + A)).query (.inr (.inl r)))

/-- The simulator's queries as hybrid-adversary queries (coins become `coin`). -/
def trB : QueryImpl (unifSpec + hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
    (OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn))
  | .inl n => liftM ((hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn).query (.coin n))
  | .inr b => liftM ((hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn).query b)

/-- The adversary with the simulator inlined, as a hybrid adversary. -/
def hostH (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)) :
    QueryImpl (unifSpec + A) (StateT S.τ (OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)))
  | .inl n => StateT.mk fun t => (fun x => (x, t)) <$>
      (liftM ((hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn).query (.coin n)) : OracleComp _ (Fin (n + 1)))
  | .inr a => StateT.mk fun t => simulateQ trB ((S.h a).run t)

/-- **The hybrid adversary of the ideal world**: the real adversary followed by the simulator. -/
def simAdv (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn))
    (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig)) :
    OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig) :=
  Prod.fst <$> (simulateQ (hostH S) Adv).run S.init

end Sim

section Ident

variable {ιA : Type} {A : OracleSpec ιA}

theorem plug_env (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn))
    (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig)) :
    MPC.plugLayer (simLayer (Sig := Sig) S) (envOf Adv) =
      (simulateQ (MPC.hostLayer (simLayer (Sig := Sig) S) ∘ₛ embA (Q := Q) (Msg := Msg) (Sig := Sig)) Adv).run S.init >>=
        fun p => (liftM ((unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig).query
          (.inr (.inl p.1))) : OracleComp _ Bool) := by
  unfold MPC.plugLayer envOf
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_compose, map_bind]
  refine bind_congr fun p => ?_
  change (fun x => x.1) <$> ((MPC.hostLayer (simLayer (Sig := Sig) S)) (.inr (.inl p.1))).run p.2 = _
  simp [MPC.hostLayer, simLayer]

/-- The simulator's queries, answered by the functionality with fixed keys or by the hybrid's
oracles: the same in distribution (a coin is a uniform sample; the rest is `implH`). -/
theorem embB_trB (keys : Fin Q → Key AM Tv Sec) {β : Type}
    (X : OracleComp (unifSpec + hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) β) (c : CSt Q Msg W C Z Sec Vld × HSt Q) :
    (simulateQ (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys)
        (simulateQ (embB (Sig := Sig)) X)).run c =ᵈ
      (simulateQ (implH P md bad keys) (simulateQ trB X)).run c := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine sim_congr _ _ (fun q c => ?_) X c
  rcases q with n | b
  · change ((coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys) (.inl n)).run c =ᵈ
      (implH P md bad keys (.coin n)).run c
    rw [addC_inl]
    simp only [implH, StateT.run_mk, bind_pure_comp]
    exact (coin_eq_unif n).map _
  · exact EvalDistEq.rfl

/-- One query of the adversary, in the ideal world with fixed keys and in the hybrid: the same in
distribution. -/
theorem comb_pt (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn))
    (keys : Fin Q → Key AM Tv Sec) (q : (unifSpec + A).Domain)
    (p : (CSt Q Msg W C Z Sec Vld × HSt Q) × S.τ) :
    ((combOf (MPC.hostLayer (simLayer (Sig := Sig) S) ∘ₛ embA (Q := Q) (Msg := Msg) (Sig := Sig))
        (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys)) q).run p =ᵈ
      ((combOf (hostH S) (implH P md bad keys)) q).run p := by
  refine EvalDistEq.map ?_ _
  rcases q with n | a
  · change (simulateQ (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys)
        ((MPC.hostLayer (simLayer (Sig := Sig) S) (.inl n)).run p.2)).run p.1 =ᵈ
      (simulateQ (implH P md bad keys) ((hostH S (.inl n)).run p.2)).run p.1
    have hL : (MPC.hostLayer (simLayer (Sig := Sig) S) (.inl n)).run p.2 =
        (fun x => (x, p.2)) <$> (liftM ((unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig).query
          (.inl n)) : OracleComp _ (Fin (n + 1))) := rfl
    have hR : (hostH S (.inl n)).run p.2 =
        (fun x => (x, p.2)) <$> (liftM ((hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn).query
          (.coin n)) : OracleComp _ (Fin (n + 1))) := rfl
    rw [hL, hR]
    change (simulateQ (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys)
        ((fun x : Fin (n + 1) => (x, p.2)) <$>
          (liftM ((unifSpec + fspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn Sig).query (.inl n)) :
            OracleComp _ (Fin (n + 1))))).run p.1 =ᵈ
      (simulateQ (implH P md bad keys) ((fun x : Fin (n + 1) => (x, p.2)) <$>
          (liftM ((hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn).query (.coin n)) :
            OracleComp _ (Fin (n + 1))))).run p.1
    rw [simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map,
      simulateQ_spec_query, simulateQ_spec_query, addC_inl]
    simp only [implH, StateT.run_mk, bind_pure_comp, Functor.map_map]
    exact (coin_eq_unif n).map _
  · have e : (MPC.hostLayer (simLayer (Sig := Sig) S) ∘ₛ embA (Q := Q) (Msg := Msg) (Sig := Sig))
        (.inr a) = MPC.hostLayer (simLayer (Sig := Sig) S) (.inr (.inr a)) := by
      rw [QueryImpl.apply_compose]
      exact simulateQ_spec_query _ _
    change (simulateQ (coins (CSt Q Msg W C Z Sec Vld × HSt Q) + hK P md bad keys)
        (((MPC.hostLayer (simLayer (Sig := Sig) S) ∘ₛ embA (Q := Q) (Msg := Msg) (Sig := Sig))
          (.inr a)).run p.2)).run p.1 =ᵈ
      (simulateQ (implH P md bad keys) ((hostH S (.inr a)).run p.2)).run p.1
    rw [e]
    exact embB_trB P md bad keys _ p.1

/-- **The joint ideal world is the selective-abort hybrid.** For every simulator `S` and adversary
`Adv`, the forgery environment (the adversary, then the system's check) run in the joint ideal
world (`FH` with `S` attached) outputs the check bit distributed as the forgery bit of `gameH`
against the hybrid adversary `simAdv S Adv`. Lazy keys (`FH_lazy`), coins as uniform samples
(`coin_eq_unif`), and the simulator inlined (`combOf_run`, `comb_pt`). -/
theorem ideal_eq_gameH (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn))
    (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig)) :
    ((simLayer (Sig := Sig) S).over (FH (Q := Q) P md bad)).run (envOf Adv) =ᵈ
      (fun z => z.2.2.2) <$> gameH P md bad (simAdv S Adv) := by
  rw [MPC.run_over_plug]
  refine (FH_run P md bad _).trans ?_
  rw [gameH_eq_bind, map_bind]
  refine EvalDistEq.bind_right _ fun keys => ?_
  rw [plug_env, simulateQ_bind, StateT.run_bind, combOf_run]
  unfold gameHK simAdv
  rw [simulateQ_map, StateT.run_map, combOf_run]
  simp only [map_bind, bind_map_left, Functor.map_map]
  refine (sim_congr _ _ (comb_pt P md bad S keys) Adv _).bind fun a => ?_
  rw [simulateQ_spec_query, addC_inr]
  simp [hK, map_eq_bind_pure_comp]

end Ident

end LeanGames.Hsel

/-! ### `cor:depth0` and `thm:minority`(c) with the forgery event the system's own check -/

namespace LeanGames.Hsel

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Red LeanGames.MPC

section Depth0'

variable {ιIK ιAK ιBK ιA : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK} {A : OracleSpec ιA}
variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- The three hops of premise (a): `π_Key` replaced under the layer (`Close.over`), then the
hybrid-model realizations of `F^leak_Sign` and of the sharing, landing in the joint ideal world,
which is `gameH` (`ideal_eq_gameH`). -/
theorem real_le_gameH {Party : Type} (t : ℕ) (Cr : Finset Party) (hCr : Cr.card ≤ t)
    (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (md : Mode) (bad : AM → Bool)
    (AdmK : Finset Party → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS AdmSh : Finset Party → OracleComp (unifSpec + (ckSpec Q Msg Sig + A)) Bool → Prop)
    (πK : Finset Party → MPC.World (IK + AK)) (FK : Finset Party → MPC.World (IK + BK))
    (ρ : Finset Party → MPC.Layer (ckSpec Q Msg Sig + A) (IK + AK)) (εKey εSign εshare : ℝ≥0∞)
    (hKey : MPC.StaticRealizes t AdmK εKey πK FK)
    (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig))
    (hAK : AdmK Cr (MPC.plugLayer (ρ Cr) (MPC.distinguisher (· = true) (envOf Adv))))
    (hAS : AdmS Cr (MPC.distinguisher (· = true) (envOf Adv)))
    (hASh : AdmSh Cr (MPC.distinguisher (· = true) (envOf Adv)))
    (prop : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig) → Prop)
    (hSign : ∀ SK : MPC.Sim AK BK, ∃ (Wmid : MPC.World (ckSpec Q Msg Sig + A))
        (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)),
      MPC.Close (AdmS Cr) εSign ((ρ Cr).over (MPC.ideal (FK Cr) SK)) Wmid ∧
      MPC.Close (AdmSh Cr) εshare Wmid ((simLayer (Sig := Sig) S).over (FH (Q := Q) P md bad)) ∧
      prop (simAdv S Adv)) :
    ∃ advH, prop advH ∧
      Pr{let z ← ((ρ Cr).over (πK Cr)).run (envOf Adv)}[z = true] ≤
        Pr{let z ← gameH P md bad advH}[forged z] + (εKey + εSign + εshare) := by
  obtain ⟨SK, hK⟩ := hKey Cr hCr
  obtain ⟨Wmid, S, h1, h2, hp⟩ := hSign SK
  refine ⟨simAdv S Adv, hp, ?_⟩
  have e0 := (MPC.Close.over (Adm' := (· = MPC.distinguisher (· = true) (envOf Adv))) (ρ Cr) hK
    (by rintro Z rfl; exact hAK)).prEvent_le (envOf Adv) (· = true) rfl
  have e1 := h1.prEvent_le (envOf Adv) (· = true) hAS
  have e2 := h2.prEvent_le (envOf Adv) (· = true) hASh
  have e3 : Pr{let z ← ((simLayer (Sig := Sig) S).over (FH (Q := Q) P md bad)).run (envOf Adv)}[z = true] =
      Pr{let z ← gameH P md bad (simAdv S Adv)}[forged z] := by
    rw [(ideal_eq_gameH P md bad S Adv).prEvent_eq (· = true), prEvent_map]
    rfl
  refine e0.trans ((add_le_add (e1.trans (add_le_add e2 le_rfl)) le_rfl).trans (le_of_eq ?_))
  rw [e3]; ring

/-- **`cor:depth0` (paper.tex) with `hsel`, `ε_MPC` and the hybrid identification all derived.**
Static corruption of `Cr`, `|Cr| ≤ t`. The real joint system is the signing-and-sharing layer
`ρ Cr` over the key-setup protocol `πK Cr` (one stored key); the adversary `Adv` claims
`(a, m, σ)` and the system's own check decides whether it is a forgery. Then
`Pr[forgery] ≤ (ε^Key_MPC + ε^Sign_MPC + ε_share) + 6 (S A_all)(q_H + 1 + S A_all) ε + Q_K W_adm (1+n_rec) R_key · Adv`.

Derived: `ε_MPC` as the sum (`Close.over` and the hybrid-model hops), the joint ideal world as
the selective-abort hybrid (`ideal_eq_gameH`: lazy keys `FH_lazy`, check interface, simulator
inlined), the selective-abort-to-slot step (`hsel_le`, budgets `selAdv_*`), then `Red.cor_depth0`.

Named hypotheses:
* `hKey`: `π_Key` realizes `F_Key^(R_key)` for every static corrupt set of at most `t` (cited);
* `hSign` (premise (a)): for the key simulator in use, the layer over the ideal key setup is
  `ε^Sign`-close to a world that is `ε_share`-close to the joint ideal functionality `FH` with a
  simulator `S` attached (`π_Sign`, `π_share` realize `F^leak_Sign` and the sharing in the
  `F_Key`-hybrid model, cited), and that simulator, run on `Adv`, makes at most `t` corruption,
  `q_H` hash and `A_all` launch queries;
* `hAK`, `hAS`, `hASh`: the plugged environments are admissible;
* the rest as `Red.cor_depth0` (`h₂`, `hauth`, `hent`, `hp₀`, `hp3`, `hshift`, `hEUF`, `hQ`).

Differences from the paper: those of `Hsel.hsel_le` (conditioned keys, any completed run
installable, custody not gated by installation, `hQ` an input) and of `Red.cor_depth0`; static
corruption only. -/
theorem cor_depth0_full' {Party : Type} (t : ℕ) (Cr : Finset Party) (hCr : Cr.card ≤ t)
    (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)
    (QK Wadm nrec Rkey : ℕ) (hQ : Q = QK * Wadm * (1 + nrec) * Rkey) [NeZero Q] (bad : AM → Bool)
    (AdmK : Finset Party → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS AdmSh : Finset Party → OracleComp (unifSpec + (ckSpec Q Msg Sig + A)) Bool → Prop)
    (πK : Finset Party → MPC.World (IK + AK)) (FK : Finset Party → MPC.World (IK + BK))
    (ρ : Finset Party → MPC.Layer (ckSpec Q Msg Sig + A) (IK + AK)) (εKey εSign εshare : ℝ≥0∞)
    (hKey : MPC.StaticRealizes t AdmK εKey πK FK)
    (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig))
    (hAK : AdmK Cr (MPC.plugLayer (ρ Cr) (MPC.distinguisher (· = true) (envOf Adv))))
    (hAS : AdmS Cr (MPC.distinguisher (· = true) (envOf Adv)))
    (hASh : AdmSh Cr (MPC.distinguisher (· = true) (envOf Adv)))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hSign : ∀ SK : MPC.Sim AK BK, ∃ (Wmid : MPC.World (ckSpec Q Msg Sig + A))
        (S : MPC.Sim A (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)),
      MPC.Close (AdmS Cr) εSign ((ρ Cr).over (MPC.ideal (FK Cr) SK)) Wmid ∧
      MPC.Close (AdmSh Cr) εshare Wmid
        ((simLayer (Sig := Sig) S).over (FH (Q := Q) (depth0 P) (mH 0) bad)) ∧
      (simAdv S Adv).IsQueryBoundP HQ.isCor t ∧ (simAdv S Adv).IsQueryBoundP HQ.isHashAny qH ∧
      (simAdv S Adv).IsQueryBoundP HQ.isLaunchAny Aall)
    (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    Pr{let z ← ((ρ Cr).over (πK Cr)).run (envOf Adv)}[z = true] ≤
      (εKey + εSign + εshare) + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF := by
  obtain ⟨advH, ⟨hc, hq, hA⟩, hle⟩ := real_le_gameH t Cr hCr (depth0 P) (mH 0) bad AdmK AdmS AdmSh
    πK FK ρ εKey εSign εshare hKey Adv hAK hAS hASh
    (fun advH => advH.IsQueryBoundP HQ.isCor t ∧ advH.IsQueryBoundP HQ.isHashAny qH ∧
      advH.IsQueryBoundP HQ.isLaunchAny Aall) hSign
  exact cor_depth0_nohsel P QK Wadm nrec Rkey hQ bad advH _ _ ε p₀ AdvEUF qH Aall t hle h₂ hauth
    hc hent hp₀ hp3 hshift hq hA hEUF

end Depth0'

section Minority'

variable {ιIK ιAK ιBK ιA : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK} {A : OracleSpec ιA}
variable {Q : ℕ} {Msg W C Z St AM Tv D₁ V₁ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {n L : ℕ}

/-- **`thm:minority`(c) (paper.tex) with `hsel`, `ε_MPC` and the hybrid identification all
derived.** A committee of `n = 2t+1` seats holds the key by coefficientwise degree-`t` Shamir; the
coalition `Cr`, of at most `t` seats, is fixed before the run (static corruption). The real joint
system is the signing-and-sharing layer over the key-setup protocol; the coalition's adversary
`Adv` claims `(a, m, σ)` and the system's own check (installed run, `m` never launched under it,
`σ` verifies) decides. Then the probability that the coalition outputs a valid signature on a
message never launched (so, under H-agree, no honest member entered it) is at most
`(ε^Key_MPC + ε^Sign_MPC + ε_share) + 6 (S A_all)(q_H + 1 + S A_all) ε + W_adm (1+n_rec) R_key · Adv`.

Named hypotheses: `hKey`, `hSign` (premise (a), with the simulator's query budgets), `hAK`,
`hAS`, `hASh` as `cor_depth0_full'`, in the Shamir committee model at depth 0; the rest as
`Red.minority_c` (`hent`, `hp₀`, `hp3`, `hshift`, `hEUF`, `hQ`, the seat points `hn`, `hx`,
`h0`). H-agree is not needed here: the check's freshness is "never launched".

Differences from the paper: those of `cor_depth0_full'`; the event is the system's check, so the
paper's "no honest member entered" enters through H-agree, outside this theorem. -/
theorem minority_c_full' (t : ℕ) (hn : n = 2 * t + 1) (x : Fin n → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0)
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig)
    (Wadm nrec Rkey : ℕ) (hQ : Q = Wadm * (1 + nrec) * Rkey) [NeZero Q] (bad : AM → Bool)
    (Cr : Finset (Fin n)) (hCr : Cr.card ≤ t)
    (AdmK : Finset (Fin n) → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS AdmSh : Finset (Fin n) → OracleComp (unifSpec + (ckSpec Q Msg Sig + A)) Bool → Prop)
    (πK : Finset (Fin n) → MPC.World (IK + AK)) (FK : Finset (Fin n) → MPC.World (IK + BK))
    (ρ : Finset (Fin n) → MPC.Layer (ckSpec Q Msg Sig + A) (IK + AK)) (εKey εSign εshare : ℝ≥0∞)
    (hKey : MPC.StaticRealizes t AdmK εKey πK FK)
    (Adv : OracleComp (unifSpec + A) (Fin Q × Msg × Sig))
    (hAK : AdmK Cr (MPC.plugLayer (ρ Cr) (MPC.distinguisher (· = true) (envOf Adv))))
    (hAS : AdmS Cr (MPC.distinguisher (· = true) (envOf Adv)))
    (hASh : AdmSh Cr (MPC.distinguisher (· = true) (envOf Adv)))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hSign : ∀ SK : MPC.Sim AK BK, ∃ (Wmid : MPC.World (ckSpec Q Msg Sig + A))
        (S : MPC.Sim A (hspec Q Msg W C Z AM Tv (Fin L → F) (Fin n) V₁
          (Fin n → Option (Fin L → F)) Opn)),
      MPC.Close (AdmS Cr) εSign ((ρ Cr).over (MPC.ideal (FK Cr) SK)) Wmid ∧
      MPC.Close (AdmSh Cr) εshare Wmid
        ((simLayer (Sig := Sig) S).over (FH (Q := Q) (depth0 (committee P x t)) (mH 0) bad)) ∧
      (simAdv S Adv).IsQueryBoundP HQ.isCor t ∧ (simAdv S Adv).IsQueryBoundP HQ.isHashAny qH ∧
      (simAdv S Adv).IsQueryBoundP HQ.isLaunchAny Aall)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    Pr{let z ← ((ρ Cr).over (πK Cr)).run (envOf Adv)}[z = true] ≤
      (εKey + εSign + εshare) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF := by
  obtain ⟨advH, ⟨hc, hq, hA⟩, hle⟩ := real_le_gameH t Cr hCr (depth0 (committee P x t)) (mH 0) bad
    AdmK AdmS AdmSh πK FK ρ εKey εSign εshare hKey Adv hAK hAS hASh
    (fun advH => advH.IsQueryBoundP HQ.isCor t ∧ advH.IsQueryBoundP HQ.isHashAny qH ∧
      advH.IsQueryBoundP HQ.isLaunchAny Aall) hSign
  have h := minority_c_nohsel t hn x hx h0 P Wadm nrec Rkey hQ bad advH
    (((ρ Cr).over (πK Cr)).run (envOf Adv)) (fun z => z = true) (fun _ => False)
    (fun _ _ => False) (fun _ => Cr) (fun _ _ h => h.elim) (fun _ _ => hCr) _ ε p₀ AdvEUF qH Aall
    (by simpa using hle) hc hent hp₀ hp3 hshift hq hA hEUF
  simpa using h

end Minority'

end LeanGames.Hsel
