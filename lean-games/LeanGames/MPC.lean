import LeanGames.Tools

/-!
# Simulation-based realization and sequential modular composition (sec:comp's `ε_MPC`)

The paper's `ε_MPC = ε^Key_MPC + ε^Sign_MPC + ε_share (+ ε_check + ε^Beacon + ε^Redeal + ε^Reshare)`
is the loss of replacing ideal functionalities by the committee MPC (MP-SPDZ, malicious with
abort), under sequential modular composition with static corruption (sec:comp, prop:keybias).
This file is the framework that turns "protocol `π_X` `ε_X`-realizes `F_X`" into those terms.
That the MPC realizes its functionalities, i.e. the values `ε_X`, is an imported cryptographic
result and stays a cited assumption: nothing here proves it.

* `World E`: a stateful handler for an interface `E` (an oracle implementation in
  `StateT σ ProbComp`) with its initial state; an environment is an `OracleComp (unifSpec + E) α`
  (it may flip coins), run by `World.run`.
* `Sim A B`, `ideal F S`: a simulator answers the adversary interface `A` of the real protocol
  with access to the adversary interface `B` of the functionality (through which the
  functionality leaks and receives abort decisions); the honest interface `I` goes to `F` directly.
* `Close Adm ε W W'`: every admissible environment's output distributions under `W` and `W'` are
  within `ε` in total variation.
* `Realizes Adm ε π F`: there is a simulator `S`, chosen before the environment, with
  `Close Adm ε π (ideal F S)`.
* `prod`, `run_prod_plugR`, `run_prod_plugL`: the rest of a system can be hosted by the
  environment of one slot (the plugging step of modular composition).
* `compose`, `compose_many`, `compose_chain`, `compose_rep`: replacing realized functionalities
  changes every event's probability by at most the sum of their `ε`s, each invocation charged.

Static corruption: the corrupt set is a parameter of the worlds (`StaticRealizes`), fixed before
the run; the environment class `Adm` is a parameter because the realization by a computationally
secure MPC holds only for efficient environments (and the plugged environments must stay in it).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.MPC

/-- Coins: random-bit queries passed through to the ambient `ProbComp`. -/
abbrev coins (σ : Type) : QueryImpl unifSpec (StateT σ ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)

/-- A world for interface `E`: a stateful oracle implementation with its initial state. A real
protocol (with its corrupt parties' interface exposed to the environment) and a functionality
with a simulator attached are both worlds. Initial randomness is sampled lazily by the handler. -/
structure World {ι : Type} (E : OracleSpec ι) where
  /-- The world's state. -/
  σ : Type
  /-- The initial state. -/
  init : σ
  /-- The handler. -/
  h : QueryImpl E (StateT σ ProbComp)

variable {ι ι₁ ι₂ ιI ιA ιB : Type} {E : OracleSpec ι} {E₁ : OracleSpec ι₁} {E₂ : OracleSpec ι₂}
  {I : OracleSpec ιI} {A : OracleSpec ιA} {B : OracleSpec ιB} {α : Type}

/-- Run an environment (which may flip coins) against a world. -/
def World.run (W : World E) (Z : OracleComp (unifSpec + E) α) : ProbComp α :=
  (simulateQ (coins W.σ + W.h) Z).run' W.init

/-- A simulator: it answers the real protocol's adversary interface `A` (the corrupt parties'
messages) using its own coins and the functionality's adversary interface `B`. -/
structure Sim (A : OracleSpec ιA) (B : OracleSpec ιB) where
  /-- The simulator's state. -/
  τ : Type
  /-- Its initial state. -/
  init : τ
  /-- Its handler. -/
  h : QueryImpl A (StateT τ (OracleComp (unifSpec + B)))

/-- The ideal world: honest queries `I` go to the functionality `F`; adversary queries `A` go to
the simulator `S`, whose queries to `F`'s adversary interface `B` are answered by `F`. -/
def ideal (F : World (I + B)) (S : Sim A B) : World (I + A) where
  σ := F.σ × S.τ
  init := (F.init, S.init)
  h
    | .inl q => StateT.mk fun p =>
        (fun r => (r.1, (r.2, p.2))) <$> (F.h (.inl q)).run p.1
    | .inr q => StateT.mk fun p =>
        (fun r => (r.1.1, (r.2, r.1.2))) <$>
          (simulateQ (coins F.σ + fun b => F.h (.inr b)) ((S.h q).run p.2)).run p.1

/-- `W` and `W'` are `ε`-close for the environment class `Adm`: every admissible environment
(with a one-bit output, the distinguisher of simulation-based security) sees output
distributions within `ε` in total variation. -/
def Close (Adm : OracleComp (unifSpec + E) Bool → Prop) (ε : ℝ≥0∞) (W W' : World E) : Prop :=
  ∀ Z, Adm Z → measureETVDist (W.run Z) (W'.run Z) ≤ ε

/-- **Simulation-based realization with abort.** `π` `ε`-realizes `F` for the environment class
`Adm`: there is a simulator `S`, chosen before (independent of) the environment, such that every
admissible environment's output distributions in `real(π)` and `ideal(F, S)` are within `ε` in
total variation. Abort is part of `F`: its adversary interface `B` lets the simulator abort
(`F_Key^(R_key)` and `F_Sign^leak` are such functionalities, sec:comp, prop:keybias). -/
def Realizes (Adm : OracleComp (unifSpec + (I + A)) Bool → Prop) (ε : ℝ≥0∞)
    (π : World (I + A)) (F : World (I + B)) : Prop :=
  ∃ S : Sim A B, Close Adm ε π (ideal F S)

/-- **Static corruption.** For every corrupt set `C` of at most `t` parties, fixed before the run,
the protocol with `C` corrupt realizes the functionality with `C` corrupt. -/
def StaticRealizes {Party : Type} (t : ℕ)
    (Adm : Finset Party → OracleComp (unifSpec + (I + A)) Bool → Prop) (ε : ℝ≥0∞)
    (π : Finset Party → World (I + A)) (F : Finset Party → World (I + B)) : Prop :=
  ∀ C : Finset Party, C.card ≤ t → Realizes (Adm C) ε (π C) (F C)


/-! ### Plugging: the rest of the system as part of the environment -/

section Plug

/-- `simulateQ_StateT_StateT_compose` with the combined state in the other order. -/
theorem simulateQ_compose_swap {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ τ : Type} (red : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (impl : QueryImpl spec₂ (StateT τ ProbComp))
    (combined : QueryImpl spec₁ (StateT (τ × σ) ProbComp))
    (bridge : ∀ (q : spec₁.Domain) (s : σ) (c : τ),
      (simulateQ impl ((red q).run s)).run c =
        (fun r : spec₁.Range q × τ × σ => ((r.1, r.2.2), r.2.1)) <$> combined q (c, s))
    {α : Type} (oa : OracleComp spec₁ α) (s : σ) (c : τ) :
    (simulateQ impl ((simulateQ red oa).run s)).run c =
      (fun r : α × τ × σ => ((r.1, r.2.2), r.2.1)) <$> (simulateQ combined oa).run (c, s) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp [StateT.run_pure]
  | query_bind t f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rw [bridge t s c, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 r.2.2 r.2.1

/-- Two worlds side by side on the sum of their interfaces, with independent states. -/
@[reducible] def World.prod (W₁ : World E₁) (W₂ : World E₂) : World (E₁ + E₂) where
  σ := W₁.σ × W₂.σ
  init := (W₁.init, W₂.init)
  h
    | .inl q => StateT.mk fun p => (fun r => (r.1, (r.2, p.2))) <$> (W₁.h q).run p.1
    | .inr q => StateT.mk fun p => (fun r => (r.1, (p.1, r.2))) <$> (W₂.h q).run p.2

/-- The environment of slot 1 hosting slot 2's world `W₂`: coins and slot-1 queries are passed
on, slot-2 queries are answered by `W₂` (its coins drawn from the environment's). -/
def hostR (W₂ : World E₂) :
    QueryImpl (unifSpec + (E₁ + E₂)) (StateT W₂.σ (OracleComp (unifSpec + E₁)))
  | .inl n => StateT.mk fun s =>
      (fun x => (x, s)) <$> (liftM ((unifSpec + E₁).query (.inl n)) : OracleComp _ _)
  | .inr (.inl q) => StateT.mk fun s =>
      (fun x => (x, s)) <$> (liftM ((unifSpec + E₁).query (.inr q)) : OracleComp _ _)
  | .inr (.inr q) => StateT.mk fun s => liftComp ((W₂.h q).run s) (unifSpec + E₁)

/-- The environment of slot 2 hosting slot 1's world `W₁`. -/
def hostL (W₁ : World E₁) :
    QueryImpl (unifSpec + (E₁ + E₂)) (StateT W₁.σ (OracleComp (unifSpec + E₂)))
  | .inl n => StateT.mk fun s =>
      (fun x => (x, s)) <$> (liftM ((unifSpec + E₂).query (.inl n)) : OracleComp _ _)
  | .inr (.inl q) => StateT.mk fun s => liftComp ((W₁.h q).run s) (unifSpec + E₂)
  | .inr (.inr q) => StateT.mk fun s =>
      (fun x => (x, s)) <$> (liftM ((unifSpec + E₂).query (.inr q)) : OracleComp _ _)

/-- An environment of the two-slot system, seen as an environment of slot 1. -/
def plugR (W₂ : World E₂) (Z : OracleComp (unifSpec + (E₁ + E₂)) α) :
    OracleComp (unifSpec + E₁) α :=
  (simulateQ (hostR W₂) Z).run' W₂.init

/-- An environment of the two-slot system, seen as an environment of slot 2. -/
def plugL (W₁ : World E₁) (Z : OracleComp (unifSpec + (E₁ + E₂)) α) :
    OracleComp (unifSpec + E₂) α :=
  (simulateQ (hostL W₁) Z).run' W₁.init

theorem coins_run_simulateQ (σ : Type) {β : Type} (p : ProbComp β) (c : σ) :
    (simulateQ (coins σ) p).run c = (fun x => (x, c)) <$> p := by
  simp [coins, simulateQ_liftTarget, map_eq_bind_pure_comp]


theorem coins_run (σ : Type) (n : ℕ) (c : σ) :
    (coins σ n).run c = (fun x => (x, c)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  simp [coins, QueryImpl.liftTarget_apply, map_eq_bind_pure_comp]

theorem prod_h_inl (W₁ : World E₁) (W₂ : World E₂) (q : ι₁) (p : W₁.σ × W₂.σ) :
    ((W₁.prod W₂).h (.inl q)).run p = (fun r => (r.1, (r.2, p.2))) <$> (W₁.h q).run p.1 := rfl

theorem prod_h_inr (W₁ : World E₁) (W₂ : World E₂) (q : ι₂) (p : W₁.σ × W₂.σ) :
    ((W₁.prod W₂).h (.inr q)).run p = (fun r => (r.1, (p.1, r.2))) <$> (W₂.h q).run p.2 := rfl

theorem bridgeR (W₁ : World E₁) (W₂ : World E₂) (q : (unifSpec + (E₁ + E₂)).Domain)
    (s : W₂.σ) (c : W₁.σ) :
    (simulateQ (coins W₁.σ + W₁.h) ((hostR W₂ q).run s)).run c =
      (fun r : (unifSpec + (E₁ + E₂)).Range q × W₁.σ × W₂.σ => ((r.1, r.2.2), r.2.1)) <$>
        (coins (W₁.prod W₂).σ + (W₁.prod W₂).h) q (c, s) := by
  rcases q with n | q | q
  · change _ = _ <$> (coins (W₁.σ × W₂.σ) n).run (c, s)
    simp [hostR, coins_run, simulateQ_map, Functor.map_map]
  · change _ = _ <$> ((W₁.prod W₂).h (.inl q)).run (c, s)
    simp [hostR, simulateQ_map, Functor.map_map]
  · change _ = _ <$> ((W₁.prod W₂).h (.inr q)).run (c, s)
    simp [hostR, QueryImpl.simulateQ_add_liftM_left, coins_run_simulateQ, Functor.map_map]

theorem bridgeL (W₁ : World E₁) (W₂ : World E₂) (q : (unifSpec + (E₁ + E₂)).Domain)
    (s : W₁.σ) (c : W₂.σ) :
    (simulateQ (coins W₂.σ + W₂.h) ((hostL W₁ q).run s)).run c =
      (fun r : (unifSpec + (E₁ + E₂)).Range q × W₁.σ × W₂.σ => ((r.1, r.2.1), r.2.2)) <$>
        (coins (W₁.prod W₂).σ + (W₁.prod W₂).h) q (s, c) := by
  rcases q with n | q | q
  · change _ = _ <$> (coins (W₁.σ × W₂.σ) n).run (s, c)
    simp [hostL, coins_run, simulateQ_map, Functor.map_map]
  · change _ = _ <$> ((W₁.prod W₂).h (.inl q)).run (s, c)
    simp [hostL, QueryImpl.simulateQ_add_liftM_left, coins_run_simulateQ, Functor.map_map]
  · change _ = _ <$> ((W₁.prod W₂).h (.inr q)).run (s, c)
    simp [hostL, simulateQ_map, Functor.map_map]

/-- **Plugging, slot 1.** Running an environment against two worlds side by side is running, against
slot 1's world alone, the environment that hosts slot 2's world itself. -/
theorem run_prod_plugR (W₁ : World E₁) (W₂ : World E₂) (Z : OracleComp (unifSpec + (E₁ + E₂)) α) :
    (W₁.prod W₂).run Z = W₁.run (plugR W₂ Z) := by
  have key := simulateQ_compose_swap (hostR W₂) (coins W₁.σ + W₁.h)
    (coins (W₁.prod W₂).σ + (W₁.prod W₂).h) (bridgeR W₁ W₂) Z W₂.init W₁.init
  simp only [World.run, plugR, StateT.run'_eq, simulateQ_map, StateT.run_map, key,
    Functor.map_map]

/-- **Plugging, slot 2.** The same with slot 1's world hosted by the environment. -/
theorem run_prod_plugL (W₁ : World E₁) (W₂ : World E₂) (Z : OracleComp (unifSpec + (E₁ + E₂)) α) :
    (W₁.prod W₂).run Z = W₂.run (plugL W₁ Z) := by
  have key := simulateQ_StateT_StateT_compose (hostL W₁) (coins W₂.σ + W₂.h)
    (coins (W₁.prod W₂).σ + (W₁.prod W₂).h) (bridgeL W₁ W₂) Z W₁.init W₂.init
  simp only [World.run, plugL, StateT.run'_eq, simulateQ_map, StateT.run_map, key,
    Functor.map_map]

end Plug

/-! ### Closeness, events and composition -/

section Compose

theorem World.run_map (W : World E) {β : Type} (f : α → β) (Z : OracleComp (unifSpec + E) α) :
    W.run (f <$> Z) = f <$> W.run Z := by
  simp [World.run, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- The distinguisher of an event `p` of a game `G`: `G` followed by the indicator of `p`. -/
noncomputable def distinguisher (p : α → Prop) (G : OracleComp (unifSpec + E) α) :
    OracleComp (unifSpec + E) Bool :=
  (fun x => @decide (p x) (Classical.propDecidable _)) <$> G

/-- Closeness bounds every event of every game whose distinguisher is admissible. -/
theorem Close.prEvent_le {Adm : OracleComp (unifSpec + E) Bool → Prop} {ε : ℝ≥0∞}
    {W W' : World E} (h : Close Adm ε W W') (G : OracleComp (unifSpec + E) α) (p : α → Prop)
    (hG : Adm (distinguisher p G)) :
    Pr{let x ← W.run G}[p x] ≤ Pr{let x ← W'.run G}[p x] + ε := by
  have h1 := prEvent_le_prEvent_add_measureETVDist (W.run (distinguisher p G))
    (W'.run (distinguisher p G))
    (fun b => b = true) (Measurable.of_discrete)
  have e : ∀ W₀ : World E,
      Pr{let b ← W₀.run (distinguisher p G)}[b = true] = Pr{let x ← W₀.run G}[p x] := fun W₀ => by
    simp [distinguisher, World.run_map, Functor.map_map]
  rw [e, e] at h1
  exact h1.trans (add_le_add le_rfl (h _ hG))

theorem Close.symm {Adm : OracleComp (unifSpec + E) Bool → Prop} {ε : ℝ≥0∞} {W W' : World E}
    (h : Close Adm ε W W') : Close Adm ε W' W := fun Z hZ => by
  rw [measureETVDist_comm]; exact h Z hZ

theorem Close.trans {Adm : OracleComp (unifSpec + E) Bool → Prop} {ε₁ ε₂ : ℝ≥0∞}
    {W₁ W₂ W₃ : World E} (h₁ : Close Adm ε₁ W₁ W₂) (h₂ : Close Adm ε₂ W₂ W₃) :
    Close Adm (ε₁ + ε₂) W₁ W₃ := fun Z hZ =>
  (measureETVDist_triangle _ (W₂.run Z) _).trans (add_le_add (h₁ Z hZ) (h₂ Z hZ))

theorem Close.mono {Adm Adm' : OracleComp (unifSpec + E) Bool → Prop} {ε ε' : ℝ≥0∞}
    {W W' : World E} (h : Close Adm ε W W') (hA : ∀ Z, Adm' Z → Adm Z) (hε : ε ≤ ε') :
    Close Adm' ε' W W' := fun Z hZ => (h Z (hA Z hZ)).trans hε

/-- Replacing slot 1 of a two-slot system: the loss is slot 1's, for the environments that host
slot 2. -/
theorem Close.prod_left {Adm : OracleComp (unifSpec + (E₁ + E₂)) Bool → Prop}
    {Adm₁ : OracleComp (unifSpec + E₁) Bool → Prop} {ε : ℝ≥0∞} {W W' : World E₁} (T : World E₂)
    (h : Close Adm₁ ε W W') (hA : ∀ Z, Adm Z → Adm₁ (plugR T Z)) :
    Close Adm ε (W.prod T) (W'.prod T) := fun Z hZ => by
  rw [run_prod_plugR, run_prod_plugR]; exact h _ (hA Z hZ)

/-- Replacing slot 2 of a two-slot system. -/
theorem Close.prod_right {Adm : OracleComp (unifSpec + (E₁ + E₂)) Bool → Prop}
    {Adm₂ : OracleComp (unifSpec + E₂) Bool → Prop} {ε : ℝ≥0∞} {W W' : World E₂} (T : World E₁)
    (h : Close Adm₂ ε W W') (hA : ∀ Z, Adm Z → Adm₂ (plugL T Z)) :
    Close Adm ε (T.prod W) (T.prod W') := fun Z hZ => by
  rw [run_prod_plugL, run_prod_plugL]; exact h _ (hA Z hZ)

/-- Replacing both slots, one hop each: `real₁ real₂ → real₁ ideal₂ → ideal₁ ideal₂`. -/
theorem Close.prod {Adm : OracleComp (unifSpec + (E₁ + E₂)) Bool → Prop}
    {Adm₁ : OracleComp (unifSpec + E₁) Bool → Prop} {Adm₂ : OracleComp (unifSpec + E₂) Bool → Prop}
    {ε₁ ε₂ : ℝ≥0∞} {W₁ W₁' : World E₁} {W₂ W₂' : World E₂}
    (h₁ : Close Adm₁ ε₁ W₁ W₁') (h₂ : Close Adm₂ ε₂ W₂ W₂')
    (hA₁ : ∀ Z, Adm Z → Adm₁ (plugR W₂' Z)) (hA₂ : ∀ Z, Adm Z → Adm₂ (plugL W₁ Z)) :
    Close Adm (ε₁ + ε₂) (W₁.prod W₂) (W₁'.prod W₂') := by
  rw [add_comm]
  exact (Close.prod_right W₁ h₂ hA₂).trans (Close.prod_left W₂' h₁ hA₁)

/-- **Sequential modular composition (`MPC.compose`).** A game `G` uses the functionality `F` as a
handler, next to the rest `T` of its oracles. If `π` `ε`-realizes `F` (`hπ`), then there is a
simulator `S` (the same for every game) such that every event's probability in the game with `π`
in place of `F` is within `ε` of its probability in the game with `F` and `S` (the hybrid-model
game, whose adversary is the real adversary followed by `S`), provided the game's distinguisher,
with `T` hosted, is an admissible environment for `π` (`hG`).

The realization `hπ` (for the MPC: ATLAS realizing its functionality, the value `ε`) is a cited
assumption, not proved here; corruption is static (the worlds are for a corrupt set fixed before
the run, see `StaticRealizes`). -/
theorem compose {Adm : OracleComp (unifSpec + (I + A)) Bool → Prop} {ε : ℝ≥0∞}
    {π : World (I + A)} {F : World (I + B)} (hπ : Realizes Adm ε π F) :
    ∃ S : Sim A B, ∀ {ιT : Type} {ET : OracleSpec ιT} (T : World ET) {α : Type}
      (G : OracleComp (unifSpec + (ET + (I + A))) α) (p : α → Prop),
      Adm (plugL T (distinguisher p G)) →
      Pr{let x ← (T.prod π).run G}[p x] ≤ Pr{let x ← (T.prod (ideal F S)).run G}[p x] + ε ∧
      Pr{let x ← (T.prod (ideal F S)).run G}[p x] ≤ Pr{let x ← (T.prod π).run G}[p x] + ε := by
  obtain ⟨S, hS⟩ := hπ
  refine ⟨S, ?_⟩
  intro ιT ET T α G p hG
  constructor
  · exact (Close.prod_right (Adm := fun Z => Adm (plugL T Z)) T hS fun _ h => h).prEvent_le G p hG
  · exact (Close.prod_right (Adm := fun Z => Adm (plugL T Z)) T hS.symm fun _ h => h).prEvent_le
      G p hG

/-- `MPC.compose` for a game whose only handler is `F`. -/
theorem compose_alone {Adm : OracleComp (unifSpec + (I + A)) Bool → Prop} {ε : ℝ≥0∞}
    {π : World (I + A)} {F : World (I + B)} (hπ : Realizes Adm ε π F) :
    ∃ S : Sim A B, ∀ {α : Type} (G : OracleComp (unifSpec + (I + A)) α) (p : α → Prop),
      Adm (distinguisher p G) →
      Pr{let x ← π.run G}[p x] ≤ Pr{let x ← (ideal F S).run G}[p x] + ε ∧
      Pr{let x ← (ideal F S).run G}[p x] ≤ Pr{let x ← π.run G}[p x] + ε := by
  obtain ⟨S, hS⟩ := hπ
  refine ⟨S, ?_⟩
  intro α G p hG
  exact ⟨hS.prEvent_le G p hG, hS.symm.prEvent_le G p hG⟩

end Compose

/-! ### Many functionalities and repeated invocations -/

section Many

/-- `k ≥ 1` functionality slots on the interface `E₁ + (E₂ + (⋯ + E_k))`: each slot has a real world
(the protocol `π_i`), an ideal world (`F_i` with its simulator attached, `ideal F_i S_i`, or any
world at distance `ε_i`, such as `ε_share`'s ideal sharing) and its loss `ε_i`. -/
inductive Slots : {ι : Type} → OracleSpec ι → Type 1 where
  | one {ι : Type} {E : OracleSpec ι} (real ideal : World E) (ε : ℝ≥0∞) : Slots E
  | cons {ι₁ ι₂ : Type} {E₁ : OracleSpec ι₁} {E₂ : OracleSpec ι₂} (real ideal : World E₁)
      (ε : ℝ≥0∞) (rest : Slots E₂) : Slots (E₁ + E₂)

/-- The real system: every slot's protocol, side by side. -/
def Slots.real : {ι : Type} → {E : OracleSpec ι} → Slots E → World E
  | _, _, .one r _ _ => r
  | _, _, .cons r _ _ rest => r.prod rest.real

/-- The hybrid-model system: every slot's ideal world, side by side. -/
def Slots.ideal : {ι : Type} → {E : OracleSpec ι} → Slots E → World E
  | _, _, .one _ i _ => i
  | _, _, .cons _ i _ rest => i.prod rest.ideal

/-- The total loss `Σ ε_i`. -/
def Slots.loss : {ι : Type} → {E : OracleSpec ι} → Slots E → ℝ≥0∞
  | _, _, .one _ _ ε => ε
  | _, _, .cons _ _ ε rest => ε + rest.loss

/-- Every slot is `ε_i`-close for an environment class containing the system's admissible
environments with the other slots hosted (the slots before it real, those after it ideal). -/
def Slots.Good : {ι : Type} → {E : OracleSpec ι} → Slots E →
    (OracleComp (unifSpec + E) Bool → Prop) → Prop
  | _, _, .one r i ε, Adm => Close Adm ε r i
  | _, _, .cons r i ε rest, Adm =>
      (∃ Adm₁ : OracleComp (unifSpec + _) Bool → Prop,
        Close Adm₁ ε r i ∧ ∀ Z, Adm Z → Adm₁ (plugR rest.ideal Z)) ∧
      rest.Good (fun Z => ∃ Z', Adm Z' ∧ Z = plugL r Z')

/-- **Composition of `k` functionalities (`MPC.compose_many`).** If each slot's protocol is
`ε_i`-close to its ideal world (for the environments of the system with the other slots hosted),
the real system is `Σ ε_i`-close to the hybrid-model system: every event of every game moves by
at most `Σ ε_i` (`Close.prEvent_le`). Each slot is replaced in its own hop. The `ε_i` (ATLAS's
realizations) are cited, not proved; corruption is static. -/
theorem compose_many : ∀ {ι : Type} {E : OracleSpec ι} (s : Slots E)
    (Adm : OracleComp (unifSpec + E) Bool → Prop), s.Good Adm → Close Adm s.loss s.real s.ideal
  | _, _, .one _ _ _, _, h => h
  | _, _, .cons r i ε rest, Adm, h => by
    obtain ⟨⟨Adm₁, h₁, hA₁⟩, hrest⟩ := h
    have h₂ := compose_many rest _ hrest
    exact Close.prod (Adm₂ := fun Z => ∃ Z', Adm Z' ∧ Z = plugL r Z') h₁ h₂ hA₁
      (fun Z hZ => ⟨Z, hZ, rfl⟩)

/-- **The hybrid argument.** A chain of `k` hops, hop `i` costing `ε i`, costs `Σ_{i<k} ε i`. -/
theorem compose_hybrids {Adm : OracleComp (unifSpec + E) Bool → Prop} (H : ℕ → World E)
    (ε : ℕ → ℝ≥0∞) (k : ℕ) (h : ∀ i < k, Close Adm (ε i) (H i) (H (i + 1))) :
    Close Adm (∑ i ∈ Finset.range k, ε i) (H 0) (H k) := by
  induction k with
  | zero => intro Z _; simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).trans (h k (by omega))

/-- The index type of `n + 1` copies of an interface. -/
def powIdx (ι : Type) : ℕ → Type
  | 0 => ι
  | n + 1 => ι ⊕ powIdx ι n

/-- `n + 1` copies of the interface `E`, one per invocation (session) of a functionality. -/
def powSpec (E : OracleSpec ι) : (n : ℕ) → OracleSpec (powIdx ι n)
  | 0 => E
  | n + 1 => E + powSpec E n

/-- `n + 1` invocations of the same protocol and functionality, each its own slot. -/
def Slots.rep (π F : World E) (ε : ℝ≥0∞) : (n : ℕ) → Slots (powSpec E n)
  | 0 => .one π F ε
  | n + 1 => .cons π F ε (Slots.rep π F ε n)

theorem Slots.loss_rep (π F : World E) (ε : ℝ≥0∞) (n : ℕ) :
    (Slots.rep π F ε n).loss = (n + 1) * ε := by
  induction n with
  | zero => simp [Slots.rep, Slots.loss]
  | succ n ih =>
    simp only [Slots.rep, Slots.loss, ih]
    push_cast; ring

/-- **Repeated invocations, each charged.** `n + 1` invocations (sessions) of a functionality, each
realized by a fresh run of the protocol at loss `ε`, cost `(n + 1) ε`. -/
theorem compose_rep (π F : World E) (ε : ℝ≥0∞) (n : ℕ)
    (Adm : OracleComp (unifSpec + powSpec E n) Bool → Prop) (h : (Slots.rep π F ε n).Good Adm) :
    Close Adm ((n + 1) * ε) (Slots.rep π F ε n).real (Slots.rep π F ε n).ideal := by
  rw [← Slots.loss_rep]
  exact compose_many _ Adm h

end Many

end LeanGames.MPC
