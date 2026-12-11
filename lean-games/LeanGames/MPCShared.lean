import LeanGames.MPC

/-!
# Shared-state composition: a protocol layer over a sub-world (hybrid-model realization)

`World.prod` puts worlds side by side with independent states, so it cannot express functionalities
that share a key (`F_Key` stores the key, `F_Sign^leak` signs with it). Here a protocol *layer*
`ρ` answers its interface `E` by calling a sub-world's interface `K` (the key setup's), and
`ρ.over W` is the composed world: one joint state, the sub-world's (the stored key) and the
layer's. This is Canetti's sequential modular composition in the hybrid model.

* `Layer`, `Layer.over`, `hostLayer`, `plugLayer`;
* `run_over_plug`: running an environment against `ρ.over W` is running, against `W`, the
  environment that hosts the layer itself (exact equality);
* `Close.over`: replacing the sub-world under a layer costs the sub-world's loss;
* `compose_shared`: `π_Key` realizes `F_Key` (`hKey`, `MPC.Realizes`); the signing layer over the
  ideal key setup is `ε^Sign`-close to the joint ideal world (`hSign`, realization of
  `F^leak_Sign` *in the `F_Key`-hybrid model*); the sharing hop costs `ε_share` (`hShare`). Then the
  real joint world (the signing layer over `π_Key`) is within `ε^Key + ε^Sign + ε_share` of the
  joint ideal world. Static corruption: the worlds are for a fixed corrupt set.

The premises `hSign`, `hShare` are hybrid-model realizations (they mention the layer over the
ideal key setup), not the standalone `MPC.Realizes` of a closed `F_Sign` world: a standalone
realization of `F_Sign` cannot say that `F_Sign` signs with the key `F_Key` stored.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.MPC

variable {ι ιK : Type} {E : OracleSpec ι} {K : OracleSpec ιK} {α : Type}

/-- A protocol layer: it answers the interface `E` with its own state and coins, calling the
sub-world's interface `K` (e.g. the signing protocol calling the key setup's stored key). -/
structure Layer (E : OracleSpec ι) (K : OracleSpec ιK) where
  /-- The layer's state. -/
  τ : Type
  /-- Its initial state. -/
  init : τ
  /-- Its handler. -/
  h : QueryImpl E (StateT τ (OracleComp (unifSpec + K)))

/-- The layer over a sub-world: one joint state (the sub-world's and the layer's); each query is
the layer's handler with its sub-world calls answered by `W`. -/
def Layer.over (ρ : Layer E K) (W : World K) : World E where
  σ := W.σ × ρ.τ
  init := (W.init, ρ.init)
  h q := StateT.mk fun p =>
    (fun r => (r.1.1, (r.2, r.1.2))) <$> (simulateQ (coins W.σ + W.h) ((ρ.h q).run p.2)).run p.1

/-- The environment of the sub-world hosting the layer: coins passed on, layer queries answered
by the layer (its sub-world calls go to the sub-world). -/
def hostLayer (ρ : Layer E K) :
    QueryImpl (unifSpec + E) (StateT ρ.τ (OracleComp (unifSpec + K)))
  | .inl n => StateT.mk fun s =>
      (fun x => (x, s)) <$> (liftM ((unifSpec + K).query (.inl n)) : OracleComp _ _)
  | .inr q => ρ.h q

/-- An environment of the composed world, seen as an environment of the sub-world. -/
def plugLayer (ρ : Layer E K) (Z : OracleComp (unifSpec + E) α) : OracleComp (unifSpec + K) α :=
  (simulateQ (hostLayer ρ) Z).run' ρ.init

theorem bridgeLayer (ρ : Layer E K) (W : World K) (q : (unifSpec + E).Domain) (s : ρ.τ)
    (c : W.σ) :
    (simulateQ (coins W.σ + W.h) ((hostLayer ρ q).run s)).run c =
      (fun r : (unifSpec + E).Range q × W.σ × ρ.τ => ((r.1, r.2.2), r.2.1)) <$>
        (coins (ρ.over W).σ + (ρ.over W).h) q (c, s) := by
  rcases q with n | q
  · change _ = _ <$> (coins (W.σ × ρ.τ) n).run (c, s)
    simp [hostLayer, coins_run, simulateQ_map, Functor.map_map]
  · change _ = _ <$> ((ρ.over W).h q).run (c, s)
    simp [hostLayer, Layer.over, Functor.map_map]

/-- **Plugging the layer.** Running an environment against the layer over `W` is running, against
`W` alone, the environment that hosts the layer. -/
theorem run_over_plug (ρ : Layer E K) (W : World K) (Z : OracleComp (unifSpec + E) α) :
    (ρ.over W).run Z = W.run (plugLayer ρ Z) := by
  have key := simulateQ_compose_swap (hostLayer ρ) (coins W.σ + W.h)
    (coins (ρ.over W).σ + (ρ.over W).h) (bridgeLayer ρ W) Z ρ.init W.init
  simp only [World.run, plugLayer, StateT.run'_eq, simulateQ_map, StateT.run_map, key,
    Functor.map_map]
  rfl

/-- **Replacing the sub-world under a layer** costs the sub-world's loss, for the environments
that, with the layer hosted, are admissible for the sub-world. -/
theorem Close.over {Adm : OracleComp (unifSpec + K) Bool → Prop}
    {Adm' : OracleComp (unifSpec + E) Bool → Prop} {ε : ℝ≥0∞} {W W' : World K}
    (ρ : Layer E K) (h : Close Adm ε W W') (hA : ∀ Z, Adm' Z → Adm (plugLayer ρ Z)) :
    Close Adm' ε (ρ.over W) (ρ.over W') := fun Z hZ => by
  rw [run_over_plug, run_over_plug]; exact h _ (hA Z hZ)

variable {ιIK ιAK ιBK : Type} {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK}

/-- **Shared-state composition (`MPC.compose_shared`).** The real joint world is the signing (and
sharing) layer `ρ` over the key-setup protocol `π_Key`; the key is stored in one place and read by
the layer. If `π_Key` `ε^Key`-realizes `F_Key` (`hKey`, cited), and for the key simulator in use
the layer over the ideal key setup is `ε^Sign`-close to an intermediate world (`hSign`: realization
of `F^leak_Sign` in the `F_Key`-hybrid model, cited) which is `ε_share`-close to the joint ideal
world (`hShare`), with the plugged environments admissible (`hA`), then the real joint world is
`(ε^Key + ε^Sign + ε_share)`-close to the joint ideal world. Static corruption (the worlds are
for a fixed corrupt set).

Differences from the paper: `hSign`, `hShare` are hybrid-model realizations, stated for the layer
over `ideal F_Key S_K`; the paper states standalone realizations of each functionality. -/
theorem compose_shared {AdmK : OracleComp (unifSpec + (IK + AK)) Bool → Prop}
    {Adm : OracleComp (unifSpec + E) Bool → Prop} {εKey εSign εshare : ℝ≥0∞}
    {πK : World (IK + AK)} {FK : World (IK + BK)} (ρ : Layer E (IK + AK))
    (Wmid Wideal : Sim AK BK → World E)
    (hKey : Realizes AdmK εKey πK FK) (hA : ∀ Z, Adm Z → AdmK (plugLayer ρ Z))
    (hSign : ∀ SK : Sim AK BK, Close Adm εSign (ρ.over (ideal FK SK)) (Wmid SK))
    (hShare : ∀ SK : Sim AK BK, Close Adm εshare (Wmid SK) (Wideal SK)) :
    ∃ SK : Sim AK BK, Close Adm (εKey + εSign + εshare) (ρ.over πK) (Wideal SK) := by
  obtain ⟨SK, hK⟩ := hKey
  exact ⟨SK, ((Close.over ρ hK hA).trans (hSign SK)).trans (hShare SK)⟩

/-- `compose_shared` on an event: the real joint world's probability of `p` after the game `G` is
at most the joint ideal world's plus `ε^Key + ε^Sign + ε_share`. -/
theorem compose_shared_prEvent {AdmK : OracleComp (unifSpec + (IK + AK)) Bool → Prop}
    {εKey εSign εshare : ℝ≥0∞}
    {πK : World (IK + AK)} {FK : World (IK + BK)} (ρ : Layer E (IK + AK))
    (Wmid Wideal : Sim AK BK → World E) (hKey : Realizes AdmK εKey πK FK)
    {Ω : Type} (G : OracleComp (unifSpec + E) Ω) (p : Ω → Prop)
    (hA : AdmK (plugLayer ρ (distinguisher p G)))
    (hSign : ∀ SK : Sim AK BK,
      Close (· = distinguisher p G) εSign (ρ.over (ideal FK SK)) (Wmid SK))
    (hShare : ∀ SK : Sim AK BK, Close (· = distinguisher p G) εshare (Wmid SK) (Wideal SK)) :
    ∃ SK : Sim AK BK, Pr{let z ← (ρ.over πK).run G}[p z] ≤
      Pr{let z ← (Wideal SK).run G}[p z] + (εKey + εSign + εshare) := by
  obtain ⟨SK, h⟩ := compose_shared (Adm := (· = distinguisher p G)) ρ Wmid Wideal hKey
    (by rintro Z rfl; exact hA) hSign hShare
  exact ⟨SK, h.prEvent_le G p rfl⟩

end LeanGames.MPC
