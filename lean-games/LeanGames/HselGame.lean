import LeanGames.CompModel

/-!
# `prop:keybias` into `thm:comp`: the selective-abort hybrid and its simulation in the slot model

The selective-abort hybrid (`gameH`): the composition model's functionalities (`CompModel`) behind
the ideal key setup with abort `F^(R_key)_Key` of `prop:keybias`, with one run per key slot
`Fin Q` (labels fixed in advance). Its control rules are those of `KeyBias.ctrl`:

* `openRun i` shows run `i`'s public key `(A_i, t_i)` (the paper's "shows `ρ_i` and `t_i`");
* `complete i` completes an opened run unless the bad-seed rule `bad A_i` discards it;
* `install i` installs a completed run (any completed run, at any time);
* `sig k u` reaches key `k`'s `F^leak_Sign` only when run `k` is installed (`none` otherwise);
* `coin`, `corrupt`, `custody`, `reshare` are the composition model's, unchanged;
* a forgery `(a, m, σ)` counts only when run `a` is installed, `m` was never launched under `a`,
  and `σ` verifies under `a`'s key (the composition model's check).

The hybrid's oracles are written out on the joint state (`implH`), not as a composition.

* `wrap`, `selAdv`: the wrapper plays the key setup's control (opening, completion, bad-seed
  discards, installation) itself, using the model's `pub` query, and forwards everything else to
  the same slot.
* `sim_run`: the hybrid run equals the model run on the wrapped adversary, up to reordering the
  state (exact equality of computations, for every adversary and every key vector).
* `hsel_le`: `Pr[forgery in gameH] ≤ Pr[forgery in game, adversary selAdv]` (the forgery events
  differ only by the installation conjunct).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Hsel

open LeanGames.Comp LeanGames.Rej LeanGames.Batch

/-- Queries of the selective-abort hybrid: the composition model's (no `pub`, no `fresh`) and the
key setup's interface. -/
inductive HQ (Q : ℕ) (Msg W Sec Vld : Type) where
  | coin (n : ℕ)
  | sig (k : Fin Q) (t : Rej.Idx Msg W)
  | corrupt (v : Vld)
  | custody (k : Fin Q)
  | reshare (k : Fin Q) (Δ : Sec)
  | openRun (i : Fin Q)
  | complete (i : Fin Q)
  | install (i : Fin Q)

/-- Answers: a signing query is answered only under an installed key. -/
abbrev hspec (Q : ℕ) (Msg W C Z AM Tv Sec Vld V₁ V₂ Opn : Type) :
    OracleSpec (HQ Q Msg W Sec Vld) := fun
  | .coin n => Fin (n + 1)
  | .sig _ t => Option (bspec Msg W C Z t)
  | .corrupt _ => Unit
  | .custody _ => Option V₁
  | .reshare _ _ => Option (Opn × Bool × Option V₂)
  | .openRun _ => AM × Tv
  | .complete _ => Bool
  | .install _ => Bool

/-- The key setup's state: opened, completed and installed runs. -/
structure HSt (Q : ℕ) where
  opened : Fin Q → Bool
  completed : Fin Q → Bool
  installed : Fin Q → Bool

/-- No run opened. -/
def HSt.init {Q : ℕ} : HSt Q := ⟨fun _ => false, fun _ => false, fun _ => false⟩

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

variable (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (md : Mode) (bad : AM → Bool)

/-- The model state after a signing query under key `k` (the update of `impl`'s `sig`). -/
def sigSt (k : Fin Q) (u : Rej.Idx Msg W) (s : CSt Q Msg W C Z Sec Vld)
    (r : RState Msg W C (ℕ × Z)) : CSt Q Msg W C Z Sec Vld :=
  { s with sg := Function.update s.sg k r, log := logT k u s.log }

/-- **The selective-abort hybrid's oracles** on the joint state (model state, key-setup state). -/
def implH (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (StateT (CSt Q Msg W C Z Sec Vld × HSt Q) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .sig k u => StateT.mk fun s =>
      if s.2.installed k then
        (fun r => (some r.1, (sigSt k u s.1 r.2, s.2))) <$> (sigOf P (keys k) u).run (s.1.sg k)
      else pure (none, s)
  | .corrupt v => StateT.mk fun s => pure ((), ({ s.1 with cor := insert v s.1.cor }, s.2))
  | .custody k => StateT.mk fun s =>
      (fun r => (r.1, (r.2, s.2))) <$> custRun P md (keys k).2 s.1
  | .reshare k Δ => StateT.mk fun s =>
      (fun r => (r.1, (r.2, s.2))) <$> reshRun P md k (keys k) Δ s.1
  | .openRun i => StateT.mk fun s =>
      pure ((keys i).1, (s.1, { s.2 with opened := Function.update s.2.opened i true }))
  | .complete i => StateT.mk fun s =>
      pure (if (s.2.opened i && !bad (keys i).1.1) = true then
          (true, (s.1, { s.2 with completed := Function.update s.2.completed i true }))
        else (false, s))
  | .install i => StateT.mk fun s =>
      pure (if s.2.completed i = true then
          (true, (s.1, { s.2 with installed := Function.update s.2.installed i true }))
        else (false, s))

/-- The forgery check under the claimed key `r.1`: the message was never launched under it and
the oracle at the recomputed point `w'` gives the claimed `c̃` (`advF`'s check). -/
def checkH (keys : Fin Q → Key AM Tv Sec) (r : Fin Q × Msg × Sig) (s : CSt Q Msg W C Z Sec Vld) :
    ProbComp Bool :=
  (fun c => decide ((r.1, r.2.1) ∉ s.log) &&
      decide ((c.1 : C) = (P.verPt (keys r.1).1 r.2.1 r.2.2).2)) <$>
    (sigOf P (keys r.1) (.hash r.2.1 (P.verPt (keys r.1).1 r.2.1 r.2.2).1)).run (s.sg r.1)

/-- **The selective-abort hybrid game.** Keys of all `Q` runs at time 0 (`sampleFun (kgen P) Q`),
the adversary against `implH`, then the forgery check; a forgery counts only under an installed
run. Output: the claim and the forgery bit. -/
def gameH (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp (Fin Q × Msg × Sig × Bool) := do
  let keys ← sampleFun (kgen P) Q
  let r ← (simulateQ (implH P md bad keys) advH).run (CSt.init, HSt.init)
  let ok ← checkH P keys r.1 r.2.1
  pure (r.1.1, r.1.2.1, r.1.2.2, r.2.2.installed r.1.1 && ok)

/-- **The wrapper**: the key setup's control played on top of the model's oracles; opening and
completion read the run's public key with `pub`; everything else goes to the same slot. -/
def wrap : QueryImpl (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
    (StateT (HSt Q) (OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn))) := fun t =>
  match t with
  | .coin n => StateT.mk fun h => (fun x => (x, h)) <$> aq (.coin n)
  | .sig k u => StateT.mk fun h =>
      if h.installed k then (fun x => (some x, h)) <$> aq (.sig k u) else pure (none, h)
  | .corrupt v => StateT.mk fun h => (fun x => (x, h)) <$> aq (.corrupt v)
  | .custody k => StateT.mk fun h => (fun x => (x, h)) <$> aq (.custody k)
  | .reshare k Δ => StateT.mk fun h => (fun x => (x, h)) <$> aq (.reshare k Δ)
  | .openRun i => StateT.mk fun h =>
      (fun pk => (pk, { h with opened := Function.update h.opened i true })) <$> aq (.pub i)
  | .complete i => StateT.mk fun h =>
      (fun pk : AM × Tv => if (h.opened i && !bad pk.1) = true then
          (true, { h with completed := Function.update h.completed i true })
        else (false, h)) <$> aq (.pub i)
  | .install i => StateT.mk fun h =>
      pure (if h.completed i = true then
          (true, { h with installed := Function.update h.installed i true })
        else (false, h))

/-- The model's adversary built from a hybrid adversary: the wrapper run from no opened run. -/
def selAdv (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig) :=
  Prod.fst <$> (simulateQ (wrap bad) advH).run HSt.init

/-- Reordering the states: `((x, h), s) ↦ (x, (s, h))`. -/
def reo {α β γ : Type} (z : (α × γ) × β) : α × (β × γ) := (z.1.1, (z.2, z.1.2))

/-- **One query.** Each hybrid oracle is the wrapper's query answered by the model. -/
lemma step (keys : Fin Q → Key AM Tv Sec) (q : HQ Q Msg W Sec Vld)
    (s : CSt Q Msg W C Z Sec Vld) (h : HSt Q) :
    (implH P md bad keys q).run (s, h) =
      reo <$> (simulateQ (impl P md keys) ((wrap bad q).run h)).run s := by
  cases q with
  | coin n =>
    simp [implH, wrap, aq, reo]
    rw [impl_coin]
    simp
  | sig k u =>
    by_cases hk : h.installed k = true
    · simp [implH, wrap, aq, reo, hk]
      rw [impl_sig]
      simp [sigSt]
    · simp [implH, wrap, aq, reo, hk]
  | corrupt v =>
    simp [implH, wrap, aq, reo]
    rw [impl_corrupt]
    simp
  | custody k =>
    simp [implH, wrap, aq, reo]
    rw [impl_custody]
  | reshare k Δ =>
    simp [implH, wrap, aq, reo]
    rw [impl_reshare]
  | openRun i =>
    simp [implH, wrap, aq, reo]
    rw [impl_pub]
    simp
  | complete i =>
    simp [implH, wrap, aq, reo]
    rw [impl_pub]
    simp only [map_pure]
    split_ifs <;> rfl
  | install i =>
    by_cases hk : h.completed i = true
    · simp [implH, wrap, reo, hk]
    · simp [implH, wrap, reo, hk]

/-- **The simulation (exact).** For every key vector and every hybrid adversary, the hybrid run
from `(s, h)` is the model run (from `s`) of the wrapped adversary (from `h`), states reordered. -/
theorem sim_run (keys : Fin Q → Key AM Tv Sec) {α : Type}
    (oa : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) α) :
    ∀ (s : CSt Q Msg W C Z Sec Vld) (h : HSt Q),
      (simulateQ (implH P md bad keys) oa).run (s, h) =
        reo <$> (simulateQ (impl P md keys) ((simulateQ (wrap bad) oa).run h)).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h
    simp [reo]
  | query_bind q k ih =>
    intro s h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    rw [step P md bad keys q s h, bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    exact ih z.1.1 z.2 z.1.2

/-- The forgery check after a fixed claim, run by the model, is `checkH`. -/
lemma check_run (keys : Fin Q → Key AM Tv Sec) (r : Fin Q × Msg × Sig)
    (s : CSt Q Msg W C Z Sec Vld) :
    Prod.fst <$> (simulateQ (impl P md keys) (advF P (pure r))).run s =
      (fun ok => (r.1, r.2.1, r.2.2, ok)) <$> checkH P keys r s := by
  simp only [advF, aq, pure_bind, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  rw [impl_pub]
  simp only [pure_bind]
  rw [impl_fresh]
  simp only [pure_bind]
  erw [simulateQ_bind, StateT.run_bind]
  erw [simulateQ_query]
  change (Prod.fst <$> ((id <$> impl P md keys
    (.sig r.1 (.hash r.2.1 (P.verPt (keys r.1).1 r.2.1 r.2.2).1))).run s >>= _)) = _
  rw [id_map, impl_sig]
  erw [bind_pure_comp]
  erw [Functor.map_map, Functor.map_map]
  unfold checkH
  rw [Functor.map_map]

/-- `advF` after a mapped adversary: the claim, then the check. -/
lemma advF_map {β : Type} (Y : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
    ((Fin Q × Msg × Sig) × β)) :
    advF P (Prod.fst <$> Y) = Y >>= fun p => advF P (pure p.1) := by
  simp [advF, bind_map_left]

/-- The model run of the wrapped adversary with fixed keys: the wrapped run, then the check. -/
lemma runK_selAdv (keys : Fin Q → Key AM Tv Sec)
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    Prod.fst <$> runK P md (selAdv bad advH) keys =
      (simulateQ (impl P md keys) ((simulateQ (wrap bad) advH).run HSt.init)).run CSt.init >>=
        fun z => (fun ok => (z.1.1.1, z.1.1.2.1, z.1.1.2.2, ok)) <$> checkH P keys z.1.1 z.2 := by
  unfold runK selAdv
  rw [advF_map]
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  exact bind_congr fun z => check_run P md keys z.1.1 z.2

/-- **`hsel` (`prop:keybias` into `thm:comp`, `cor:depth0`, `thm:minority`(c)): the selective-abort
hybrid's forgery is a forgery of the slot model.** For every mode, bad-seed rule and hybrid
adversary `advH`, the probability that `advH` forges under an installed run in the selective-abort
hybrid is at most the probability that the wrapped adversary `selAdv bad advH` forges in the
composition model with one key slot per run. (`sim_run`: the two runs are the same computation,
states reordered; the hybrid's forgery event is the model's with "run `a` is installed" added.)

Differences from the paper (`prop:keybias`, its `F^(R_key)_Key`):
* keys are drawn at time 0 from the model's `kgen` (`A ← AD`, conditioned on `d = 0` inside `AD`),
  not lazily from the unconditioned FIPS 204 distribution: with the paper's bad-seed rule
  (`d > 0`) the discards never fire here; `bad` is any predicate on `A`; the lazy draw is
  equivalent to the time-0 draw in `KeyBias` (`plant_core`, `msis_plant_eq`, `euf_plant_eq`);
* one run per slot `Fin Q`, labels fixed in advance; the cap `Q_K W_adm (1+n_rec) R_key` on runs is
  `Q` itself (the run count is the caller's `hQ`), not derived from members' ledgers;
* installation is of any completed run, at any time, any number of times per epoch index (the
  paper's "first completed run of each committee" and "keys of `𝓔` only" are special cases of the
  adversary's choice, so they only lower the hybrid's probability);
* only signing and the forgery are gated by installation; custody, handovers and committees act
  on every slot, opened or not (a more permissive hybrid); `ε_MPC^Key` is outside the model. -/
theorem hsel_le
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    Pr{let z ← gameH P md bad advH}[forged z] ≤
      Pr{let z ← game P md (selAdv bad advH)}[forged z] := by
  unfold game gameRun gameH
  rw [show (Prod.fst <$> (sampleFun (kgen P) Q >>= fun keys => runK P md (selAdv bad advH) keys)) =
    sampleFun (kgen P) Q >>= fun keys => Prod.fst <$> runK P md (selAdv bad advH) keys
    from map_bind _ _ _]
  refine prEvent_bind_mono_of_forall_le (m := ProbComp) _ _ _ _ _ fun keys => ?_
  rw [runK_selAdv, sim_run P md bad keys advH CSt.init HSt.init, bind_map_left]
  refine prEvent_bind_mono_of_forall_le (m := ProbComp) _ _ _ _ _ fun z => ?_
  simp only [reo, bind_pure_comp, prEvent_map]
  exact prEvent_mono _ _ _ fun ok h => by
    simp only [Function.comp, forged, Bool.and_eq_true] at h ⊢
    exact h.2

end LeanGames.Hsel
