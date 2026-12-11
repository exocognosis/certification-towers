import LeanGames.Ghost
import LeanGames.Reprogram

/-!
# Games for `thm:rej` (sec-minent.tex): definitions

The adversary's oracle interface, the leaking functionality `F^leak` (`realImpl`), the simulator
`Sim` (`simImpl`), and the intermediate hybrids `G₀, G₁, G₂` on a common state (`uImpl`).

An *attempt* is abstract: a mask `y ← commit`, its commitment `wOf y : W`, and the response
`respond y c̃ = (b, z)` (accept bit and response) for the challenge seed `c̃`. `SampleInBall`,
`HighBits`, `w1Encode` and the FIPS 204 checks are folded into `commit`, `wOf` and `respond`.

The adversary sees four oracles:
* `coin n`: its own coins (uniform `Fin (n+1)`);
* `hash μ w`: the random oracle `H(μ ‖ w)`;
* `launch μ`: start an attempt on `μ`; refused (`none`) when the counter of `μ` is at `κ`,
  otherwise the counter is charged at launch and the attempt's `c̃` is leaked;
* `reveal`: the accept bit of the pending attempt, with `z` if accepted: `some none` for a
  rejected attempt, `some (some z)` for an accepted one, `none` when nothing is pending.

Aborts are the adversary not calling `reveal` (abort after `c̃`) and ignoring answers (abort before
the first leak, or after `b = 1` before `σ`): the functionality's state evolves exactly as in the
paper, and the adversary simply learns less.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Rej

variable (M W C Z : Type)

/-- Oracle queries of the `thm:rej` adversary. -/
inductive Idx where
  | coin (n : ℕ)
  | hash (μ : M) (w : W)
  | launch (μ : M)
  | reveal

/-- Oracle answers. -/
def spec : OracleSpec (Idx M W) := fun
  | .coin n => Fin (n + 1)
  | .hash _ _ => C
  | .launch _ => Option C
  | .reveal => Option (Option Z)

/-- Hash queries (counted by `q_H`). -/
def Idx.isHash {M W : Type} : Idx M W → Prop
  | .hash _ _ => True
  | _ => False

/-- Attempt launches (counted by `A_all`). -/
def Idx.isLaunch {M W : Type} : Idx M W → Prop
  | .launch _ => True
  | _ => False

instance : DecidablePred (Idx.isHash (M := M) (W := W)) := fun t => by
  cases t <;> simp only [Idx.isHash] <;> infer_instance

instance : DecidablePred (Idx.isLaunch (M := M) (W := W)) := fun t => by
  cases t <;> simp only [Idx.isLaunch] <;> infer_instance

/-- State of `F^leak` and of `Sim`: the lazily sampled random oracle, one attempt counter per
`μ`, and the pending attempt's opening. -/
structure RState where
  cache : M → W → Option C
  ctr : M → ℕ
  pend : Option (Option Z)

/-- Visible part of the hybrids' state: the programmed/queried oracle entries `vis` (most recent
first), the counters and the pending opening. -/
structure VS where
  vis : List ((M × W) × C)
  ctr : M → ℕ
  pend : Option (Option Z)

variable {M W C Z}

/-- Programming one entry of a function-valued cache. -/
def upd [DecidableEq M] [DecidableEq W] (f : M → W → Option C) (μ : M) (w : W) (c : C) :
    M → W → Option C :=
  fun μ' w' => if μ' = μ ∧ w' = w then some c else f μ' w'

/-- Charging an attempt to `μ`. -/
def incr [DecidableEq M] (f : M → ℕ) (μ : M) : M → ℕ := Function.update f μ (f μ + 1)

/-- The opening of a finished attempt: `some z` if accepted, `none` if rejected. -/
def outcome (r : Bool × Z) : Option Z := if r.1 then some r.2 else none

variable [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

/-- The value the real functionality uses at a point: the oracle's own, sampled lazily. -/
def realChal (cache : M → W → Option C) (μ : M) (w : W) : ProbComp C :=
  match cache μ w with
  | some c => pure c
  | none => $ᵗ C

/-- **`F^leak`**, the leaking functionality, with a lazily sampled random oracle `H`. An attempt
on `μ` is refused when the counter is at `κ`; otherwise it is charged at launch, samples the mask,
sets `c̃ = H(μ ‖ w)`, leaks `c̃`, and keeps the accept bit (and `z` if accepted) for `reveal`. -/
def realImpl : QueryImpl (spec M W C Z) (StateT (RState M W C Z) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash μ w => StateT.mk fun s => do
      let c ← realChal s.cache μ w
      pure (c, { s with cache := upd s.cache μ w c })
  | .launch μ => StateT.mk fun s =>
      if s.ctr μ < κ then do
        let y ← commit
        let c ← realChal s.cache μ (wOf y)
        pure (some c, ⟨upd s.cache μ (wOf y) c, incr s.ctr μ, some (outcome (respond y c))⟩)
      else pure (none, s)
  | .reveal => StateT.mk fun s => pure (s.pend, { s with pend := none })

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

/-- The simulator's cache update: program `H(μ ‖ simPoint z c̃) := c̃` for an accepted attempt. -/
def simCache (cache : M → W → Option C) (μ : M) (c : C) : Option Z → M → W → Option C
  | some z => upd cache μ (simPoint z c) c
  | none => cache

/-- **`Sim`**: the same counters; an attempt samples `c̃` uniformly, then the simulated accept
bit and `z` (`simAtt c̃`), programs `H` at the accepted point, and leaks as `F^leak` does. It
uses only `simAtt` and `simPoint` (public), never `commit` or `respond` (the secret key). -/
def simImpl : QueryImpl (spec M W C Z) (StateT (RState M W C Z) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash μ w => StateT.mk fun s => do
      let c ← realChal s.cache μ w
      pure (c, { s with cache := upd s.cache μ w c })
  | .launch μ => StateT.mk fun s =>
      if s.ctr μ < κ then do
        let c ← $ᵗ C
        let o ← simAtt c
        pure (some c, ⟨simCache simPoint s.cache μ c o, incr s.ctr μ, some o⟩)
      else pure (none, s)
  | .reveal => StateT.mk fun s => pure (s.pend, { s with pend := none })

/-! ## Hybrids on a common state `VS × List ((M × W) × C) × Bool`

The second component holds the entries of *rejected* attempts (hidden in `G₂`), the third the
flag of the `G₁ → G₂` hop. -/

/-- Whether a query probes a hidden entry. -/
def probe : Idx M W → (M × W) × C → Bool
  | .hash μ w => fun g => decide (g.1 = (μ, w))
  | _ => fun _ => false

/-- The oracle as seen in `G₀` and `G₁`: hidden entries first, then visible ones. -/
def view (h vis : List ((M × W) × C)) (x : M × W) : Option C :=
  match lk h x with
  | some c => some c
  | none => lk vis x

/-- The value an attempt uses at its point: fresh when programming (`G₁`, `G₂`), else the oracle's
own in the view where rejected entries are visible (`G₀`). -/
def chalU (prog : Bool) (v : VS M W C Z) (h : List ((M × W) × C)) (x : M × W) : ProbComp C :=
  if prog then $ᵗ C else
    match view h v.vis x with
    | some c => pure c
    | none => $ᵗ C

/-- Lazy hash on the visible entries. -/
def visHash (v : VS M W C Z) (x : M × W) : ProbComp (C × VS M W C Z) :=
  match lk v.vis x with
  | some c => pure (c, v)
  | none => do
      let c ← $ᵗ C
      pure (c, { v with vis := (x, c) :: v.vis })

/-- Visible state after an attempt: accepted entries are visible. -/
def recState (v : VS M W C Z) (μ : M) (x : M × W) (c : C) (r : Bool × Z) : VS M W C Z :=
  ⟨if r.1 then (x, c) :: v.vis else v.vis, incr v.ctr μ, some (outcome r)⟩

/-- Hidden entry left by an attempt: rejected entries are hidden. -/
def recGhost (x : M × W) (c : C) (r : Bool × Z) : Option ((M × W) × C) :=
  if r.1 then none else some (x, c)

/-- The hybrids. `G₀ = uImpl true false`, `G₁ = uImpl true true`, `G₂ = uImpl false true`.
`readHid`: hash queries see hidden (rejected) entries; `prog`: attempts program a fresh `c̃`. -/
def uImpl (readHid prog : Bool) :
    QueryImpl (spec M W C Z) (StateT (VS M W C Z × List ((M × W) × C) × Bool) ProbComp) :=
  fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash μ w => StateT.mk fun s =>
      match (if readHid then lk s.2.1 (μ, w) else none) with
      | some c => pure (c, (s.1, s.2.1, true))
      | none => (fun z => (z.1, (z.2, s.2.1, s.2.2 || s.2.1.any (probe (.hash μ w))))) <$>
          visHash s.1 (μ, w)
  | .launch μ => StateT.mk fun s =>
      if s.1.ctr μ < κ then do
        let y ← commit
        let c ← chalU prog s.1 s.2.1 (μ, wOf y)
        pure (some c, (recState s.1 μ (μ, wOf y) c (respond y c),
          (recGhost (μ, wOf y) c (respond y c)).toList ++ s.2.1, s.2.2))
      else pure (none, s)
  | .reveal => StateT.mk fun s => pure (s.1.pend, ({ s.1 with pend := none }, s.2.1, s.2.2))

/-- The visible step of `G₂`, for the ghost lemma. -/
def step2 : (t : Idx M W) → VS M W C Z →
    ProbComp ((spec M W C Z).Range t × VS M W C Z × Option ((M × W) × C))
  | .coin n, v => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, v, none)
  | .hash μ w, v => (fun z => (z.1, z.2, none)) <$> visHash v (μ, w)
  | .launch μ, v =>
      if v.ctr μ < κ then do
        let y ← commit
        let c ← $ᵗ C
        pure (some c, recState v μ (μ, wOf y) c (respond y c), recGhost (μ, wOf y) c (respond y c))
      else pure (none, v, none)
  | .reveal, v => pure (v.pend, { v with pend := none }, none)

@[simp] lemma list_any_false {β : Type} (l : List β) : l.any (fun _ => false) = false := by
  induction l <;> simp_all

theorem uImpl_G2_eq_ghost :
    uImpl κ commit wOf respond false true = ghostImpl (step2 κ commit wOf respond) (probe (M := M) (W := W) (C := C)) := by
  funext t
  apply StateT.ext
  intro s
  cases t with
  | coin n => simp [uImpl, step2, ghostImpl, probe]
  | hash μ w => simp [uImpl, step2, ghostImpl, Functor.map_map]
  | launch μ =>
    simp only [uImpl, step2, ghostImpl, StateT.run_mk, chalU, ite_true]
    split_ifs <;> simp [probe]
  | reveal => simp [uImpl, step2, ghostImpl, probe]

end LeanGames.Rej
