import LeanGames.BatchMain

/-!
# `cor:batch` for many keys on one shared oracle (sec-minent.tex, sec-custody.tex `H₅`): definitions

A key-indexed family of batched signers (`cor:batch`) on one lazily sampled random oracle.

* **Interface** (`mspec`): coins, and `sig k u` for a key `k` and a query `u` of `cor:batch`'s
  interface (`bspec`): `hash μ w` is the oracle at `((k, μ), w)`, `launch μ` launches a batch of key
  `k` on `μ`, `reveal` opens key `k`'s pending batch.
* **Keys** have their own attempt (`commit k`, `wOf k`, `respond k`) and simulator (`simAtt k`,
  `simPoint k`), i.e. their own `(A, t)`.
* **Counters** are per `(k, μ)`, charged `S` at launch, a launch refused when `ctr k μ + S > κ`.
* **The real functionality and `Sim_batch`** (`mrealImpl`, `msimImpl`) are the product over keys of
  `cor:batch`'s `brealImpl`, `bsimImpl` (`prodImpl`): state `K → RState`, i.e. one cache on
  `(K × M) × W` (curried), one counter per `(k, μ)` and one pending batch per key.
* **Hybrids** (`muImpl`) keep ONE list of visible entries and ONE list of hidden entries on
  `(K × M) × W` for all keys, so the collision and ghost counts are over every key's points; a
  batch of key `k` on `μ` is `cor:batch`'s `ubatch` at `(k, μ)` with key `k`'s attempt.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.MultiBatch

open LeanGames.Rej LeanGames.Batch

/-- Queries: coins, and a query of `cor:batch`'s interface on key `k`. -/
inductive MIdx (K M W : Type) where
  | coin (n : ℕ)
  | sig (k : K) (u : Rej.Idx M W)

/-- Answers. -/
abbrev mspec (K M W C Z : Type) : OracleSpec (MIdx K M W) := fun
  | .coin n => Fin (n + 1)
  | .sig _ u => bspec M W C Z u

/-- Hash queries, on any key (counted by `q_H`). -/
def MIdx.isHash {K M W : Type} : MIdx K M W → Prop
  | .sig _ (.hash _ _) => True
  | _ => False

/-- Launches, on any key (counted by the total launch budget). -/
def MIdx.isLaunch {K M W : Type} : MIdx K M W → Prop
  | .sig _ (.launch _) => True
  | _ => False

instance {K M W : Type} : DecidablePred (MIdx.isHash (K := K) (M := M) (W := W)) := fun t => by
  rcases t with _ | ⟨k, _ | _ | _ | _⟩ <;> simp only [MIdx.isHash] <;> infer_instance

instance {K M W : Type} : DecidablePred (MIdx.isLaunch (K := K) (M := M) (W := W)) := fun t => by
  rcases t with _ | ⟨k, _ | _ | _ | _⟩ <;> simp only [MIdx.isLaunch] <;> infer_instance

variable {K M W C Z : Type} [DecidableEq K] [DecidableEq M] [DecidableEq W] [SampleableType C]
  {St : Type}

/-- The product over keys of per-key handlers of `cor:batch`'s interface. -/
def prodImpl {σ : Type} (H : K → QueryImpl (bspec M W C Z) (StateT σ ProbComp)) :
    QueryImpl (mspec K M W C Z) (StateT (K → σ) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .sig k u => StateT.mk fun s =>
      (fun r => (r.1, Function.update s k r.2)) <$> (H k u).run (s k)

variable (S κ : ℕ) (commit : K → ProbComp St) (wOf : K → St → W)
  (respond : K → St → C → Bool × Z)

/-- **The batched functionality for many keys on one oracle**: key `k`'s launches run `cor:batch`'s
`F^leak_Sign` with key `k`'s attempt, on the oracle's `(k, ·)` part, with key `k`'s counters and
pending batch. -/
def mrealImpl : QueryImpl (mspec K M W C Z) (StateT (K → RState M W C (ℕ × Z)) ProbComp) :=
  prodImpl fun k => brealImpl S κ (commit k) (wOf k) (respond k)

variable (simAtt : K → C → ProbComp (Option Z)) (simPoint : K → Z → C → W)

/-- **`Sim_batch` for many keys on one oracle**: key `k`'s launches run `cor:batch`'s `Sim_batch`
from key `k`'s public simulator. -/
def msimImpl : QueryImpl (mspec K M W C Z) (StateT (K → RState M W C (ℕ × Z)) ProbComp) :=
  prodImpl fun k => bsimImpl (M := M) S κ (simAtt k) (simPoint k)

/-- The initial state: empty oracle, zero counters, nothing pending. -/
def mInit : K → RState M W C (ℕ × Z) := fun _ => rInit

/-! ## Hybrids -/

/-- Visible part of the hybrids' state: the oracle's visible entries on `(K × M) × W`, the
counters per `(k, μ)`, the pending batch per key. -/
structure MVS (K M W C O : Type) where
  vis : List (((K × M) × W) × C)
  ctr : K → M → ℕ
  pend : K → Option (Option O)

/-- The hybrids' state: visible part, hidden entries per launch, flag. -/
abbrev HS (K M W C Z : Type) := MVS K M W C (ℕ × Z) × List (List (((K × M) × W) × C)) × Bool

/-- Lazy hash on the visible entries. -/
def mvisHash {O : Type} (v : MVS K M W C O) (x : (K × M) × W) : ProbComp (C × MVS K M W C O) :=
  match lk v.vis x with
  | some c => pure (c, v)
  | none => do
      let c ← $ᵗ C
      pure (c, { v with vis := (x, c) :: v.vis })

/-- Charging `S` attempts to `(k, μ)`. -/
def addK (f : K → M → ℕ) (k : K) (μ : M) (S : ℕ) : K → M → ℕ :=
  Function.update f k (addS (f k) μ S)

/-- Whether a query probes a launch's hidden entries. -/
def probeM : MIdx K M W → List (((K × M) × W) × C) → Bool
  | .sig k (.hash μ w) => probeB (.hash (k, μ) w)
  | _ => fun _ => false

/-- The hybrids: `G₀ = muImpl true false`, `G₁ = muImpl true true`, `G₂ = muImpl false true`. -/
def muImpl (readHid prog : Bool) :
    QueryImpl (mspec K M W C Z) (StateT (HS K M W C Z) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .sig _ (.coin n) => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .sig k (.hash μ w) => StateT.mk fun s =>
      match (if readHid then lk s.2.1.flatten ((k, μ), w) else none) with
      | some c => pure (c, (s.1, s.2.1, true))
      | none => (fun z => (z.1, (z.2, s.2.1, s.2.2 || s.2.1.any (probeM (.sig k (.hash μ w)))))) <$>
          mvisHash s.1 ((k, μ), w)
  | .sig k (.launch μ) => StateT.mk fun s =>
      if s.1.ctr k μ + S ≤ κ then
        (fun r => (some r.1, ((⟨r.2.2.1, addK s.1.ctr k μ S, Function.update s.1.pend k (some r.2.1)⟩ :
            MVS K M W C (ℕ × Z)), r.2.2.2 :: s.2.1, s.2.2))) <$>
          ubatch (commit k) (wOf k) (respond k) prog (k, μ) S 0 none s.1.vis [] s.2.1.flatten
      else pure (none, s)
  | .sig k .reveal => StateT.mk fun s =>
      pure (s.1.pend k, ({ s.1 with pend := Function.update s.1.pend k none }, s.2.1, s.2.2))

/-- The visible step of `G₂`, for the ghost lemma; a launch's ghost is its list of hidden
entries. -/
def mstep2 : (t : MIdx K M W) → MVS K M W C (ℕ × Z) →
    ProbComp ((mspec K M W C Z).Range t × MVS K M W C (ℕ × Z) ×
      Option (List (((K × M) × W) × C)))
  | .coin n, v => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, v, none)
  | .sig _ (.coin n), v => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, v, none)
  | .sig k (.hash μ w), v => (fun z => (z.1, z.2, none)) <$> mvisHash v ((k, μ), w)
  | .sig k (.launch μ), v =>
      if v.ctr k μ + S ≤ κ then
        (fun r => (some r.1, (⟨r.2.2.1, addK v.ctr k μ S, Function.update v.pend k (some r.2.1)⟩ :
            MVS K M W C (ℕ × Z)), some r.2.2.2)) <$>
          ubatch (commit k) (wOf k) (respond k) true (k, μ) S 0 none v.vis [] []
      else pure (none, v, none)
  | .sig k .reveal, v => pure (v.pend k, { v with pend := Function.update v.pend k none }, none)

theorem muImpl_G2_eq_ghost :
    muImpl S κ commit wOf respond false true =
      ghostImpl (mstep2 S κ commit wOf respond) (probeM (K := K) (M := M) (W := W) (C := C)) := by
  funext t
  apply StateT.ext
  intro s
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · simp [muImpl, mstep2, ghostImpl, probeM]
  · simp [muImpl, mstep2, ghostImpl, probeM]
  · simp [muImpl, mstep2, ghostImpl, Functor.map_map]
  · simp only [muImpl, mstep2, ghostImpl, StateT.run_mk]
    split_ifs
    · simp [Functor.map_map, probeM, ubatch_true_hidOld]
    · simp [probeM]
  · simp [muImpl, mstep2, ghostImpl, probeM]

end LeanGames.MultiBatch
