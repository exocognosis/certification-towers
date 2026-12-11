import LeanGames.RejMain

/-!
# Games for `cor:batch` (sec-minent.tex): definitions

Batched signing: a launch on `μ` is allowed only if at least `S` attempts remain
(`ctr μ + S ≤ κ`), charges all `S` at launch, draws all `S` masks, sets every
`c̃_i = H(μ ‖ w_i)` and leaks the list `c̃_1, …, c̃_S`. The opening `reveal` returns the index
`i*` of the first accepted attempt with its `z` (`some (some (i*, z))`), or that none was
accepted (`some none`). Aborts only truncate the leaks: everything is drawn and programmed at
launch.

The query interface reuses `Idx` (coins, hash, launch, reveal) with batched answers (`bspec`).
States reuse `RState` and `VS` with the opening type `ℕ × Z`. Hidden entries are kept per
launch: `List (List ((M × W) × C))`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Batch

open LeanGames.Rej

variable (M W C Z : Type)

/-- Oracle answers for batched signing. -/
def bspec : OracleSpec (Idx M W) := fun
  | .coin n => Fin (n + 1)
  | .hash _ _ => C
  | .launch _ => Option (List C)
  | .reveal => Option (Option (ℕ × Z))

variable {M W C Z}

/-- Charging `S` attempts to `μ`. -/
def addS [DecidableEq M] (f : M → ℕ) (μ : M) (S : ℕ) : M → ℕ := Function.update f μ (f μ + S)

/-- Bookkeeping after attempt `i` of a batch with challenge `c` at point `x`: the first accepted
attempt becomes `i*` and its entry is visible; every other attempt's entry is hidden. -/
def bnext (acc : Option (ℕ × Z)) (i : ℕ) (r : Bool × Z) (x : M × W) (c : C)
    (vis hidB : List ((M × W) × C)) : Option (ℕ × Z) × List ((M × W) × C) × List ((M × W) × C) :=
  match acc with
  | some a => (some a, vis, (x, c) :: hidB)
  | none => if r.1 then (some (i, r.2), (x, c) :: vis, hidB) else (none, vis, (x, c) :: hidB)

variable [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (S κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

/-- The real batch: attempts `i, …, i + k - 1` on `μ`, lazily sampled oracle `cache`. -/
def rbatch (μ : M) : ℕ → ℕ → Option (ℕ × Z) → (M → W → Option C) →
    ProbComp (List C × Option (ℕ × Z) × (M → W → Option C))
  | 0, _, acc, cache => pure ([], acc, cache)
  | k + 1, i, acc, cache => do
      let y ← commit
      let c ← realChal cache μ (wOf y)
      let rest ← rbatch μ k (i + 1) (bnext acc i (respond y c) (μ, wOf y) c [] []).1
        (upd cache μ (wOf y) c)
      pure (c :: rest.1, rest.2)

/-- **The batched functionality.** -/
def brealImpl : QueryImpl (bspec M W C Z) (StateT (RState M W C (ℕ × Z)) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash μ w => StateT.mk fun s => do
      let c ← realChal s.cache μ w
      pure (c, { s with cache := upd s.cache μ w c })
  | .launch μ => StateT.mk fun s =>
      if s.ctr μ + S ≤ κ then
        (fun r => (some r.1, (⟨r.2.2, addS s.ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z)))) <$>
          rbatch commit wOf respond μ S 0 none s.cache
      else pure (none, s)
  | .reveal => StateT.mk fun s => pure (s.pend, { s with pend := none })

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

/-- The simulated batch: uniform `c̃_i`; simulated attempts only while none is accepted; the
first accepted one is programmed. -/
def sbatch (μ : M) : ℕ → ℕ → Option (ℕ × Z) → (M → W → Option C) →
    ProbComp (List C × Option (ℕ × Z) × (M → W → Option C))
  | 0, _, acc, cache => pure ([], acc, cache)
  | k + 1, i, acc, cache => do
      let c ← $ᵗ C
      let o ← (match acc with
        | some _ => pure none
        | none => simAtt c)
      let rest ← sbatch μ k (i + 1)
        (match acc with
          | some a => some a
          | none => o.map fun z => (i, z))
        (simCache simPoint cache μ c o)
      pure (c :: rest.1, rest.2)

/-- **`Sim_batch`.** -/
def bsimImpl : QueryImpl (bspec M W C Z) (StateT (RState M W C (ℕ × Z)) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash μ w => StateT.mk fun s => do
      let c ← realChal s.cache μ w
      pure (c, { s with cache := upd s.cache μ w c })
  | .launch μ => StateT.mk fun s =>
      if s.ctr μ + S ≤ κ then
        (fun r => (some r.1, (⟨r.2.2, addS s.ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z)))) <$>
          sbatch simAtt simPoint μ S 0 none s.cache
      else pure (none, s)
  | .reveal => StateT.mk fun s => pure (s.pend, { s with pend := none })

/-! ## Hybrids -/

/-- Whether a query probes a launch's hidden entries. -/
def probeB : Idx M W → List ((M × W) × C) → Bool
  | .hash μ w => fun gs => gs.any fun g => decide (g.1 = (μ, w))
  | _ => fun _ => false

/-- The hybrid batch. `hidOld` holds the hidden entries of earlier launches, `hidB` those of
this batch so far; the result is `(c̃ list, i* and z, visible entries, this batch's hidden
entries)`. -/
def ubatch (prog : Bool) (μ : M) : ℕ → ℕ → Option (ℕ × Z) → List ((M × W) × C) →
    List ((M × W) × C) → List ((M × W) × C) →
    ProbComp (List C × Option (ℕ × Z) × List ((M × W) × C) × List ((M × W) × C))
  | 0, _, acc, vis, hidB, _ => pure ([], acc, vis, hidB)
  | k + 1, i, acc, vis, hidB, hidOld => do
      let y ← commit
      let c ← chalU prog (⟨vis, fun _ => 0, none⟩ : VS M W C (ℕ × Z)) (hidB ++ hidOld) (μ, wOf y)
      let b := bnext acc i (respond y c) (μ, wOf y) c vis hidB
      let rest ← ubatch prog μ k (i + 1) b.1 b.2.1 b.2.2 hidOld
      pure (c :: rest.1, rest.2)

/-- The hybrids: `G₀ = buImpl true false`, `G₁ = buImpl true true`, `G₂ = buImpl false true`. -/
def buImpl (readHid prog : Bool) : QueryImpl (bspec M W C Z)
    (StateT (VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash μ w => StateT.mk fun s =>
      match (if readHid then lk s.2.1.flatten (μ, w) else none) with
      | some c => pure (c, (s.1, s.2.1, true))
      | none => (fun z => (z.1, (z.2, s.2.1, s.2.2 || s.2.1.any (probeB (.hash μ w))))) <$>
          visHash s.1 (μ, w)
  | .launch μ => StateT.mk fun s =>
      if s.1.ctr μ + S ≤ κ then
        (fun r => (some r.1, ((⟨r.2.2.1, addS s.1.ctr μ S, some r.2.1⟩ : VS M W C (ℕ × Z)),
            r.2.2.2 :: s.2.1, s.2.2))) <$>
          ubatch commit wOf respond prog μ S 0 none s.1.vis [] s.2.1.flatten
      else pure (none, s)
  | .reveal => StateT.mk fun s => pure (s.1.pend, ({ s.1 with pend := none }, s.2.1, s.2.2))

/-- The visible step of `G₂`, for the ghost lemma; a launch's ghost is its list of hidden
entries. -/
def bstep2 : (t : Idx M W) → VS M W C (ℕ × Z) →
    ProbComp ((bspec M W C Z).Range t × VS M W C (ℕ × Z) × Option (List ((M × W) × C)))
  | .coin n, v => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, v, none)
  | .hash μ w, v => (fun z => (z.1, z.2, none)) <$> visHash v (μ, w)
  | .launch μ, v =>
      if v.ctr μ + S ≤ κ then
        (fun r => (some r.1, (⟨r.2.2.1, addS v.ctr μ S, some r.2.1⟩ : VS M W C (ℕ × Z)),
            some r.2.2.2)) <$>
          ubatch commit wOf respond true μ S 0 none v.vis [] []
      else pure (none, v, none)
  | .reveal, v => pure (v.pend, { v with pend := none }, none)

/-- With programming, the hybrid batch never reads the earlier hidden entries. -/
lemma ubatch_true_hidOld (μ : M) (k i : ℕ) (acc : Option (ℕ × Z)) (vis hidB hidOld) :
    ubatch commit wOf respond true μ k i acc vis hidB hidOld =
      ubatch commit wOf respond true μ k i acc vis hidB [] := by
  induction k generalizing i acc vis hidB with
  | zero => rfl
  | succ k ih => simp only [ubatch, chalU, ite_true, ih]

theorem buImpl_G2_eq_ghost :
    buImpl S κ commit wOf respond false true =
      ghostImpl (bstep2 S κ commit wOf respond) (probeB (M := M) (W := W) (C := C)) := by
  funext t
  apply StateT.ext
  intro s
  cases t with
  | coin n => simp [buImpl, bstep2, ghostImpl, probeB]
  | hash μ w => simp [buImpl, bstep2, ghostImpl, Functor.map_map]
  | launch μ =>
    simp only [buImpl, bstep2, ghostImpl, StateT.run_mk]
    split_ifs
    · simp [Functor.map_map, probeB, ubatch_true_hidOld]
    · simp [probeB]
  | reveal => simp [buImpl, bstep2, ghostImpl, probeB]

end LeanGames.Batch
