import LeanGames.HiddenGuess

/-!
# `thm:hidden(b)`: the game model of the hiding chain

One model shared by every hop of `thm:hidden(b)` (paper.tex).

* **Hash.** One lazily sampled random oracle `H : TP → C` on domain-separated tree preimages:
  `leaf i (some (v, σ))` (leaf `i` holding validator `v`'s vote `σ`), `leaf i none` (absent leaf
  `i`), `node a b` (children digests `a`, `b`). The table is kept as three association lists by the
  kind of entry: `lv` (vote-leaf entries made by the challenger), `hid` (entries of tree nodes
  above a vote leaf) and `main` (everything else: the adversary's fresh queries and the absent-only
  subtrees). An adversary query looks up `lv ++ hid ++ main`.
* **Votes.** Abstract signing per validator, `sg v : M → ProbComp S`, the vote message `mstar`
  (a vote on `(h, B)`), and a validity test `ok v σ` (a valid vote of `v` on `(h, B)`). The
  signing oracle refuses `mstar`.
* **Tree.** Depth `k₀`, `2 ^ k₀` leaves; `lay : ℕ → Option U` says which validator's vote sits at
  each leaf (`lay β` for the quorum `Q_β`). A subtree is *hidden* if one of its leaves holds a vote.
  The challenger first evaluates every maximal absent-only subtree through `H` (`pubPhase`), then
  the hidden nodes bottom-up (`hidP`), children left to right.
* **Certificate.** `certX R` (the committee's certificate on the root `R`, with its own
  randomness, using no tree hash).
* **Adversary.** Two phases: `A₁` before the certificate, `A₂ st x` after it, on coins, hash and
  signing queries.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.HChain

section Defs

variable (U S C M : Type)

/-- Domain-separated preimages of the tree hash. -/
inductive TP where
  | leaf (i : ℕ) (v : Option (U × S))
  | node (a b : C)
  deriving DecidableEq

/-- Adversary queries: coins, tree hash, signing by a validator. -/
inductive AIdx where
  | coin (n : ℕ)
  | hash (x : TP U S C)
  | sign (v : U) (m : M)

/-- Answers; a refused signing query answers `none`. -/
def aspec : OracleSpec (AIdx U S C M) := fun
  | .coin n => Fin (n + 1)
  | .hash _ => C
  | .sign _ _ => Option S

/-- Game state: the three parts of the hash table, the adversary's hash queries, and a flag. -/
structure St where
  main : List (TP U S C × C)
  lv : List (TP U S C × C)
  hid : List (TP U S C × C)
  log : List (TP U S C)
  flag : Bool

end Defs

variable {U S C M : Type}

/-- Hash queries. -/
def AIdx.isHash : AIdx U S C M → Prop
  | .hash _ => True
  | _ => False

instance : DecidablePred (AIdx.isHash (U := U) (S := S) (C := C) (M := M)) := fun t => by
  cases t <;> simp only [AIdx.isHash] <;> infer_instance

/-- The empty state. -/
def St.init : St U S C := ⟨[], [], [], [], false⟩

/-- The whole table. -/
def vAll (s : St U S C) : List (TP U S C × C) := s.lv ++ s.hid ++ s.main

/-- The table without the hidden-node entries. -/
def vNoHid (s : St U S C) : List (TP U S C × C) := s.lv ++ s.main

/-- The table without the vote-leaf entries. -/
def vNoLv (s : St U S C) : List (TP U S C × C) := s.hid ++ s.main

/-- A subtree of depth `k` at index `i` holds a vote. -/
def hidden (l : ℕ → Option U) : ℕ → ℕ → Bool
  | 0, i => (l i).isSome
  | k + 1, i => hidden l k (2 * i) || hidden l k (2 * i + 1)

/-- A query contains a valid vote on `(h, B)` by a validator of `QQ = Q₀ ∪ Q₁`. -/
def badPt [DecidableEq U] (QQ : Finset U) (ok : U → S → Bool) : TP U S C → Bool
  | .leaf _ (some (v, σ)) => decide (v ∈ QQ) && ok v σ
  | _ => false

variable [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M] [SampleableType C]

/-- The adversary's oracles. `vw` is the table a hash query reads; `fl` raises the flag. A fresh
answer goes to `main`; every hash query is logged. Signing refuses the vote message `mstar`. -/
def aImpl (sg : U → M → ProbComp S) (mstar : M) (vw : St U S C → List (TP U S C × C))
    (fl : St U S C → TP U S C → Bool) :
    QueryImpl (aspec U S C M) (StateT (St U S C) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash x => StateT.mk fun s =>
      match lk (vw s) x with
      | some c => pure (c, { s with log := x :: s.log, flag := s.flag || fl s x })
      | none => do
          let c ← $ᵗ C
          pure (c, ⟨(x, c) :: s.main, s.lv, s.hid, x :: s.log, s.flag || fl s x⟩)
  | .sign v m => StateT.mk fun s =>
      if m = mstar then pure (none, s) else do
        let σ ← sg v m
        pure (some σ, s)

/-- The real adversary oracles: the whole table, no flag. -/
abbrev cImpl (sg : U → M → ProbComp S) (mstar : M) :=
  aImpl (C := C) sg mstar vAll (fun _ _ => false)

/-- The challenger's lazy evaluation of `H` at a non-vote point: such a point is never in `lv`. -/
def hEval (x : TP U S C) (s : St U S C) : ProbComp (C × St U S C) :=
  match lk (vNoLv s) x with
  | some c => pure (c, s)
  | none => do
      let c ← $ᵗ C
      pure (c, { s with main := (x, c) :: s.main })

/-- Digest of an absent-only subtree of depth `k` at index `i`, through `H`. -/
def pubDig : ℕ → ℕ → St U S C → ProbComp (C × St U S C)
  | 0, i, s => hEval (.leaf i none) s
  | k + 1, i, s => do
      let z₁ ← pubDig k (2 * i) s
      let z₂ ← pubDig k (2 * i + 1) z₁.2
      hEval (.node z₁.1 z₂.1) z₂.2

/-- First phase of certification: the digests of all maximal absent-only subtrees, keyed by
`(depth, index)`. -/
def pubPhase (l : ℕ → Option U) :
    ℕ → ℕ → St U S C → ProbComp (List ((ℕ × ℕ) × C) × St U S C)
  | 0, i, s =>
      if hidden l 0 i then pure ([], s) else do
        let z ← pubDig 0 i s
        pure ([((0, i), z.1)], z.2)
  | k + 1, i, s =>
      if hidden l (k + 1) i then do
        let z₁ ← pubPhase l k (2 * i) s
        let z₂ ← pubPhase l k (2 * i + 1) z₁.2
        pure (z₁.1 ++ z₂.1, z₂.2)
      else do
        let z ← pubDig (k + 1) i s
        pure ([((k + 1, i), z.1)], z.2)

/-- The public digest table as a function. -/
def ptOf [Inhabited C] (L : List ((ℕ × ℕ) × C)) (k i : ℕ) : C := (lk L (k, i)).getD default

/-- Second phase: the hidden nodes bottom-up. `lf i v` makes the digest of vote leaf `i` (of
validator `v`); `nd x` the digest of a hidden node with preimage `x`; a public child's digest is
read from `pt`. -/
def hidP {σ : Type} (l : ℕ → Option U) (pt : ℕ → ℕ → C) (lf : ℕ → U → σ → ProbComp (C × σ))
    (nd : TP U S C → σ → ProbComp (C × σ)) : ℕ → ℕ → σ → ProbComp (C × σ)
  | 0, i, s =>
      match l i with
      | some v => lf i v s
      | none => pure (pt 0 i, s)
  | k + 1, i, s =>
      if hidden l (k + 1) i then do
        let z₁ ← hidP l pt lf nd k (2 * i) s
        let z₂ ← hidP l pt lf nd k (2 * i + 1) z₁.2
        nd (.node z₁.1 z₂.1) z₂.2
      else pure (pt (k + 1) i, s)

/-- `G₀`'s vote leaf: the validator signs the vote, and the digest is `H` at the leaf. -/
def realLeaf (sg : U → M → ProbComp S) (mstar : M) (i : ℕ) (v : U) (s : St U S C) :
    ProbComp (C × St U S C) := do
  let σ ← sg v mstar
  match lk (vAll s) (.leaf i (some (v, σ))) with
  | some d => pure (d, s)
  | none => do
      let d ← $ᵗ C
      pure (d, { s with lv := (.leaf i (some (v, σ)), d) :: s.lv })

/-- `G₁`'s vote leaf: a uniform digest, no vote. -/
def unifLeaf (_ : ℕ) (_ : U) (s : St U S C) : ProbComp (C × St U S C) := do
  let d ← $ᵗ C
  pure (d, s)

/-- A hidden node's digest: `H` at its preimage (a node point, never in `lv`). -/
def realNode (x : TP U S C) (s : St U S C) : ProbComp (C × St U S C) :=
  match lk (vNoLv s) x with
  | some d => pure (d, s)
  | none => do
      let d ← $ᵗ C
      pure (d, { s with hid := (x, d) :: s.hid })

variable {X : Type} [Inhabited C]

/-- Certification with leaf rule `lf` and node rule `nd`: public subtrees, hidden nodes, the
certificate on the root. -/
def certify (l : ℕ → Option U) (k₀ : ℕ) (lf : ℕ → U → St U S C → ProbComp (C × St U S C))
    (nd : TP U S C → St U S C → ProbComp (C × St U S C)) (certX : C → ProbComp X)
    (s : St U S C) : ProbComp (X × St U S C) := do
  let z ← pubPhase l k₀ 0 s
  let w ← hidP l (ptOf z.1) lf nd k₀ 0 z.2
  let x ← certX w.1
  pure (x, w.2)

/-- `G₂`'s certification: the public subtrees through `H`, then a uniform root. -/
def certify₂ (l : ℕ → Option U) (k₀ : ℕ) (certX : C → ProbComp X) (s : St U S C) :
    ProbComp (X × St U S C) := do
  let z ← pubPhase l k₀ 0 s
  let R ← $ᵗ C
  let x ← certX R
  pure (x, z.2)

/-- A two-phase game: `A₁` with oracles `impl₁` from the empty state, the certification, then
`A₂` with oracles `impl₂`. Output: `A₂`'s bit and the final state. -/
def runG {Ta : Type} (impl₁ impl₂ : QueryImpl (aspec U S C M) (StateT (St U S C) ProbComp))
    (cert : St U S C → ProbComp (X × St U S C)) (A₁ : OracleComp (aspec U S C M) Ta)
    (A₂ : Ta → X → OracleComp (aspec U S C M) Bool) : ProbComp (Bool × St U S C) := do
  let z ← (simulateQ impl₁ A₁).run St.init
  let w ← cert z.2
  (simulateQ impl₂ (A₂ z.1 w.1)).run w.2

variable (sg : U → M → ProbComp S) (mstar : M) (k₀ : ℕ) (certX : C → ProbComp X)

/-- **`G₀`** (real): votes signed, every digest through `H`. -/
def G0 {Ta : Type} (l : ℕ → Option U) (A₁ : OracleComp (aspec U S C M) Ta)
    (A₂ : Ta → X → OracleComp (aspec U S C M) Bool) : ProbComp (Bool × St U S C) :=
  runG (cImpl sg mstar) (cImpl sg mstar) (certify l k₀ (realLeaf sg mstar) realNode certX) A₁ A₂

/-- **`G₁`**: vote-leaf digests uniform, no vote; `H` answered lazily everywhere (a query at a
vote preimage, which is `bad`, is not programmed). -/
def G1 {Ta : Type} (l : ℕ → Option U) (A₁ : OracleComp (aspec U S C M) Ta)
    (A₂ : Ta → X → OracleComp (aspec U S C M) Bool) : ProbComp (Bool × St U S C) :=
  runG (cImpl sg mstar) (cImpl sg mstar) (certify l k₀ unifLeaf realNode certX) A₁ A₂

/-- **`G₂`**: a uniform root, no hidden node through `H`. -/
def G2 {Ta : Type} (l : ℕ → Option U) (A₁ : OracleComp (aspec U S C M) Ta)
    (A₂ : Ta → X → OracleComp (aspec U S C M) Bool) : ProbComp (Bool × St U S C) :=
  runG (cImpl sg mstar) (cImpl sg mstar) (certify₂ l k₀ certX) A₁ A₂

end LeanGames.HChain
