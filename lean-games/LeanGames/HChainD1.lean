import LeanGames.HChainC

/-!
# `thm:hidden(b)`, the EUF-CMA game and the reduction's plumbing

* `eufExp`: the EUF-CMA experiment of a signature scheme `(kg, sgn, vf)`, shaped as VCV-io's
  `SignatureAlg.unforgeableExperiment`: a key pair from `kg`; the adversary, given the public key,
  runs with uniform coins and a signing oracle that logs every queried message; it wins with a
  valid signature on a message it never queried. `eufAdv` is the winning probability.
* `run_simulateQ_compose`: running a stateful simulation whose handler itself queries oracles, and
  then answering those queries with a second stateful handler, is one simulation on the product
  state.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

/-! ### Composition of stateful handlers -/

section Compose

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ τ α : Type}

/-- The handler on the product state. -/
def composeSt (h₁ : QueryImpl spec (StateT σ (OracleComp spec')))
    (h₂ : QueryImpl spec' (StateT τ ProbComp)) : QueryImpl spec (StateT (σ × τ) ProbComp) :=
  fun t => StateT.mk fun p =>
    (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ h₂ ((h₁ t).run p.1)).run p.2

lemma run_simulateQ_compose (h₁ : QueryImpl spec (StateT σ (OracleComp spec')))
    (h₂ : QueryImpl spec' (StateT τ ProbComp)) (oa : OracleComp spec α) (s : σ) (t : τ) :
    (simulateQ h₂ ((simulateQ h₁ oa).run s)).run t =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (composeSt h₁ h₂) oa).run (s, t) := by
  induction oa using OracleComp.inductionOn generalizing s t with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, composeSt, StateT.run_mk, map_bind,
      bind_map_left]
    refine bind_congr fun r => ?_
    exact ih r.1.1 r.1.2 r.2

end Compose

/-! ### EUF-CMA -/

section EUF

variable {M PK SK S : Type}

/-- Oracles of an EUF-CMA adversary: uniform coins and the signing oracle. -/
abbrev espec (M S : Type) := unifSpec + (M →ₒ S)

/-- The signing oracle on secret key `sk`, logging the queried messages. -/
def eSign (sgn : SK → M → ProbComp S) (sk : SK) :
    QueryImpl (M →ₒ S) (StateT (List M) ProbComp) := fun m =>
  StateT.mk fun log => do
    let σ ← sgn sk m
    pure (σ, m :: log)

/-- The EUF-CMA challenger's oracles: coins passed through, signing logged. -/
def eImpl (sgn : SK → M → ProbComp S) (sk : SK) :
    QueryImpl (espec M S) (StateT (List M) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List M) ProbComp) + eSign sgn sk

variable [DecidableEq M]

/-- **The EUF-CMA experiment.** -/
def eufExp (kg : ProbComp (PK × SK)) (sgn : SK → M → ProbComp S) (vf : PK → M → S → Bool)
    (B : PK → OracleComp (espec M S) (M × S)) : ProbComp Bool := do
  let k ← kg
  let r ← (simulateQ (eImpl sgn k.2) (B k.1)).run []
  pure (vf k.1 r.1.1 r.1.2 && !(r.2.contains r.1.1))

/-- **EUF-CMA advantage**: the probability that `B` forges. -/
noncomputable def eufAdv (kg : ProbComp (PK × SK)) (sgn : SK → M → ProbComp S)
    (vf : PK → M → S → Bool) (B : PK → OracleComp (espec M S) (M × S)) : ℝ≥0∞ :=
  Pr{let b ← eufExp kg sgn vf B}[b = true]

lemma eImpl_liftComp {α : Type} (sgn : SK → M → ProbComp S) (sk : SK) (p : ProbComp α)
    (log : List M) :
    (simulateQ (eImpl sgn sk) (liftComp p (espec M S))).run log = (fun a => (a, log)) <$> p := by
  rw [eImpl, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self]
  simp

lemma eImpl_sign (sgn : SK → M → ProbComp S) (sk : SK) (m : M) (log : List M) :
    (simulateQ (eImpl sgn sk) (liftM ((espec M S).query (Sum.inr m)))).run log =
      (do let σ ← sgn sk m; pure (σ, m :: log)) := by
  rw [eImpl, simulateQ_query]
  simp [eSign]

end EUF

end LeanGames.HChain
