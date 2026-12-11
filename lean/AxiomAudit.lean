import CertTowers
/-! Axiom audit over every theorem declared in a `CertTowers` module.
Prints one line per theorem with its axioms, then a summary line
`AUDIT theorems=<n> nonstandard=<m>`; `m` must be 0. Standard axioms:
`propext`, `Classical.choice`, `Quot.sound`. Anything else (including
`sorryAx` and `Lean.ofReduceBool` from `native_decide`) is reported.
Run: `lake env lean AxiomAudit.lean` -/
open Lean Elab Command

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, ci) in env.constants.map₁.toList do
    if name.isInternalDetail then continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CertTowers).isPrefixOf mod do continue
    if let .thmInfo _ := ci then names := names.push name
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  let mut bad : Nat := 0
  for n in sorted do
    let axs ← liftCoreM <| Lean.collectAxioms n
    let extra := axs.filter (fun a => !standardAxioms.contains a)
    if extra.size > 0 then bad := bad + 1
    logInfo m!"{n}: {axs.toList}{if extra.size > 0 then m!"  NONSTANDARD {extra.toList}" else m!""}"
  logInfo m!"AUDIT theorems={sorted.size} nonstandard={bad}"

#audit_axioms
