import Lean
import PhyloLean

/-!
Every declaration of the library, private and compiler-generated ones included, uses no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`: in particular no `sorryAx`. Run with `lake env lean scripts/CheckAxioms.lean`; it
fails, listing the offending declarations, otherwise.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`PhyloLean).isPrefixOf mod do continue
    count := count + 1
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.filter (· ∉ allowed)
    unless extra.isEmpty do bad := bad.push (n, extra)
  if bad.isEmpty then
    logInfo m!"{count} declarations of PhyloLean use no axioms beyond propext, Classical.choice, Quot.sound"
  else
    for (n, axs) in bad do logError m!"{n} uses {axs}"
