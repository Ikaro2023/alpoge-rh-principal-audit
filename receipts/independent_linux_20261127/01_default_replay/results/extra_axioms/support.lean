import AlpogeSimplified.CoreGeometricLemmas
import AlpogeSimplified.Footnote7NoBehrend
import AlpogeSimplified.ZetaAnalyticEngine
import AlpogeSimplified.ZetaCharacterCollapse
import AlpogeSimplified.ArchitectureSimplified
import RHPrimeCounting
import AlpogePrimeCountingBridge
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods : Array Name := #[`AlpogeSimplified.CoreGeometricLemmas, `AlpogeSimplified.Footnote7NoBehrend, `AlpogeSimplified.ZetaAnalyticEngine, `AlpogeSimplified.ZetaCharacterCollapse, `AlpogeSimplified.ArchitectureSimplified, `RHPrimeCounting, `AlpogePrimeCountingBridge]
  let idxs := mods.filterMap fun m => env.getModuleIdx? m
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if idxs.contains i then names := names.push n
  let mut ax : NameSet := {}
  let mut perMod : Array (Name × Nat) := #[]
  for n in names do
    for a in (← collectAxioms n) do ax := ax.insert a
  for m in mods do
    let some i := env.getModuleIdx? m | logInfo m!"MISSING_MODULE {m}"
    perMod := perMod.push (m, (names.filter fun n => env.getModuleIdxFor? n == some i).size)
  logInfo m!"GROUP_DECLS {names.size} PER_MODULE {perMod.toList}"
  logInfo m!"GROUP_AXIOM_UNION {ax.toList}"

