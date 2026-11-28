import Lean
import ConLecheNestedRepro
import ConLecheMutualRepro
import PrincipalizationCertRepro
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods : Array Name := #[`ConLecheNestedRepro, `ConLecheMutualRepro, `PrincipalizationCertRepro]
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

#print axioms ConLecheNestedRepro.sample_cert_nonempty
#print axioms ConLecheNestedRepro.sample_cert_is_blowup
#print axioms ConLecheRepro.sampleTree_nonempty
#print axioms PrincipalizationRepro.witness
