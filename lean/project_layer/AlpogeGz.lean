import ArchiveWindows
import WindowToSupply

open AlpogeSimplified.ZetaEngine AlpogeSimplified.Architecture

namespace AlpogeGz

/-- A uniform absolute bound for all real y ≥ 1 at each positive exponent loss. -/
theorem unconditionalGz (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ C * y ^ (1 / 2 + t) :=
  AlpogeAudit.absolute_global_of_windows AlpogeArchive.oneSidedWindows t ht

/-- The exact existential input to the original short project's final theorem. -/
theorem unconditionalSupply : ZetaAutomorphicArakelovSupply :=
  AlpogeAudit.hSup_of_windows AlpogeArchive.oneSidedWindows

end AlpogeGz

#print axioms AlpogeGz.unconditionalGz
#print axioms AlpogeGz.unconditionalSupply
