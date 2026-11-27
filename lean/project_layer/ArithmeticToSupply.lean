import ArithmeticWindowCore
import WindowToSupply

open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX
open UpperTheory.Top AlpogeSimplified.ZetaEngine AlpogeSimplified.Architecture

namespace AlpogeArchive

/-- The arithmetic interface consumes only the host for the principal character
at width 3/2. The family input is the archive's pre-zero-free theorem. -/
theorem windows_of_top_and_host (top : TopG)
    (host : HostExW (3 / 2) (GChi PChar.one).req) : OneSidedWindows Gz :=
  oneSidedWindows_of_family (family_of_top_and_host top host)

theorem supply_of_top_and_host (top : TopG)
    (host : HostExW (3 / 2) (GChi PChar.one).req) : ZetaAutomorphicArakelovSupply :=
  AlpogeAudit.hSup_of_windows (windows_of_top_and_host top host)

end AlpogeArchive

#print axioms AlpogeArchive.supply_of_top_and_host
