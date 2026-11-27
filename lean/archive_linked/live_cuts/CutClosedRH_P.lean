import PrincipalSupply
import AlpogeSimplified.ArchitectureSimplified

namespace AlpogeLiveCutP

theorem closedRH : RiemannHypothesis :=
  AlpogeSimplified.Architecture.riemannHypothesis_of_simplified_alpoge PrincipalSupply.hSup

end AlpogeLiveCutP

#print axioms PrincipalSupply.principal_windows
#print axioms PrincipalSupply.absolute_bound
#print axioms PrincipalSupply.hSup
#print axioms AlpogeLiveCutP.closedRH
