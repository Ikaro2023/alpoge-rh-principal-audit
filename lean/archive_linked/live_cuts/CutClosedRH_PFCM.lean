import PrincipalSupply
import AlpogeSimplified.ArchitectureSimplified

namespace AlpogeLiveCutPFCM

theorem closedRH : RiemannHypothesis :=
  AlpogeSimplified.Architecture.riemannHypothesis_of_simplified_alpoge PrincipalSupply.hSup

end AlpogeLiveCutPFCM

#print axioms PrincipalSupply.principal_windows
#print axioms PrincipalSupply.absolute_bound
#print axioms PrincipalSupply.hSup
#print axioms AlpogeLiveCutPFCM.closedRH
