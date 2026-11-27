import PrincipalDirect
import WindowToSupply

open AlpogeSimplified.ZetaEngine AlpogeSimplified.Architecture

namespace PrincipalSupply

/-- At any exponent above one half, the principal family supplies cofinal
    windows with constant one. -/
theorem principal_windows (θ : ℝ) (hθ : 1 / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), Gz y ≤ y ^ θ :=
  AlpogePrincipalDirect.windows_constant_one θ hθ

/-- The same concrete prime sum admits an absolute bound at every real scale
    from one onward, for each positive exponent loss. -/
theorem absolute_bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ C * y ^ (1 / 2 + t) :=
  AlpogeAudit.absolute_global_of_windows AlpogePrincipalDirect.oneSidedWindows t ht

/-- The exact existential hypothesis of the short project, including its
    exceptional set, host, additive characters, and both uniform bounds. -/
theorem hSup : ZetaAutomorphicArakelovSupply :=
  AlpogeAudit.hSup_of_windows AlpogePrincipalDirect.oneSidedWindows

end PrincipalSupply

#print axioms PrincipalSupply.principal_windows
#print axioms PrincipalSupply.absolute_bound
#print axioms PrincipalSupply.hSup
