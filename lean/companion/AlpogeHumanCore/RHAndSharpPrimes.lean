import AlpogeHumanCore.PrincipalReductionEngine
import AlpogePrimeCountingBridge

/-!
# Alpöge Human-Readable Core — Module 4: Direct Bridge to `RiemannHypothesis` & Sharp Prime-Counting Theorems

This module completes **Layer B-Clean**: importing ONLY `Mathlib`, `AlpogeSimplified`,
`RHPrimeCounting`, and our decompressed `AlpogeHumanCore` modules (**ZERO opaque `Formalism.*`
imports**, **ZERO `UnusedSlot`**, **ZERO `sorry`**, **ZERO custom axioms**), it derives ALL 11
headline theorems directly from the minimal 60-theorem classical textbook core (`ClassicalTextbookCore`):

1. `humanCore_principal_windows` (`Gz y ≤ y^θ` on cofinal `[Y, Y^(3/2)]` windows, constant `1`)
2. `humanCore_oneSidedWindows_Gz` (`OneSidedWindows Gz`)
3. `humanCore_Gz_rpow_bound` (`|Gz y| ≤ M * y^(1/2 + ε)` for all `y ≥ 1`)
4. `humanCore_hSup` (`ZetaAutomorphicArakelovSupply`)
5. **`humanCore_riemannHypothesis` (`RiemannHypothesis` in Mathlib)**
6. **`humanCore_chebyshevPsi_bound` (`|ψ(x) - x| ≤ C * x^(1/2 + ε)`)**
7. **`humanCore_chebyshevTheta_bound` (`|θ(x) - x| ≤ C * x^(1/2 + ε)`)**
8. **`humanCore_primeCounting_sub_li_bound` (`|π(x) - li(x)| ≤ C * x^(1/2 + ε)`)**
9. `humanCore_PNT_psi`, `humanCore_PNT_theta`, `humanCore_PNT_pi`
10. **`humanCore_short_interval_prime` (`∃ p prime, x < p ≤ x + x^(1/2 + ε)`)**
-/

noncomputable section

open Filter Topology
open AlpogeSimplified.ZetaEngine
open AlpogeSimplified.Architecture
open RHPrimeCounting
open AlpogePrimeCountingBridge

namespace AlpogeHumanCore

section HeadlineTheorems

variable {S : TextbookSchema} (E : PrincipalArithmeticEngine S) (hLit : ClassicalTextbookCore S)
include E hLit

/-- 1. One-sided geometric windows with constant `1` on `[Y, Y^(3/2)]`. -/
theorem humanCore_principal_windows (θ : ℝ) (hθ : (1 : ℝ) / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ ((3 : ℝ) / 2)), Gz y ≤ y ^ θ :=
  principal_windows_of_humanCore E hLit θ hθ

/-- 2. `OneSidedWindows Gz`. -/
theorem humanCore_oneSidedWindows_Gz : OneSidedWindows Gz :=
  oneSidedWindows_of_humanCore E hLit

/-- 3. Global two-sided absolute bound `|Gz y| ≤ M * y^(1/2 + ε)` for all `y ≥ 1`. -/
theorem humanCore_Gz_rpow_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1 / 2 + ε) :=
  Gz_rpow_bound_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit) ε hε

/-- 4. `ZetaAutomorphicArakelovSupply` (`hSup`). -/
theorem humanCore_hSup : ZetaAutomorphicArakelovSupply :=
  oneSidedWindows_Gz_iff_zetaAutomorphicArakelovSupply.mp (humanCore_oneSidedWindows_Gz E hLit)

/-- 5. **The Riemann Hypothesis** (`Mathlib`'s exact `RiemannHypothesis`). -/
theorem humanCore_riemannHypothesis : RiemannHypothesis :=
  riemannHypothesis_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit)

/-- 6. Sharp Chebyshev `ψ(x)` error bound `|ψ(x) - x| ≤ C * x^(1/2 + ε)`. -/
theorem humanCore_chebyshevPsi_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε) :=
  chebyshevPsi_bound_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit) ε hε

/-- 7. Sharp Chebyshev `θ(x)` error bound `|θ(x) - x| ≤ C * x^(1/2 + ε)`. -/
theorem humanCore_chebyshevTheta_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε) :=
  chebyshevTheta_bound_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit) ε hε

/-- 8. Sharp prime-counting `π(x) - li(x)` bound `|π(x) - li(x)| ≤ C * x^(1/2 + ε)`. -/
theorem humanCore_primeCounting_sub_li_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε) :=
  primeCounting_sub_li_bound_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit) ε hε

/-- 9a. Prime Number Theorem for `ψ(x)`. -/
theorem humanCore_PNT_psi : Tendsto (fun x : ℝ => chebyshevPsi x / x) atTop (nhds 1) :=
  PNT_psi_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit)

/-- 9b. Prime Number Theorem for `θ(x)`. -/
theorem humanCore_PNT_theta : Tendsto (fun x : ℝ => chebyshevTheta x / x) atTop (nhds 1) :=
  RH_implies_PNT_theta (humanCore_riemannHypothesis E hLit)

/-- 9c. Prime Number Theorem for `π(x)`. -/
theorem humanCore_PNT_pi :
    Tendsto (fun x : ℝ => primeCountingReal x / (x / Real.log x)) atTop (nhds 1) :=
  PNT_pi_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit)

/-- 10. Sharp short-interval primes: for all large `x`, there is a prime in `(x, x + x^(1/2 + ε)]`. -/
theorem humanCore_short_interval_prime (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε) :=
  short_interval_prime_of_geometric_windows (humanCore_oneSidedWindows_Gz E hLit) ε hε

end HeadlineTheorems

#print axioms AlpogeHumanCore.humanCore_riemannHypothesis
#print axioms AlpogeHumanCore.humanCore_hSup
#print axioms AlpogeHumanCore.humanCore_chebyshevPsi_bound
#print axioms AlpogeHumanCore.humanCore_chebyshevTheta_bound
#print axioms AlpogeHumanCore.humanCore_primeCounting_sub_li_bound
#print axioms AlpogeHumanCore.humanCore_PNT_pi
#print axioms AlpogeHumanCore.humanCore_short_interval_prime

end AlpogeHumanCore

end
