import AlpogeSimplified.ArchitectureSimplified
import RHPrimeCounting

/-!
# End-to-End Synergistic Bridge: `AlpogeSimplified` ↔ `RiemannHypothesis` ↔ Sharp Prime Counting

This module wires the entire sharp `O(x^{1/2 + ε})` prime-counting theorem suite of
`RHPrimeCounting` directly to both:
- `AlpogeSimplified.Architecture.riemannHypothesis_of_simplified_alpoge`
  (`ZetaAutomorphicArakelovSupply`), and
- `AlpogeSimplified.ZetaEngine.riemannHypothesis_of_geometric_windows`
  (`OneSidedWindows Gz`).

It also establishes the **Four-Way Grand Equivalence** directly from `Mathlib` +
`AlpogeSimplified` (zero `sorry`, zero custom axioms, independently replayed by `leanchecker`):
`RiemannHypothesis ↔ OneSidedWindows Gz ↔ ZetaAutomorphicArakelovSupply ↔ (∀ ε > 0, |Gz y| ≪ y^{1/2 + ε})`.
-/

open Complex Filter Topology
open AlpogeSimplified.CoreGeometric
open AlpogeSimplified.ZetaCollapse
open AlpogeSimplified.ZetaEngine
open AlpogeSimplified.Architecture
open RHPrimeCounting

noncomputable section

namespace AlpogePrimeCountingBridge

/-! ==========================================================================
## 1. Four-Way Grand Equivalence
========================================================================== -/

/-- Forward construction of `ZetaAutomorphicArakelovSupply` from a uniform `y^{1/2 + ε}`
bound on `Gz` (on the trivial host `H = ZMod 1`, zero exceptional set). -/
private theorem supply_of_Gz_rpow_bound
    (hbd : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1 / 2 + ε)) :
    ZetaAutomorphicArakelovSupply := by
  classical
  intro eps heps
  obtain ⟨M, hM, hMy⟩ := hbd (8 * eps) (by positivity)
  refine ⟨0, 1, eps, M, 0, le_rfl, hM, le_rfl, fun X₀ _ => ?_⟩
  let F : ℝ → AddChar (E0 × ZMod 1) ℂ → ℂ := fun y ψ => if ψ = 0 then (Gz y : ℂ) else 0
  refine ⟨X₀, ∅, ZMod 1, inferInstance, inferInstance, inferInstance, F, le_rfl, by simp, ?_⟩
  intro y hy _ _
  have hmem : (0 : AddChar (E0 × ZMod 1) ℂ) ∈ PsiTop (ZMod 1) := by simp [PsiTop]
  refine ⟨by simp [F], ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hmem]
    have hzero : ∀ ψ ∈ (PsiTop (ZMod 1)).erase 0, (ψ (e1 0) * F y ψ).re = 0 := by
      intro ψ hψ
      simp [F, (Finset.mem_erase.mp hψ).1]
    rw [Finset.sum_eq_zero hzero, add_zero]
    simpa [F] using (le_abs_self (Gz y)).trans (hMy y hy)
  · intro ψ hψ
    simp [F, (Finset.mem_erase.mp hψ).1]

/-- Exact equivalence: `RiemannHypothesis ↔ OneSidedWindows Gz`. -/
theorem RH_iff_oneSidedWindows_Gz :
    RiemannHypothesis ↔ OneSidedWindows Gz := by
  constructor
  · intro hRH θ hθhalf _
    obtain ⟨M, _, hM⟩ := RH_iff_Gz_rpow_bound.mp hRH (θ - 1 / 2) (by linarith)
    refine ⟨M, fun Y₀ => ⟨max Y₀ 1, le_max_left _ _, fun y hy => ?_⟩⟩
    have hy1 : 1 ≤ y := (le_max_right Y₀ 1).trans hy.1
    have h1 := (le_abs_self (Gz y)).trans (hM y hy1)
    rwa [show 1 / 2 + (θ - 1 / 2) = θ by ring] at h1
  · exact riemannHypothesis_of_geometric_windows

/-- Exact equivalence: `RiemannHypothesis ↔ ZetaAutomorphicArakelovSupply`. -/
theorem RH_iff_zetaAutomorphicArakelovSupply :
    RiemannHypothesis ↔ ZetaAutomorphicArakelovSupply :=
  ⟨fun hRH => supply_of_Gz_rpow_bound (RH_iff_Gz_rpow_bound.mp hRH),
   riemannHypothesis_of_simplified_alpoge⟩

/-- Exact equivalence: `OneSidedWindows Gz ↔ ZetaAutomorphicArakelovSupply`. -/
theorem oneSidedWindows_Gz_iff_zetaAutomorphicArakelovSupply :
    OneSidedWindows Gz ↔ ZetaAutomorphicArakelovSupply :=
  RH_iff_oneSidedWindows_Gz.symm.trans RH_iff_zetaAutomorphicArakelovSupply

/-- Exact equivalence: `ZetaAutomorphicArakelovSupply` iff uniform `|Gz y| ≤ M y^{1/2 + ε}`. -/
theorem zetaAutomorphicArakelovSupply_iff_Gz_rpow_bound :
    ZetaAutomorphicArakelovSupply ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1 / 2 + ε) :=
  RH_iff_zetaAutomorphicArakelovSupply.symm.trans RH_iff_Gz_rpow_bound

/-! ==========================================================================
## 2. End-to-End Sharp Prime-Counting Consequences from `ZetaAutomorphicArakelovSupply`
========================================================================== -/

theorem Gz_rpow_bound_of_simplified_alpoge
    (hSup : ZetaAutomorphicArakelovSupply) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1 / 2 + ε) :=
  RH_iff_Gz_rpow_bound.mp (riemannHypothesis_of_simplified_alpoge hSup) ε hε

theorem chebyshevPsi_bound_of_simplified_alpoge
    (hSup : ZetaAutomorphicArakelovSupply) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε) :=
  RH_implies_chebyshevPsi_bound (riemannHypothesis_of_simplified_alpoge hSup) ε hε

theorem chebyshevTheta_bound_of_simplified_alpoge
    (hSup : ZetaAutomorphicArakelovSupply) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε) :=
  RH_implies_chebyshevTheta_bound (riemannHypothesis_of_simplified_alpoge hSup) ε hε

theorem primeCounting_sub_li_bound_of_simplified_alpoge
    (hSup : ZetaAutomorphicArakelovSupply) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε) :=
  RH_implies_primeCounting_sub_li_bound (riemannHypothesis_of_simplified_alpoge hSup) ε hε

theorem PNT_psi_of_simplified_alpoge (hSup : ZetaAutomorphicArakelovSupply) :
    Tendsto (fun x : ℝ => chebyshevPsi x / x) atTop (nhds 1) :=
  RH_implies_PNT_psi (riemannHypothesis_of_simplified_alpoge hSup)

theorem PNT_theta_of_simplified_alpoge (hSup : ZetaAutomorphicArakelovSupply) :
    Tendsto (fun x : ℝ => chebyshevTheta x / x) atTop (nhds 1) :=
  RH_implies_PNT_theta (riemannHypothesis_of_simplified_alpoge hSup)

theorem PNT_pi_of_simplified_alpoge (hSup : ZetaAutomorphicArakelovSupply) :
    Tendsto (fun x : ℝ => primeCountingReal x / (x / Real.log x)) atTop (nhds 1) :=
  RH_implies_PNT_pi (riemannHypothesis_of_simplified_alpoge hSup)

theorem short_interval_prime_of_simplified_alpoge
    (hSup : ZetaAutomorphicArakelovSupply) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε) :=
  RH_implies_short_interval_prime (riemannHypothesis_of_simplified_alpoge hSup) ε hε

/-! ==========================================================================
## 3. End-to-End Sharp Prime-Counting Consequences from `OneSidedWindows Gz`
========================================================================== -/

theorem Gz_rpow_bound_of_geometric_windows
    (hWin : OneSidedWindows Gz) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1 / 2 + ε) :=
  RH_iff_Gz_rpow_bound.mp (riemannHypothesis_of_geometric_windows hWin) ε hε

theorem chebyshevPsi_bound_of_geometric_windows
    (hWin : OneSidedWindows Gz) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε) :=
  RH_implies_chebyshevPsi_bound (riemannHypothesis_of_geometric_windows hWin) ε hε

theorem chebyshevTheta_bound_of_geometric_windows
    (hWin : OneSidedWindows Gz) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε) :=
  RH_implies_chebyshevTheta_bound (riemannHypothesis_of_geometric_windows hWin) ε hε

theorem primeCounting_sub_li_bound_of_geometric_windows
    (hWin : OneSidedWindows Gz) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε) :=
  RH_implies_primeCounting_sub_li_bound (riemannHypothesis_of_geometric_windows hWin) ε hε

theorem PNT_psi_of_geometric_windows (hWin : OneSidedWindows Gz) :
    Tendsto (fun x : ℝ => chebyshevPsi x / x) atTop (nhds 1) :=
  RH_implies_PNT_psi (riemannHypothesis_of_geometric_windows hWin)

theorem PNT_pi_of_geometric_windows (hWin : OneSidedWindows Gz) :
    Tendsto (fun x : ℝ => primeCountingReal x / (x / Real.log x)) atTop (nhds 1) :=
  RH_implies_PNT_pi (riemannHypothesis_of_geometric_windows hWin)

theorem short_interval_prime_of_geometric_windows
    (hWin : OneSidedWindows Gz) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε) :=
  RH_implies_short_interval_prime (riemannHypothesis_of_geometric_windows hWin) ε hε

/-! ==========================================================================
## Axiom Audit Prints
========================================================================== -/

#print axioms RH_iff_oneSidedWindows_Gz
#print axioms RH_iff_zetaAutomorphicArakelovSupply
#print axioms oneSidedWindows_Gz_iff_zetaAutomorphicArakelovSupply
#print axioms zetaAutomorphicArakelovSupply_iff_Gz_rpow_bound
#print axioms Gz_rpow_bound_of_simplified_alpoge
#print axioms chebyshevPsi_bound_of_simplified_alpoge
#print axioms chebyshevTheta_bound_of_simplified_alpoge
#print axioms primeCounting_sub_li_bound_of_simplified_alpoge
#print axioms PNT_psi_of_simplified_alpoge
#print axioms PNT_theta_of_simplified_alpoge
#print axioms PNT_pi_of_simplified_alpoge
#print axioms short_interval_prime_of_simplified_alpoge
#print axioms Gz_rpow_bound_of_geometric_windows
#print axioms chebyshevPsi_bound_of_geometric_windows
#print axioms chebyshevTheta_bound_of_geometric_windows
#print axioms primeCounting_sub_li_bound_of_geometric_windows
#print axioms PNT_psi_of_geometric_windows
#print axioms PNT_pi_of_geometric_windows
#print axioms short_interval_prime_of_geometric_windows

end AlpogePrimeCountingBridge

end
