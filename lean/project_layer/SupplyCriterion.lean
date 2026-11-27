import AlpogeSimplified.ArchitectureSimplified

/-! The forward construction of the short-project supply from a scalar bound. -/

open Filter AlpogeSimplified.CoreGeometric AlpogeSimplified.ZetaCollapse
open AlpogeSimplified.ZetaEngine AlpogeSimplified.Architecture

namespace AlpogeAudit


/-- A one-sided bound at every real scale above one, uniform in that scale. -/
def GlobalZetaBound : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, 1 ≤ y → Gz y ≤ C * y ^ ((1 : ℝ) / 2 + t)


/-- An arbitrary pointwise bound supplies witnesses on the trivial host, with
only the principal component nonzero. No arithmetic twist interpretation is used. -/
theorem supply_of_global (bound : GlobalZetaBound) : ZetaAutomorphicArakelovSupply := by
  classical
  intro eps heps
  obtain ⟨C, hC, hc⟩ := bound (8*eps) (by positivity)
  refine ⟨0, 1, eps, C, 0, le_rfl, hC, le_rfl, ?_⟩
  intro M _
  let F (y : ℝ) (ψ : AddChar (E0 × ZMod 1) ℂ) : ℂ := if ψ = 0 then (Gz y : ℂ) else 0
  refine ⟨M, ∅, ZMod 1, inferInstance, inferInstance, inferInstance, F, le_rfl, by simp, ?_⟩
  intro y hy _ _
  have hmem : (0 : AddChar (E0 × ZMod 1) ℂ) ∈ PsiTop (ZMod 1) := by simp [PsiTop]
  refine ⟨by simp [F], ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hmem]
    have hzero : ∀ ψ ∈ (PsiTop (ZMod 1)).erase 0, (ψ (e1 0) * F y ψ).re = 0 := by
      intro ψ hψ
      simp [F, (Finset.mem_erase.mp hψ).1]
    rw [Finset.sum_eq_zero hzero, add_zero]
    simpa [F] using hc y hy
  · intro ψ hψ
    simp [F, (Finset.mem_erase.mp hψ).1]


end AlpogeAudit

#print axioms AlpogeAudit.supply_of_global
