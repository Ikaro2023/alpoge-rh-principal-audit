import AlpogeSimplified.ZetaAnalyticEngine
import Formalism.SharpRestriction.RamificationFrobenius.TotientGaloisClasses.ExplicitFormulaErrorOfHostConditions

noncomputable section
open Formalism.HC

namespace AlpogeArchive

theorem principal_level (y : ℝ) :
    (Level.cyc PChar.one).Gm y = AlpogeSimplified.ZetaEngine.Gz y := by
  classical
  have hempty : (Level.cyc PChar.one).Nt = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨χ, _, hχ⟩ := (Level.mem_ofSub _ _).mp hmem
    have htriv : χ = 1 := DirichletCharacter.level_one χ
    rw [htriv, PChar.of_one] at hχ
    exact hne hχ.symm
  rw [Level.Gm, hempty, Finset.sum_empty, add_zero]
  rfl

end AlpogeArchive

#print axioms AlpogeArchive.principal_level

