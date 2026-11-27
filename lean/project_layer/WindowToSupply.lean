import ArchiveFixedStripLog
import ContourUpgrade
import SupplyCriterion

open AlpogeSimplified.ZetaEngine AlpogeSimplified.Architecture

namespace AlpogeAudit

/-- The particular zeta ramp admits a uniform absolute bound at every real scale.
The inputs at exponent a are used before the contour is shifted to b > a. -/
theorem absolute_global_of_windows (hw : OneSidedWindows Gz) (t : ℝ) (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1/2+t) := by
  let u : ℝ := min t (1/4)
  let a : ℝ := 1/2 + u/2
  let b : ℝ := 1/2 + u
  have hu : 0 < u := lt_min ht (by norm_num)
  have hu₁ : u ≤ 1/4 := min_le_right _ _
  have hu₂ : u ≤ t := min_le_left _ _
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  obtain ⟨Cw, hwin⟩ := hw a ha (hab.trans hb)
  have hn := zeta_zeroFree_of_windows (by linarith : 0 < a) (hab.trans hb) hwin
  obtain ⟨C, hC, hlog⟩ := logDeriv_fixed_strip_of_windows ha hab hb hwin
  obtain ⟨M, hM, hbound⟩ := AlpogeContour.bound_of_strip (by linarith) hab hb hn hC hlog
  refine ⟨M, hM, fun y hy => (hbound y hy).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hM
  exact Real.rpow_le_rpow_of_exponent_le hy (by dsimp [b]; linarith)

theorem global_of_windows (hw : OneSidedWindows Gz) : GlobalZetaBound := by
  intro t ht
  obtain ⟨M, hM, h⟩ := absolute_global_of_windows hw t ht
  exact ⟨M, hM, fun y hy => (le_abs_self _).trans (h y hy)⟩

theorem hSup_of_windows (hw : OneSidedWindows Gz) : ZetaAutomorphicArakelovSupply :=
  supply_of_global (global_of_windows hw)

end AlpogeAudit

#print axioms AlpogeAudit.hSup_of_windows
