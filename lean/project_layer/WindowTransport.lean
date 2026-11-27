import AlpogeSimplified.ZetaAnalyticEngine

namespace AlpogeArchive

/-- The data remaining after the archive's bounded family has been instantiated
at the principal character. The cutoff and set are allowed to depend on epsilon. -/
def FamilyWindowBound (g : ℝ → ℝ) : Prop :=
  ∃ A eps₁ : ℝ, 0 < eps₁ ∧ ∀ eps : ℝ, 0 < eps → eps < eps₁ →
    ∃ (S : Set ℝ) (x₁ : ℝ),
      (∀ y₀ : ℝ, ∃ Y ≥ y₀, ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (3 / 2 : ℝ) → x ∈ S) ∧
      ∀ x ≥ x₁, x ∈ S → g x ≤ x ^ ((1 : ℝ) / 2 + A * eps)

theorem constant_one_of_family {g : ℝ → ℝ} (family : FamilyWindowBound g)
    (θ : ℝ) (hθ : 1 / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), g y ≤ y ^ θ := by
  obtain ⟨A, eps₁, h₁, fam⟩ := family
  let eps := min (eps₁ / 2) ((θ - 1/2) / (|A| + 1))
  have hd : 0 < |A| + 1 := by positivity
  have he : 0 < eps := lt_min (half_pos h₁) (div_pos (sub_pos.mpr hθ) hd)
  have hsmall := (le_div_iff₀ hd).mp (min_le_right (eps₁ / 2) ((θ - 1/2) / (|A| + 1)))
  have hgap : (1 : ℝ)/2 + A * eps ≤ θ := by
    have hA := mul_le_mul_of_nonneg_right (le_abs_self A) he.le
    change eps * (|A| + 1) ≤ θ - 1/2 at hsmall
    nlinarith
  obtain ⟨S, x₁, hw, hx⟩ := fam eps he (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  intro Y₀
  obtain ⟨Y, hY, hwin⟩ := hw (max (max Y₀ x₁) 1)
  refine ⟨Y, ((le_max_left Y₀ x₁).trans (le_max_left _ _)).trans hY, ?_⟩
  intro y hy
  have hmin := hY.trans hy.1
  calc g y ≤ _ := hx y (((le_max_right Y₀ x₁).trans (le_max_left _ _)).trans hmin)
                   (hwin y hy.1 hy.2)
       _ ≤ y ^ θ := Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans hmin) hgap

theorem oneSidedWindows_of_family {g : ℝ → ℝ} (family : FamilyWindowBound g) :
    AlpogeSimplified.ZetaEngine.OneSidedWindows g := by
  intro θ hθ _
  refine ⟨1, fun Y₀ => ?_⟩
  simpa only [one_mul] using constant_one_of_family family θ hθ Y₀

end AlpogeArchive

#print axioms AlpogeArchive.oneSidedWindows_of_family
