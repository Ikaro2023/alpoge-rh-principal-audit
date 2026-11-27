import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace PrincipalConductor

/-- The conductor-one specialization uses one eventual inequality for logarithms.
The auxiliary conductor is bounded by four times the page size times q d. -/
theorem log_height (eps Ct : ℝ) (heps : 0 < eps) (hCt : 1 ≤ Ct) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ N t e q d : ℕ, 0 < N → 0 < t → 0 < q → 0 < d →
      N ≤ 2 ^ (e + 2) * q * d → (2 : ℝ) ^ e ≤ x ^ (4 : ℝ) →
      (t : ℝ) ≤ x ^ Ct → Real.log ((q : ℝ) * d) ≤ x ^ (eps / 4) →
      Real.log ((N : ℝ) * t) ≤ 2 * x ^ (eps / 4) := by
  have hK : 0 < 6 + Ct := by linarith
  have little := (isLittleO_log_rpow_atTop (by positivity : 0 < eps / 4)).bound (inv_pos.mpr hK)
  obtain ⟨x₀, bound⟩ := Filter.eventually_atTop.1 (little.and (Filter.eventually_ge_atTop 2))
  refine ⟨x₀, fun x hx N t e q d hN ht hq hd hcond hpage hheight hqd => ?_⟩
  obtain ⟨hl, hx₂⟩ := bound x hx
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hp : 0 < x ^ (eps / 4) := Real.rpow_pos_of_pos hx₀ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx₁), abs_of_pos hp] at hl
  have habs : (6 + Ct) * Real.log x ≤ x ^ (eps / 4) := by
    rw [inv_mul_eq_div] at hl
    simpa [mul_comm] using (le_div_iff₀ hK).1 hl
  have hfour : (4 : ℝ) ≤ x ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hpage' : (2 : ℝ) ^ (e + 2) ≤ x ^ (6 : ℝ) := calc
    (2 : ℝ) ^ (e + 2) = 4 * (2 : ℝ) ^ e := by rw [pow_add]; ring
    _ ≤ x ^ (2 : ℝ) * x ^ (4 : ℝ) := mul_le_mul hfour hpage (by positivity) (by positivity)
    _ = x ^ (6 : ℝ) := by rw [← Real.rpow_add hx₀]; norm_num
  have hN' : (N : ℝ) ≤ (2 : ℝ) ^ (e + 2) * ((q : ℝ) * d) := by
    rw [← mul_assoc]
    exact_mod_cast hcond
  have hbound : (N : ℝ) * t ≤ x ^ (6 + Ct) * ((q : ℝ) * d) := calc
    _ ≤ ((2 : ℝ) ^ (e + 2) * ((q : ℝ) * d)) * x ^ Ct := mul_le_mul hN' hheight (by positivity) (by positivity)
    _ ≤ (x ^ (6 : ℝ) * ((q : ℝ) * d)) * x ^ Ct := by gcongr
    _ = x ^ (6 + Ct) * ((q : ℝ) * d) := by rw [Real.rpow_add hx₀]; ring
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_mul (Real.rpow_pos_of_pos hx₀ _).ne' (by positivity), Real.log_rpow hx₀] at hlog
  linarith

end PrincipalConductor

