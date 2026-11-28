import Mathlib

namespace T6Growth

/-- For nonnegative coefficients, summability at two implies the smoothed
quadratic bound used by the one-sided window criterion. -/
theorem quadratic_of_LSeriesSummable_two (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs₂ : LSeriesSummable (fun n => (a n : ℂ)) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      ∑ n ∈ Finset.range (⌊y⌋₊ + 1), a n * max (y / n - 1) 0 ≤ C * y ^ 2 := by
  let b : ℕ → ℝ := fun n => a n / (n : ℝ) ^ 2
  have hb (n : ℕ) : 0 ≤ b n := div_nonneg (ha n) (sq_nonneg _)
  have hs : Summable b := by
    refine hs₂.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst n
      simp [b]
    · simp [b, hn, Real.norm_eq_abs, abs_of_nonneg (ha n)]
  have htotal : 0 ≤ ∑' n, b n := tsum_nonneg hb
  refine ⟨(∑' n, b n) + 1, by linarith, fun y _ => ?_⟩
  let S := Finset.range (⌊y⌋₊ + 1)
  calc
    ∑ n ∈ S, a n * max (y / n - 1) 0 ≤ ∑ n ∈ S, b n * y ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      have h_ramp : max (y / (n : ℝ) - 1) 0 ≤ (y / n) ^ 2 :=
        max_le (by nlinarith [sq_nonneg (y / (n : ℝ) - 1/2)]) (sq_nonneg _)
      calc
        a n * max (y / n - 1) 0 ≤ a n * (y / n) ^ 2 :=
          mul_le_mul_of_nonneg_left h_ramp (ha n)
        _ = b n * y ^ 2 := by simp only [b, div_pow]; ring
    _ = (∑ n ∈ S, b n) * y ^ 2 := (Finset.sum_mul ..).symm
    _ ≤ ((∑' n, b n) + 1) * y ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        ((hs.sum_le_tsum S (fun n _ => hb n)).trans (le_add_of_nonneg_right zero_le_one))
        (sq_nonneg y)

end T6Growth

#print axioms T6Growth.quadratic_of_LSeriesSummable_two
