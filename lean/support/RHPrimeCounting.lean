import Mathlib
import AlpogeSimplified.ZetaAnalyticEngine

/-!
# Sharp Classical Prime-Counting Consequences of `RiemannHypothesis` in Lean 4.33.1

This completely standalone module (importing only `Mathlib` and `AlpogeSimplified.ZetaAnalyticEngine`)
contains a self-contained analytic number theory engine and proves the sharp `O(x^{1/2 + ε})`
prime-counting consequences of `RiemannHypothesis` with zero `sorry` and zero custom axioms:

1. **Self-contained Zeta Analytic Machinery** (compressing the 12+ analytic upgrade files of
   `SamostatnyHlavniCharakter` + `ArchiveFixedStripLog` + `ContourUpgrade` into one file):
   - Regularized entire function `zetaOne s = (s - 1) ζ(s)` with `zetaOne 1 = 1` and
     `deriv zetaOne 1 = γ`
   - Euler–Maclaurin polynomial growth `zetaGrowth` on `Re(s) > 0`
   - Möbius Dirichlet series bound `zetaInvBound` on `Re(s) > 1`
   - Borel–Carathéodory fixed-strip logarithmic derivative bound `logDeriv_fixed_strip`
     and full vertical-line bound `logDeriv_vertical_line_bound`
   - Rectangular contour residue theorems (`rectInt_simple_pole`, `rectInt_double_pole`)

2. **Exact IFF Characterization of Alpöge's Ramp `Gz`**:
   - `RH_iff_Gz_rpow_bound`:
     `RiemannHypothesis ↔ ∀ ε > 0, ∃ M ≥ 0, ∀ y ≥ 1, |Gz y| ≤ M * y ^ (1 / 2 + ε)`

3. **Sharp Chebyshev `ψ(x)` Bound under RH** (via the finite-difference Perron contour shift on `ψ₁`):
   - `RH_implies_chebyshevPsi_bound`:
     `RiemannHypothesis → ∀ ε > 0, ∃ C ≥ 0, ∀ x ≥ 2, |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε)`

4. **Sharp Chebyshev `θ(x)` Bound under RH** (via unconditional prime-power tail):
   - `RH_implies_chebyshevTheta_bound`:
     `RiemannHypothesis → ∀ ε > 0, ∃ C ≥ 0, ∀ x ≥ 2, |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε)`

5. **Sharp Prime-Counting `π(x) - li(x)` Bound under RH** (via exact Abel summation + IBP):
   - `RH_implies_primeCounting_sub_li_bound`:
     `RiemannHypothesis → ∀ ε > 0, ∃ C ≥ 0, ∀ x ≥ 2, |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε)`

6. **Prime Number Theorem & Short-Interval Primes under RH**:
   - `RH_implies_PNT_psi`, `RH_implies_PNT_theta`, `RH_implies_PNT_pi`
   - `RH_implies_short_interval_prime`
-/

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open Complex MeasureTheory Set Filter Topology Metric
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

noncomputable section

namespace RHPrimeCounting

/-! ==========================================================================
## Section 0: Core Arithmetic Definitions & Elementary Helpers
========================================================================== -/

/-- Chebyshev's second prime-counting function `ψ(x) = ∑_{1 ≤ n ≤ x} Λ(n)`. -/
def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n

/-- Smoothed first integral `ψ₁(x) = ∑_{1 ≤ n ≤ x} Λ(n) (x - n)`. -/
def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - n)

/-- Chebyshev's first prime-counting function `θ(x) = ∑_{p ≤ x, p prime} log p`. -/
def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p

/-- Real-valued prime-counting function `π(x) = #{p ≤ x : p prime}`. -/
def primeCountingReal (x : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ)

/-- Offset logarithmic integral `li(x) = ∫_2^x dt / log t`. -/
def logIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Alpöge's geometric von Mangoldt ramp sum `Sz(y) = ∑_{1 ≤ n ≤ y} Λ(n) (y/n - 1)`. -/
def Sz (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n * (y / n - 1)

private abbrev pt (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

private lemma continuous_pt_horiz (y : ℝ) : Continuous (fun x : ℝ => pt x y) :=
  Complex.continuous_ofReal.add continuous_const

private lemma continuous_pt_vert (x : ℝ) : Continuous (fun y : ℝ => pt x y) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnotriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  linarith [hRH s hz hnotriv hs1]

private lemma integrable_tsum_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : ℕ → α → ℝ} (hφ : ∀ n, Integrable (φ n) μ) (h0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ φ n x)
    (hsx : ∀ x, Summable (fun n => φ n x)) (hs : Summable fun n => ∫ x, φ n x ∂μ) :
    Integrable (fun x => ∑' n, φ n x) μ := by
  have hall : ∀ᵐ x ∂μ, ∀ n, 0 ≤ φ n x := ae_all_iff.mpr h0
  have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (φ n x)) μ :=
    fun n => (hφ n).aemeasurable.ennreal_ofReal
  have hmeas : AEMeasurable (fun x => ∑' n, ENNReal.ofReal (φ n x)) μ :=
    AEMeasurable.tsum hm
  have hlin : ∫⁻ x, ∑' n, ENNReal.ofReal (φ n x) ∂μ = ENNReal.ofReal (∑' n, ∫ x, φ n x ∂μ) := by
    rw [lintegral_tsum hm,
      ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (h0 n)) hs]
    exact tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (hφ n) (h0 n)).symm
  have hint := integrable_toReal_of_lintegral_ne_top hmeas (by rw [hlin]; exact ENNReal.ofReal_ne_top)
  refine hint.congr ?_
  filter_upwards [hall] with x hx
  rw [← ENNReal.ofReal_tsum_of_nonneg hx (hsx x), ENNReal.toReal_ofReal (tsum_nonneg hx)]

/-! ==========================================================================
## Section 1: Regularized `zetaOne`, `zetaGrowth`, and `zetaInvBound`
========================================================================== -/

/-- Entire regularization `(s - 1) * ζ(s)` with removable singularity filled by `1` at `s = 1`. -/
def zetaOne : ℂ → ℂ :=
  Function.update (fun z => (z - 1) * riemannZeta z) 1 1

private lemma zetaOne_eq_mul {s : ℂ} (hs : s ≠ 1) :
    zetaOne s = (s - 1) * riemannZeta s := by
  simp [zetaOne, hs]

private lemma zetaOne_one : zetaOne 1 = 1 := by
  simp [zetaOne]

private lemma differentiable_zetaOne : Differentiable ℂ zetaOne := by
  rw [← differentiableOn_univ,
    ← differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
  refine ⟨fun z hz => ?_, by simpa only [zetaOne, continuousAt_update_same] using riemannZeta_residue_one⟩
  have hz1 : z ≠ 1 := by simpa using hz
  apply DifferentiableAt.differentiableWithinAt
  refine ((differentiableAt_id.sub (differentiableAt_const 1)).mul
    (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with w hw using zetaOne_eq_mul hw

private lemma deriv_zetaOne_one : deriv zetaOne 1 = Real.eulerMascheroniConstant := by
  have hd : HasDerivAt zetaOne (deriv zetaOne 1) 1 := (differentiable_zetaOne 1).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine tendsto_nhds_unique hd (tendsto_riemannZeta_sub_one_div.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [slope_def_field, zetaOne_eq_mul hs, zetaOne_one]
  field_simp

private lemma deriv_zetaOne_eq {s : ℂ} (hs : s ≠ 1) :
    deriv zetaOne s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  have hev : zetaOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw using zetaOne_eq_mul hw
  have hd : HasDerivAt (fun w => (w - 1) * riemannZeta w)
      ((1 : ℂ) * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
  rw [hev.deriv_eq, hd.deriv]
  ring

private lemma logDeriv_riemannZeta_eq_neg_inv_add {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    deriv riemannZeta s / riemannZeta s = -(s - 1)⁻¹ + deriv zetaOne s / zetaOne s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [deriv_zetaOne_eq hs, zetaOne_eq_mul hs]
  field_simp [hs1, hz]
  ring

private lemma zetaOne_ne_zero_iff {s : ℂ} :
    zetaOne s ≠ 0 ↔ (s = 1 ∨ riemannZeta s ≠ 0) := by
  by_cases hs : s = 1
  · subst hs; simp [zetaOne_one]
  · rw [zetaOne_eq_mul hs]
    exact ⟨fun h => Or.inr (fun hz => h (by rw [hz, mul_zero])),
      fun h => h.elim (fun h1 => absurd h1 hs) (mul_ne_zero (sub_ne_zero.mpr hs))⟩

/-! ### Euler–Maclaurin `Dz` Representation and `zetaGrowth` -/

private lemma cpow_sub_eq_integral' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℂ} (hs : s ≠ 0) :
    (x : ℂ) ^ (-s) - (y : ℂ) ^ (-s) = s * ∫ t in x..y, (t : ℂ) ^ (-s - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]; intro h; exact absurd h.1 (not_le.mpr hx)
  have hr : (-s - 1) ≠ -1 := by intro h; apply hs; linear_combination -h
  have hs' : -s ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
  have e : -s - 1 + 1 = -s := by ring
  rw [e, mul_div_assoc', eq_div_iff hs']
  ring

private lemma norm_cpow_sub_le_point {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxa : x ≤ a + 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hxpos : 0 < x := lt_of_lt_of_le ha hax
  rw [cpow_sub_eq_integral' hxpos hxa hs0, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hC : ∀ t ∈ Set.uIoc x (a + 1), ‖(t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le hxa] at ht
    have hta : a ≤ t := le_trans hax ht.1.le
    have ht0 : 0 < t := lt_of_lt_of_le ha hta
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos ha hta (by linarith)
  calc ‖∫ t in x..(a + 1), (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) * |a + 1 - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ a ^ (-s.re - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
        rw [abs_of_nonneg (by linarith)]; linarith
    _ = a ^ (-s.re - 1) := mul_one _

private def eint (s : ℂ) (a : ℝ) : ℂ :=
  ∫ x in a..(a + 1), ((x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s))

private lemma norm_eint_le {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ‖eint s a‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  unfold eint
  have hC : ∀ x ∈ Set.uIoc a (a + 1),
      ‖((x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s))‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    exact norm_cpow_sub_le_point ha hx.1.le hx.2 hs
  calc _ ≤ ‖s‖ * a ^ (-s.re - 1) * |a + 1 - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ = _ := by rw [show a + 1 - a = 1 by ring, abs_one, mul_one]

private lemma d_eq {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (a : ℂ) ^ (1 - s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s) - (s - 1) * ((a + 1 : ℝ) : ℂ) ^ (-s) =
      (s - 1) * eint s a := by
  unfold eint
  by_cases hs1 : s = 1
  · subst hs1; simp
  have h0 : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  have hr : -s ≠ -1 := by intro h; apply hs1; linear_combination -h
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) MeasureTheory.volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    integral_cpow (Or.inr ⟨hr, h0⟩), intervalIntegral.integral_const]
  have e : -s + 1 = 1 - s := by ring
  rw [e]
  have hs' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

private def dz (s : ℂ) (n : ℕ) : ℂ :=
  (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - ((((n : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (1 - s) -
    (s - 1) * ((((n : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s)

private def Dz (s : ℂ) : ℂ := ∑' n, dz s n

private lemma summable_shift {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma norm_dz_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖dz s n‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dz, d_eq ha s, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_eint_le ha hs) (norm_nonneg _)

private lemma summable_norm_dz {s : ℂ} (hs : 0 < s.re) : Summable (fun n => ‖dz s n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_dz_le hs n)
    ((summable_shift (by linarith : -s.re - 1 < -1)).mul_left _)

private lemma Dz_differentiableOn : DifferentiableOn ℂ Dz {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0' : 0 < s0.re := hs0
  let U : Set ℂ := {s | s0.re / 2 < s.re} ∩ Metric.ball s0 1
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hmem : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, Metric.mem_ball_self one_pos⟩
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun s => dz s n) U := by
    intro n
    apply Differentiable.differentiableOn
    intro s
    have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ((n : ℝ) + 1) ≠ 0)
    have h2 : ((((n : ℝ) + 1) + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : ((n : ℝ) + 1 + 1) ≠ 0)
    unfold dz
    refine (DifferentiableAt.sub ?_ ?_).sub ((differentiableAt_id.sub_const 1).mul ?_)
    · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl h1)
    · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl h2)
    · exact differentiableAt_id.neg.const_cpow (Or.inl h2)
  have hbound : ∀ n : ℕ, ∀ s ∈ U,
      ‖dz s n‖ ≤ (‖s0‖ + 1 + 1) * (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1) := by
    intro n s hs
    have hre : s0.re / 2 < s.re := hs.1
    have hd : ‖s - s0‖ < 1 := by
      have := hs.2; rwa [Metric.mem_ball, dist_eq_norm] at this
    have hpos : 0 < s.re := by linarith
    have hsR : ‖s‖ ≤ ‖s0‖ + 1 := by linarith [norm_sub_norm_le s s0]
    have hs1 : ‖s - 1‖ ≤ ‖s0‖ + 1 + 1 := by
      have := norm_sub_le s 1; rw [norm_one] at this; linarith
    have hp : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)
    calc ‖dz s n‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := norm_dz_le hpos n
      _ ≤ (‖s0‖ + 1 + 1) * (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1) := by gcongr
  have hsum : Summable (fun n : ℕ =>
      (‖s0‖ + 1 + 1) * (‖s0‖ + 1) * ((n : ℝ) + 1) ^ (-(s0.re / 2) - 1)) :=
    (summable_shift (by linarith)).mul_left _
  have hD : DifferentiableOn ℂ (fun s => ∑' n, dz s n) U :=
    differentiableOn_tsum_of_summable_norm hsum hdiff hU hbound
  exact (hD.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

private lemma partial_dz (s : ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, dz s i =
      1 - (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) -
        (s - 1) * ∑ i ∈ Finset.range N, ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [dz]; push_cast; ring

private lemma zetaOne_eq_sub_Dz_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (s - 1) * riemannZeta s = s - Dz s := by
  have hs0 : 0 < s.re := by linarith
  have hsum : Summable (dz s) := (summable_norm_dz hs0).of_norm
  have hf : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; exact hf.hasSum
  have hG : HasSum (fun i : ℕ => ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s)) (riemannZeta s - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hz
    have e : ∀ i : ℕ, ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s) = 1 / (((i + 1 : ℕ) : ℂ) + 1) ^ s := by
      intro i
      have : ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) = (((i + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [this, cpow_neg, one_div]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_cpow, div_one] at h1
    rw [show (fun i : ℕ => ((((i : ℝ) + 1) + 1 : ℝ) : ℂ) ^ (-s)) =
        (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s) from funext e]
    exact h1
  have hc : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hN : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hN
    refine this.congr fun N => ?_
    simp only [Function.comp]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp
  have hD : Tendsto (fun N => ∑ i ∈ Finset.range N, dz s i) atTop (𝓝 (Dz s)) :=
    hsum.hasSum.tendsto_sum_nat
  have hR : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, dz s i) atTop
      (𝓝 (1 - 0 - (s - 1) * (riemannZeta s - 1))) := by
    have := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).sub hc).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => s - 1) atTop (𝓝 (s - 1))).mul hG.tendsto_sum_nat)
    exact this.congr fun N => (partial_dz s N).symm
  rw [tendsto_nhds_unique hD hR]; ring

private lemma zetaOne_eq_sub_Dz {s : ℂ} (hs : 0 < s.re) : zetaOne s = s - Dz s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ zetaOne {z : ℂ | 0 < z.re} :=
    differentiable_zetaOne.differentiableOn.analyticOnNhd hU
  have hG : AnalyticOnNhd ℂ (fun z => z - Dz z) {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.sub Dz_differentiableOn).analyticOnNhd hU
  have heq : zetaOne =ᶠ[𝓝 (2 : ℂ)] (fun z => z - Dz z) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    rw [zetaOne_eq_mul hz1, zetaOne_eq_sub_Dz_of_one_lt_re hz]
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) heq hs

private lemma rpow_step_le {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    (x + 1) ^ (-σ - 1) ≤ (x ^ (-σ) - (x + 1) ^ (-σ)) / σ := by
  have ha : 0 < x + 1 := by linarith
  have hy : 0 < x / (x + 1) := div_pos hx ha
  have hlog : Real.log (x / (x + 1)) ≤ x / (x + 1) - 1 := Real.log_le_sub_one_of_pos hy
  have hexp : 1 + σ / (x + 1) ≤ (x / (x + 1)) ^ (-σ) := by
    rw [Real.rpow_def_of_pos hy]
    have h1 := Real.add_one_le_exp (Real.log (x / (x + 1)) * (-σ))
    have h2 : σ / (x + 1) ≤ Real.log (x / (x + 1)) * (-σ) := by
      have e : σ / (x + 1) = (x / (x + 1) - 1) * (-σ) := by field_simp; ring
      rw [e]; exact mul_le_mul_of_nonpos_right hlog (by linarith)
    linarith
  have hA := Real.rpow_pos_of_pos ha (-σ)
  have hsplit : x ^ (-σ) = (x + 1) ^ (-σ) * (x / (x + 1)) ^ (-σ) := by
    rw [Real.div_rpow hx.le ha.le]; field_simp
  have hm1 : (x + 1) ^ (-σ - 1) = (x + 1) ^ (-σ) / (x + 1) := by
    rw [Real.rpow_sub ha, Real.rpow_one]
  rw [le_div_iff₀ hσ, hm1, hsplit]
  have hmul : (x + 1) ^ (-σ) * (σ / (x + 1)) ≤ (x + 1) ^ (-σ) * ((x / (x + 1)) ^ (-σ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  calc (x + 1) ^ (-σ) / (x + 1) * σ = (x + 1) ^ (-σ) * (σ / (x + 1)) := by ring
    _ ≤ (x + 1) ^ (-σ) * ((x / (x + 1)) ^ (-σ) - 1) := hmul
    _ = (x + 1) ^ (-σ) * (x / (x + 1)) ^ (-σ) - (x + 1) ^ (-σ) := by ring

private lemma sum_range_rpow_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have hS : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) ^ (-σ - 1) ≤
      1 + (1 - ((N : ℝ) + 1) ^ (-σ)) / σ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hk := rpow_step_le (x := (N : ℝ) + 1) (by positivity) hσ
      push_cast
      have e : (1 - ((N : ℝ) + 1) ^ (-σ)) / σ +
          (((N : ℝ) + 1) ^ (-σ) - ((N : ℝ) + 1 + 1) ^ (-σ)) / σ =
          (1 - ((N : ℝ) + 1 + 1) ^ (-σ)) / σ := by ring
      linarith
  rcases n with _ | N
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · refine (hS N).trans ?_
    have h0 : 0 ≤ ((N : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have : (1 - ((N : ℝ) + 1) ^ (-σ)) / σ ≤ 1 / σ :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    linarith

private lemma tsum_rpow_le {σ : ℝ} (hσ : 0 < σ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ - 1) ≤ 1 + 1 / σ :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_range_rpow_le hσ)

/-- Unconditional polynomial upper bound for `ζ(s)` on `Re(s) > 0`. -/
theorem zetaGrowth (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re) := by
  have hD : ‖Dz s‖ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) := by
    have hC : 0 ≤ ‖s - 1‖ * ‖s‖ := by positivity
    calc ‖∑' n, dz s n‖ ≤ ∑' n, ‖dz s n‖ := norm_tsum_le_tsum_norm (summable_norm_dz hs)
      _ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) := by
        refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun n => ?_
        calc ∑ i ∈ Finset.range n, ‖dz s i‖
            ≤ ∑ i ∈ Finset.range n, ‖s - 1‖ * ‖s‖ * ((i : ℝ) + 1) ^ (-s.re - 1) :=
              Finset.sum_le_sum fun i _ => norm_dz_le hs i
          _ = ‖s - 1‖ * ‖s‖ * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-s.re - 1) := by
              rw [Finset.mul_sum]
          _ ≤ ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) :=
              mul_le_mul_of_nonneg_left (sum_range_rpow_le hs n) hC
  have hne : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hpos : 0 < ‖s - 1‖ := norm_pos_iff.2 hne
  have hz : riemannZeta s = (s - Dz s) / (s - 1) := by
    have h1 := zetaOne_eq_sub_Dz hs
    rw [zetaOne_eq_mul hs1] at h1
    field_simp [hne]; linear_combination h1
  rw [hz, norm_div, div_le_iff₀ hpos]
  have hs' : ‖s‖ ≤ ‖s - 1‖ + 1 := by simpa using norm_add_le (s - 1) 1
  calc ‖s - Dz s‖ ≤ ‖s‖ + ‖Dz s‖ := norm_sub_le _ _
    _ ≤ (‖s - 1‖ + 1) + ‖s - 1‖ * ‖s‖ * (1 + 1 / s.re) := add_le_add hs' hD
    _ = (1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re)) * ‖s - 1‖ := by field_simp

/-- Unconditional lower bound for `‖ζ(s)‖` (upper bound on `‖ζ(s)‖⁻¹`) on `Re(s) > 1`. -/
theorem zetaInvBound (s : ℂ) (hs : 1 < s.re) :
    ‖riemannZeta s‖⁻¹ ≤ s.re / (s.re - 1) := by
  have hL := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hL
  have hinv := eq_inv_of_mul_eq_one_right hL
  rw [← norm_inv, ← hinv]
  have hσ : 0 < s.re - 1 := by linarith
  have hnorm1 : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) s (n + 1)‖ = ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) := by
    intro n
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero n)]
    simp only [Pi.one_apply, norm_one]; push_cast
    rw [show -(s.re - 1) - 1 = -s.re by ring, Real.rpow_neg (by positivity), one_div]
  have hnormμ : ∀ n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
      ‖LSeries.term (1 : ℕ → ℂ) s n‖ := fun n => by
    refine LSeries.norm_term_le s ?_
    simp only [Pi.one_apply, norm_one, Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hs1 : Summable fun n => ‖LSeries.term (1 : ℕ → ℂ) s n‖ := by
    rw [← summable_nat_add_iff 1]
    simpa only [hnorm1] using summable_shift (by linarith : -(s.re - 1) - 1 < -1)
  have hsμ : Summable fun n => ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnormμ hs1
  calc ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖
      ≤ ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsμ
    _ ≤ ∑' n, ‖LSeries.term (1 : ℕ → ℂ) s n‖ := Summable.tsum_le_tsum hnormμ hsμ hs1
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) := by
        rw [hs1.tsum_eq_zero_add]
        simp only [LSeries.term_zero, norm_zero, zero_add, hnorm1]
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_le hσ
    _ = s.re / (s.re - 1) := by field_simp; ring

/-! ==========================================================================
## Section 2: Borel–Carathéodory Fixed-Strip Log-Derivative Bound
========================================================================== -/

private lemma exists_log_on_ball {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hne : ∀ z ∈ ball z₀ R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g z₀ = 0 ∧ (∀ z ∈ ball z₀ R, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ ball z₀ R, f z = f z₀ * Complex.exp (g z) := by
  have hopen : IsOpen (ball z₀ R) := isOpen_ball
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball z₀ R) :=
    (hf.deriv hopen).div hf hne
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  refine ⟨fun z => G z - G z₀, by simp, fun z hz => (hG z hz).sub_const _, ?_⟩
  have hk : ∀ z ∈ ball z₀ R, HasDerivAt (fun w => f w * Complex.exp (-(G w - G z₀))) 0 z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hgz : HasDerivAt (fun w => -(G w - G z₀)) (-(deriv f z / f z)) z :=
      ((hG z hz).sub_const _).neg
    have h := hfz.mul hgz.cexp
    have h0 : deriv f z * Complex.exp (-(G z - G z₀)) +
        f z * (Complex.exp (-(G z - G z₀)) * -(deriv f z / f z)) = 0 := by
      have h1 := hne z hz; field_simp; ring
    exact h0 ▸ h
  intro z hz
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self (pos_of_mem_ball hz)
  have hconst := hopen.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected
    (fun w hw => (hk w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hk w hw).deriv) hz hz₀
  simp only [sub_self, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma logDeriv_on_inner_disk {f : ℂ → ℂ} {z₀ z : ℂ} {R d M : ℝ}
    (hd : 0 < d) (hz : dist z z₀ + 2 * d ≤ R) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall z₀ R))
    (hne : ∀ w ∈ closedBall z₀ R, f w ≠ 0)
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) :
    ‖deriv f z / f z‖ ≤ (2 * R / d / d) * (1 + Real.log M) := by
  have hR : 0 < R := by linarith [dist_nonneg (x := z) (y := z₀)]
  obtain ⟨g, hg0, hgd, hgf⟩ := exists_log_on_ball (hf.mono ball_subset_closedBall)
    (fun w hw => hne w (ball_subset_closedBall hw))
  have hf0 : 0 < ‖f z₀‖ := norm_pos_iff.2 (hne z₀ (mem_closedBall_self hR.le))
  let A := 1 + Real.log M
  have hA : 0 < A := by dsimp [A]; linarith [Real.log_nonneg hM]
  have hre (w : ℂ) (hw : w ∈ ball z₀ R) : (g w).re ≤ A := by
    have h1 := hbound w (ball_subset_closedBall hw)
    rw [hgf w hw, norm_mul, Complex.norm_exp, mul_comm M] at h1
    have h2 := (mul_le_mul_iff_right₀ hf0).mp h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    dsimp [A]; linarith
  have hshift (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) : z₀ + v ∈ ball z₀ R := by
    simpa [mem_ball, dist_eq_norm] using hv
  have hdiff₀ : DifferentiableOn ℂ (fun v => g (z₀ + v)) (ball 0 R) := fun v hv =>
    ((hgd _ (hshift v hv)).differentiableAt.comp v
      (differentiableAt_id.const_add z₀)).differentiableWithinAt
  have hmaps : Set.MapsTo (fun v => g (z₀ + v)) (ball 0 R) {w | w.re ≤ A} :=
    fun v hv => hre _ (hshift v hv)
  have hsub (w : ℂ) (hw : w ∈ closedBall z d) : dist w z₀ ≤ R - d := by
    have h1 : dist w z ≤ d := hw
    linarith [dist_triangle w z z₀]
  have hdiff : DiffContOnCl ℂ g (ball z d) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hd.ne']
    intro w hw
    exact (hgd w (mem_ball.mpr (by linarith [hsub w hw]))).differentiableAt.differentiableWithinAt
  have hcircle (w : ℂ) (hw : w ∈ sphere z d) : ‖g w‖ ≤ 2 * A * R / d := by
    have ha := hsub w (sphere_subset_closedBall hw)
    obtain ⟨u, rfl⟩ : ∃ u, w = z₀ + u := ⟨w - z₀, by ring⟩
    rw [dist_eq_norm, add_sub_cancel_left] at ha
    have hu : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    calc ‖g (z₀ + u)‖ ≤ 2 * A * ‖u‖ / (R - ‖u‖) :=
          Complex.borelCaratheodory_zero hA hdiff₀ hmaps hR hu (by simpa using hg0)
      _ ≤ 2 * A * R / (R - ‖u‖) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith : ‖u‖ ≤ R) (by positivity)) (by linarith)
      _ ≤ 2 * A * R / d :=
          div_le_div_of_nonneg_left (by positivity) hd (by linarith)
  have hdz := norm_deriv_le_of_forall_mem_sphere_norm_le hd hdiff hcircle
  have hzmem : z ∈ ball z₀ R := mem_ball.mpr (by linarith)
  rw [(hgd z hzmem).deriv] at hdz
  calc ‖deriv f z / f z‖ ≤ 2 * A * R / d / d := hdz
    _ = _ := by dsimp [A]; ring

/-- In any closed strip `[b, 2]` inside a zero-free half-plane `Re(s) > α` (`1/2 ≤ α < b < 1`),
`ζ'/ζ` grows at most logarithmically in `|t|`. -/
theorem logDeriv_fixed_strip {α b : ℝ} (hα : 1 / 2 ≤ α) (hab : α < b) (hb : b < 1)
    (hz : ∀ s : ℂ, α < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, b ≤ σ → σ ≤ 2 → 3 ≤ |t| →
      ‖deriv riemannZeta (pt σ t) / riemannZeta (pt σ t)‖ ≤ C * (1 + Real.log (|t| + 2)) := by
  let d := (b - α) / 4
  let R := 2 - (α + b) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hR : 0 < R := by dsimp [R]; linarith
  have hR' : R < 2 := by dsimp [R]; linarith
  let K := 2 * R / d / d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨K * (1 + Real.log 16), by positivity, ?_⟩
  intro σ t hσ hσ' ht
  let z₀ := pt 2 t
  let z := pt σ t
  have hcoords : z₀.re = 2 ∧ z₀.im = t := by simp [z₀, pt]
  have hdist : dist z z₀ = 2 - σ := by
    rw [dist_eq_norm]
    have hsub : z - z₀ = ((σ - 2 : ℝ) : ℂ) := by push_cast; dsimp [z, z₀, pt]; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have hzpos : dist z z₀ + 2 * d ≤ R := by rw [hdist]; dsimp [d, R]; linarith
  have hball (w : ℂ) (hw : w ∈ closedBall z₀ R) :
      α < w.re ∧ 1 / 2 < w.re ∧ 1 ≤ ‖w - 1‖ ∧ ‖w‖ ≤ |t| + 4 := by
    have hn : ‖w - z₀‖ ≤ R := by simpa [dist_eq_norm] using (mem_closedBall.mp hw)
    have hr := (Complex.abs_re_le_norm (w - z₀)).trans hn
    have him := (Complex.abs_im_le_norm (w - z₀)).trans hn
    rw [sub_re, hcoords.1] at hr
    rw [sub_im, hcoords.2] at him
    have hrt := (abs_le.mp hr).1
    have hiw : |t| ≤ |w.im| + |w.im - t| := by
      calc |t| = |w.im + (t - w.im)| := by congr 1; ring
        _ ≤ _ := by simpa [abs_sub_comm t w.im] using abs_add_le w.im (t - w.im)
    have hn1 : |w.im| ≤ ‖w - 1‖ := by simpa using Complex.abs_im_le_norm (w - 1)
    have hn0 : ‖z₀‖ ≤ 2 + |t| := by
      simpa [z₀, pt, norm_mul] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
    have hαw : α < w.re := by dsimp [R] at hrt; linarith
    refine ⟨hαw, by linarith, by linarith, ?_⟩
    calc ‖w‖ = ‖(w - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hneq (w : ℂ) (hw : w ∈ closedBall z₀ R) : w ≠ 1 := by
    have h := (hball w hw).2.2.1; rintro rfl; norm_num at h
  have hnz (w : ℂ) (hw : w ∈ closedBall z₀ R) : riemannZeta w ≠ 0 :=
    hz w (hball w hw).1 (hneq w hw)
  have hu : 1 ≤ |t| + 2 := by linarith
  have hM : 1 ≤ 16 * (|t| + 2) := by linarith
  have hc := zetaInvBound z₀ (by rw [hcoords.1]; norm_num)
  rw [hcoords.1] at hc; norm_num at hc
  have hcpos := norm_pos_iff.mpr (hnz z₀ (mem_closedBall_self hR.le))
  have hcl : 1 ≤ 2 * ‖riemannZeta z₀‖ := by
    calc 1 = ‖riemannZeta z₀‖⁻¹ * ‖riemannZeta z₀‖ := (inv_mul_cancel₀ hcpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hcpos.le
  have hbound (w : ℂ) (hw : w ∈ closedBall z₀ R) :
      ‖riemannZeta w‖ ≤ 16 * (|t| + 2) * ‖riemannZeta z₀‖ := by
    obtain ⟨_, hr2, hn, hn'⟩ := hball w hw
    have hrpos : 0 < w.re := by linarith
    have h1 : 1 / ‖w - 1‖ ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have h2 : 1 / w.re ≤ 2 := (div_le_iff₀ hrpos).2 (by linarith)
    have h3 : ‖w‖ * (1 + 1 / w.re) ≤ (|t| + 4) * 3 := by
      calc ‖w‖ * (1 + 1 / w.re) ≤ ‖w‖ * 3 := by gcongr; linarith
        _ ≤ _ := by gcongr
    calc ‖riemannZeta w‖ ≤ 1 + 1 / ‖w - 1‖ + ‖w‖ * (1 + 1 / w.re) := zetaGrowth w hrpos (hneq w hw)
      _ ≤ 8 * (|t| + 2) := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 8 * (|t| + 2) by positivity) (sub_nonneg.mpr hcl)]
  have hdif : DifferentiableOn ℂ riemannZeta (closedBall z₀ R) :=
    fun w hw => (differentiableAt_riemannZeta (hneq w hw)).differentiableWithinAt
  have hmain := logDeriv_on_inner_disk hd hzpos hM hdif hnz hbound
  have hlog := Real.log_nonneg hu
  rw [Real.log_mul (by norm_num) (by linarith : |t| + 2 ≠ 0)] at hmain
  calc ‖deriv riemannZeta z / riemannZeta z‖ ≤ K * (1 + (Real.log 16 + Real.log (|t| + 2))) := hmain
    _ ≤ K * ((1 + Real.log 16) * (1 + Real.log (|t| + 2))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        nlinarith [mul_nonneg h16 hlog]
    _ = _ := by ring

/-- Full vertical-line logarithmic bound on `Re(s) = b` for ALL `t : ℝ` (combining `|t| ≥ 3`
with compactness on `[-3, 3]`). -/
theorem logDeriv_vertical_line_bound {α b : ℝ} (hα : 1 / 2 ≤ α) (hab : α < b) (hb : b < 1)
    (hz : ∀ s : ℂ, α < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖deriv riemannZeta (pt b t) / riemannZeta (pt b t)‖ ≤ C * (1 + Real.log (|t| + 2)) := by
  obtain ⟨C₁, hC₁, hstrip⟩ := logDeriv_fixed_strip hα hab hb hz
  have hcont : Continuous (fun t : ℝ => ‖deriv riemannZeta (pt b t) / riemannZeta (pt b t)‖) := by
    apply Continuous.norm
    have hU : ∀ t : ℝ, pt b t ≠ 1 := fun t h => by
      have := congrArg Complex.re h; simp [pt] at this; linarith
    have hzd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    have hdz : ContinuousOn (deriv riemannZeta) {w : ℂ | w ≠ 1} :=
      (hzd.deriv isOpen_ne).continuousOn
    have hline : Continuous (fun t : ℝ => pt b t) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine Continuous.div (hdz.comp_continuous hline hU) (hzd.continuousOn.comp_continuous hline hU) ?_
    intro t
    exact hz (pt b t) (by simpa [pt] using hab) (hU t)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-3 : ℝ) 3) hcont.continuousOn
  refine ⟨max C₁ (max M 0), le_max_of_le_right (le_max_right _ _), fun t => ?_⟩
  by_cases ht : 3 ≤ |t|
  · exact (hstrip b t le_rfl (by linarith) ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by linarith [Real.log_nonneg (by linarith [abs_nonneg t] : 1 ≤ |t| + 2)]))
  · push Not at ht
    have hmem : t ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp ht.le
    have h1 := hM t hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    have hlog : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hCpos : 0 ≤ max C₁ (max M 0) := le_max_of_le_right (le_max_right _ _)
    calc ‖deriv riemannZeta (pt b t) / riemannZeta (pt b t)‖
        ≤ M := h1
      _ ≤ max C₁ (max M 0) := le_max_of_le_right (le_max_left _ _)
      _ = max C₁ (max M 0) * 1 := (mul_one _).symm
      _ ≤ max C₁ (max M 0) * (1 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCpos

/-! ==========================================================================
## Section 3: Rectangular Contour Residue Theorems (Simple & Double Pole)
========================================================================== -/

/-- Counterclockwise boundary integral of `g` around `[x0, x1] × [y0, y1]`. -/
def rectInt (g : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x in x0..x1, g (pt x y0)) - (∫ x in x0..x1, g (pt x y1)) +
    I * (∫ y in y0..y1, g (pt x1 y)) - I * (∫ y in y0..y1, g (pt x0 y))

private lemma rectInt_add (f1 f2 : ℂ → ℂ) (x0 x1 y0 y1 : ℝ)
    (hB1 : IntervalIntegrable (fun x : ℝ => f1 (pt x y0)) volume x0 x1)
    (hB2 : IntervalIntegrable (fun x : ℝ => f2 (pt x y0)) volume x0 x1)
    (hT1 : IntervalIntegrable (fun x : ℝ => f1 (pt x y1)) volume x0 x1)
    (hT2 : IntervalIntegrable (fun x : ℝ => f2 (pt x y1)) volume x0 x1)
    (hR1 : IntervalIntegrable (fun y : ℝ => f1 (pt x1 y)) volume y0 y1)
    (hR2 : IntervalIntegrable (fun y : ℝ => f2 (pt x1 y)) volume y0 y1)
    (hL1 : IntervalIntegrable (fun y : ℝ => f1 (pt x0 y)) volume y0 y1)
    (hL2 : IntervalIntegrable (fun y : ℝ => f2 (pt x0 y)) volume y0 y1) :
    rectInt (fun w => f1 w + f2 w) x0 x1 y0 y1 =
      rectInt f1 x0 x1 y0 y1 + rectInt f2 x0 x1 y0 y1 := by
  simp only [rectInt]
  rw [intervalIntegral.integral_add hB1 hB2, intervalIntegral.integral_add hT1 hT2,
    intervalIntegral.integral_add hR1 hR2, intervalIntegral.integral_add hL1 hL2]
  ring

private lemma rectInt_sub (f1 f2 : ℂ → ℂ) (x0 x1 y0 y1 : ℝ)
    (hB1 : IntervalIntegrable (fun x : ℝ => f1 (pt x y0)) volume x0 x1)
    (hB2 : IntervalIntegrable (fun x : ℝ => f2 (pt x y0)) volume x0 x1)
    (hT1 : IntervalIntegrable (fun x : ℝ => f1 (pt x y1)) volume x0 x1)
    (hT2 : IntervalIntegrable (fun x : ℝ => f2 (pt x y1)) volume x0 x1)
    (hR1 : IntervalIntegrable (fun y : ℝ => f1 (pt x1 y)) volume y0 y1)
    (hR2 : IntervalIntegrable (fun y : ℝ => f2 (pt x1 y)) volume y0 y1)
    (hL1 : IntervalIntegrable (fun y : ℝ => f1 (pt x0 y)) volume y0 y1)
    (hL2 : IntervalIntegrable (fun y : ℝ => f2 (pt x0 y)) volume y0 y1) :
    rectInt (fun w => f1 w - f2 w) x0 x1 y0 y1 =
      rectInt f1 x0 x1 y0 y1 - rectInt f2 x0 x1 y0 y1 := by
  simp only [rectInt]
  rw [intervalIntegral.integral_sub hB1 hB2, intervalIntegral.integral_sub hT1 hT2,
    intervalIntegral.integral_sub hR1 hR2, intervalIntegral.integral_sub hL1 hL2]
  ring

private lemma rectRes_ftc_log {γ : ℝ → ℂ} {d : ℂ} {a b : ℝ} (hγ : ∀ t, HasDerivAt γ d t)
    (hs : ∀ t ∈ Set.uIcc a b, γ t ∈ slitPlane) :
    ∫ t in a..b, d / γ t = Complex.log (γ b) - Complex.log (γ a) := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (hγ t).clog_real (hs t ht)) ?_
  exact (continuousOn_const.div hc.continuousOn fun t ht =>
    Complex.slitPlane_ne_zero (hs t ht)).intervalIntegrable

private lemma rectInt_inv_sub (p : ℂ) (x0 x1 y0 y1 : ℝ) (h1 : x0 < p.re) (h2 : p.re < x1)
    (h3 : y0 < p.im) (h4 : p.im < y1) :
    rectInt (fun w => 1 / (w - p)) x0 x1 y0 y1 = 2 * (Real.pi : ℂ) * I := by
  have hH : ∀ c : ℂ, ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) + c) 1 t := fun c t => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const c
  have hV : ∀ c : ℂ, ∀ t : ℝ, HasDerivAt (fun y : ℝ => c + (y : ℂ) * I) I t := fun c t => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add c
  have E1 : ∫ x in x0..x1, 1 / (pt x y0 - p) =
      Complex.log (pt x1 y0 - p) - Complex.log (pt x0 y0 - p) := by
    have h := rectRes_ftc_log (γ := fun x : ℝ => (x : ℂ) + ((y0 : ℂ) * I - p)) (d := 1)
      (a := x0) (b := x1) (hH _)
      (fun t _ => Complex.mem_slitPlane_iff.2 (Or.inr (by intro h'; simp at h'; linarith)))
    simpa only [pt, add_sub_assoc] using h
  have E2 : ∫ x in x0..x1, 1 / (pt x y1 - p) =
      Complex.log (pt x1 y1 - p) - Complex.log (pt x0 y1 - p) := by
    have h := rectRes_ftc_log (γ := fun x : ℝ => (x : ℂ) + ((y1 : ℂ) * I - p)) (d := 1)
      (a := x0) (b := x1) (hH _)
      (fun t _ => Complex.mem_slitPlane_iff.2 (Or.inr (by intro h'; simp at h'; linarith)))
    simpa only [pt, add_sub_assoc] using h
  have E3 : I * ∫ y in y0..y1, 1 / (pt x1 y - p) =
      Complex.log (pt x1 y1 - p) - Complex.log (pt x1 y0 - p) := by
    have h := rectRes_ftc_log (γ := fun y : ℝ => ((x1 : ℂ) - p) + (y : ℂ) * I) (d := I)
      (a := y0) (b := y1) (hV _)
      (fun t _ => Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
    rw [← intervalIntegral.integral_const_mul]
    have e1 : pt x1 y1 - p = ((x1 : ℂ) - p) + (y1 : ℂ) * I := by simp [pt]; ring
    have e0 : pt x1 y0 - p = ((x1 : ℂ) - p) + (y0 : ℂ) * I := by simp [pt]; ring
    rw [e1, e0, ← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [mul_one_div]; congr 1; simp [pt]; ring
  have E4 : I * ∫ y in y0..y1, 1 / (pt x0 y - p) =
      Complex.log (-(pt x0 y1 - p)) - Complex.log (-(pt x0 y0 - p)) := by
    have h := rectRes_ftc_log (γ := fun y : ℝ => -(((x0 : ℂ) - p) + (y : ℂ) * I)) (d := -I)
      (a := y0) (b := y1) (fun t => (hV _ t).neg)
      (fun t _ => Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
    rw [← intervalIntegral.integral_const_mul]
    have e1 : pt x0 y1 - p = ((x0 : ℂ) - p) + (y1 : ℂ) * I := by simp [pt]; ring
    have e0 : pt x0 y0 - p = ((x0 : ℂ) - p) + (y0 : ℂ) * I := by simp [pt]; ring
    rw [e1, e0, ← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    show I * (1 / (pt x0 y - p)) = -I / -(((x0 : ℂ) - p) + (y : ℂ) * I)
    rw [neg_div_neg_eq, mul_one_div]; congr 1; simp [pt]; ring
  have P1 : Complex.log (pt x0 y1 - p) - Complex.log (-(pt x0 y1 - p)) = (Real.pi : ℂ) * I := by
    set z := pt x0 y1 - p
    have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := z) (by simp [z, pt]; linarith)
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, h]
  have P0 : Complex.log (pt x0 y0 - p) - Complex.log (-(pt x0 y0 - p)) = -((Real.pi : ℂ) * I) := by
    set z := pt x0 y0 - p
    have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := z) (by simp [z, pt]; linarith)
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, h]
  unfold rectInt; beta_reduce
  rw [E1, E2, E3, E4]
  linear_combination P1 - P0

/-- Simple-pole rectangular residue theorem. -/
theorem rectInt_simple_pole (g G : ℂ → ℂ) (b p : ℂ) (x0 x1 y0 y1 : ℝ)
    (h1 : x0 < p.re) (h2 : p.re < x1) (h3 : y0 < p.im) (h4 : p.im < y1)
    (hG : DifferentiableOn ℂ G (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1))
    (hg : ∀ w : ℂ, w ≠ p → g w = G w + b / (w - p)) :
    rectInt g x0 x1 y0 y1 = 2 * (Real.pi : ℂ) * I * b := by
  have hGc := hG.continuousOn
  have hG0 : rectInt G x0 x1 y0 y1 = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨x0, y0⟩ ⟨x1, y1⟩ hG
    simpa [rectInt, pt, smul_eq_mul] using h
  have edge : ∀ (γ : ℝ → ℂ) (s t : ℝ), Continuous γ →
      (∀ u ∈ Set.uIcc s t, γ u ∈ Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1) →
      (∀ u ∈ Set.uIcc s t, γ u ≠ p) →
      ∫ u in s..t, g (γ u) = (∫ u in s..t, G (γ u)) + b * ∫ u in s..t, 1 / (γ u - p) := by
    intro γ s t hγ hmem hne
    have hGint : IntervalIntegrable (fun u => G (γ u)) volume s t :=
      (hGc.comp hγ.continuousOn hmem).intervalIntegrable
    have hPint : IntervalIntegrable (fun u => 1 / (γ u - p)) volume s t :=
      (continuousOn_const.div (hγ.continuousOn.sub continuousOn_const)
        (fun u hu => sub_ne_zero.mpr (hne u hu))).intervalIntegrable
    calc ∫ u in s..t, g (γ u)
        = ∫ u in s..t, (G (γ u) + b * (1 / (γ u - p))) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [hg _ (hne u hu), mul_one_div]
      _ = (∫ u in s..t, G (γ u)) + ∫ u in s..t, b * (1 / (γ u - p)) :=
          intervalIntegral.integral_add hGint (hPint.const_mul b)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have eB := edge (fun x => pt x y0) x0 x1 (continuous_pt_horiz y0)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩)
    (fun u _ h => by have := congrArg Complex.im h; simp [pt] at this; linarith)
  have eT := edge (fun x => pt x y1) x0 x1 (continuous_pt_horiz y1)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩)
    (fun u _ h => by have := congrArg Complex.im h; simp [pt] at this; linarith)
  have eR := edge (fun y => pt x1 y) y0 y1 (continuous_pt_vert x1)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩)
    (fun u _ h => by have := congrArg Complex.re h; simp [pt] at this; linarith)
  have eL := edge (fun y => pt x0 y) y0 y1 (continuous_pt_vert x0)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩)
    (fun u _ h => by have := congrArg Complex.re h; simp [pt] at this; linarith)
  have hinv := rectInt_inv_sub p x0 x1 y0 y1 h1 h2 h3 h4
  unfold rectInt at hG0 hinv ⊢
  rw [eB, eT, eR, eL]
  linear_combination hG0 + b * hinv

private lemma rectInt_double_term (a p : ℂ) (x0 x1 y0 y1 : ℝ)
    (h1 : x0 < p.re) (h2 : p.re < x1) (h3 : y0 < p.im) (h4 : p.im < y1) :
    rectInt (fun w => a / (w - p) ^ 2) x0 x1 y0 y1 = 0 := by
  have hprim : ∀ w : ℂ, w ≠ p → HasDerivAt (fun z => -a * (z - p)⁻¹) (a / (w - p) ^ 2) w := by
    intro w hw
    have hwp : w - p ≠ 0 := sub_ne_zero.2 hw
    refine ((((hasDerivAt_id' w).sub_const p).inv hwp).const_mul (-a)).congr_deriv ?_
    field_simp [hwp]
  have horiz : ∀ y : ℝ, y ≠ p.im →
      ∫ x in x0..x1, a / (pt x y - p) ^ 2 =
        (-a * (pt x1 y - p)⁻¹) - (-a * (pt x0 y - p)⁻¹) := fun y hy => by
    have hne : ∀ x : ℝ, pt x y ≠ p := fun x h => hy (by simpa [pt] using congrArg Complex.im h)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -a * (pt t y - p)⁻¹) (fun x _ => ?_) ?_
    · have hh : HasDerivAt (fun t : ℝ => pt t y) 1 x := by
        simpa [pt] using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
      simpa [Function.comp_def] using (hprim _ (hne x)).comp x hh
    · refine (Continuous.div continuous_const
        (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).pow 2)
        (fun x => pow_ne_zero _ (sub_ne_zero.2 (hne x)))).intervalIntegrable _ _
  have vert : ∀ x : ℝ, x ≠ p.re →
      I * ∫ y in y0..y1, a / (pt x y - p) ^ 2 =
        (-a * (pt x y1 - p)⁻¹) - (-a * (pt x y0 - p)⁻¹) := fun x hx => by
    have hne : ∀ y : ℝ, pt x y ≠ p := fun y h => hx (by simpa [pt] using congrArg Complex.re h)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -a * (pt x t - p)⁻¹) (fun y _ => ?_) ?_
    · have hh : HasDerivAt (fun t : ℝ => pt x t) I y := by
        simpa [pt] using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (x : ℂ)
      exact ((hprim _ (hne y)).comp y hh).congr_deriv (mul_comm _ _)
    · refine (continuous_const.mul (Continuous.div continuous_const
        (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).pow 2)
        (fun y => pow_ne_zero _ (sub_ne_zero.2 (hne y))))).intervalIntegrable _ _
  simp only [rectInt]
  rw [horiz y0 (ne_of_lt h3), horiz y1 (ne_of_gt h4), vert x1 (ne_of_gt h2), vert x0 (ne_of_lt h1)]
  ring

/-- Double-pole rectangular residue theorem. -/
theorem rectInt_double_pole (g G : ℂ → ℂ) (a b p : ℂ) (x0 x1 y0 y1 : ℝ)
    (h1 : x0 < p.re) (h2 : p.re < x1) (h3 : y0 < p.im) (h4 : p.im < y1)
    (hG : DifferentiableOn ℂ G (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1))
    (hg : ∀ w : ℂ, w ≠ p → g w = G w + a / (w - p) ^ 2 + b / (w - p)) :
    rectInt g x0 x1 y0 y1 = 2 * (Real.pi : ℂ) * I * b := by
  have hGc := hG.continuousOn
  have seg : ∀ (γ : ℝ → ℂ) (s t : ℝ), Continuous γ →
      (∀ u ∈ Set.uIcc s t, γ u ∈ Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1) →
      (∀ u ∈ Set.uIcc s t, γ u ≠ p) →
      IntervalIntegrable (fun u => g (γ u) - a / (γ u - p) ^ 2) volume s t ∧
      IntervalIntegrable (fun u => a / (γ u - p) ^ 2) volume s t := by
    intro γ s t hγ hmem hne
    have hD : ContinuousOn (fun u => a / (γ u - p) ^ 2) (Set.uIcc s t) :=
      continuousOn_const.div ((hγ.continuousOn.sub continuousOn_const).pow 2)
        (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hne u hu)))
    have hS : ContinuousOn (fun u => G (γ u) + b / (γ u - p)) (Set.uIcc s t) :=
      (hGc.comp hγ.continuousOn hmem).add
        (continuousOn_const.div (hγ.continuousOn.sub continuousOn_const)
          (fun u hu => sub_ne_zero.2 (hne u hu)))
    refine ⟨(hS.congr fun u hu => ?_).intervalIntegrable, hD.intervalIntegrable⟩
    rw [hg _ (hne u hu)]; ring
  have hB := seg (fun x => pt x y0) x0 x1 (continuous_pt_horiz y0)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩)
    (fun u _ h => by have := congrArg Complex.im h; simp [pt] at this; linarith)
  have hT := seg (fun x => pt x y1) x0 x1 (continuous_pt_horiz y1)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩)
    (fun u _ h => by have := congrArg Complex.im h; simp [pt] at this; linarith)
  have hR := seg (fun y => pt x1 y) y0 y1 (continuous_pt_vert x1)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩)
    (fun u _ h => by have := congrArg Complex.re h; simp [pt] at this; linarith)
  have hL := seg (fun y => pt x0 y) y0 y1 (continuous_pt_vert x0)
    (fun u hu => Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩)
    (fun u _ h => by have := congrArg Complex.re h; simp [pt] at this; linarith)
  have hsplit : g = fun w => (g w - a / (w - p) ^ 2) + a / (w - p) ^ 2 := funext fun _ => by ring
  rw [hsplit, rectInt_add _ _ x0 x1 y0 y1 hB.1 hB.2 hT.1 hT.2 hR.1 hR.2 hL.1 hL.2,
    rectInt_double_term a p x0 x1 y0 y1 h1 h2 h3 h4, add_zero]
  exact rectInt_simple_pole (fun w => g w - a / (w - p) ^ 2) G b p x0 x1 y0 y1 h1 h2 h3 h4 hG
    (fun w hw => by rw [hg w hw]; ring)

private lemma norm_sub_le_of_rect (S R V0 V1 E a b : ℂ)
    (hS : S = (1 / (2 * Real.pi) : ℂ) * (V0 + E))
    (hrect : a - b + I * V0 - I * V1 = 2 * Real.pi * I * R) :
    2 * Real.pi * ‖S - R‖ ≤ ‖E‖ + ‖a‖ + ‖b‖ + ‖V1‖ := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have h1 : (2 * Real.pi : ℂ) * (S - R) = (V0 - 2 * Real.pi * R) + E := by
    rw [hS]; field_simp; ring
  have h2 : I * (V0 - 2 * Real.pi * R) = -(a - b - I * V1) := by linear_combination hrect
  have h3 : ‖V0 - 2 * Real.pi * R‖ = ‖a - b - I * V1‖ := by
    have := congrArg norm h2
    rwa [norm_mul, Complex.norm_I, one_mul, norm_neg] at this
  have h4 : ‖(2 * Real.pi : ℂ) * (S - R)‖ = 2 * Real.pi * ‖S - R‖ := by
    rw [norm_mul]
    congr 1
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← h4, h1]
  calc ‖V0 - 2 * Real.pi * R + E‖ ≤ ‖V0 - 2 * Real.pi * R‖ + ‖E‖ := norm_add_le _ _
    _ = ‖a - b - I * V1‖ + ‖E‖ := by rw [h3]
    _ ≤ (‖a‖ + ‖b‖ + ‖V1‖) + ‖E‖ := by
        gcongr
        calc ‖a - b - I * V1‖ ≤ ‖a - b‖ + ‖I * V1‖ := norm_sub_le _ _
          _ ≤ ‖a‖ + ‖b‖ + ‖V1‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le _ _
    _ = ‖E‖ + ‖a‖ + ‖b‖ + ‖V1‖ := by ring

/-! ==========================================================================
## Section 4: Perron Formula for `Sz` (`Gz`) and Theorem 1 (`RH_iff_Gz_rpow_bound`)
========================================================================== -/

/-- Perron integrand for Alpöge's ramp `Sz(y)`. -/
def Fy (y : ℝ) (w : ℂ) : ℂ :=
  -(deriv riemannZeta w / riemannZeta w) * (y : ℂ) ^ w / (w * (w - 1))

private lemma Sz_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : Sz x = 0 := by
  unfold Sz
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hx0 : 0 ≤ x := by
    by_contra h; push Not at h
    rw [Nat.floor_of_nonpos h.le] at hn; omega
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 hn.2
  have hn1 : n = 1 := by
    have : n ≤ 1 := by exact_mod_cast hnx.trans hx
    omega
  subst hn1; simp

private lemma Sz_eq_sum_range {N : ℕ} {x : ℝ} (hx : x < N) :
    Sz x = ∑ n ∈ Finset.range N, Λ n * max (x / n - 1) 0 := by
  unfold Sz
  by_cases hx0 : 0 ≤ x
  · have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range N := fun n hn => by
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]
      exact_mod_cast lt_of_le_of_lt ((Nat.le_floor_iff hx0).1 hn.2) hx
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x / n - 1)
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * max (x / n - 1) 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1)
          rw [max_eq_left (by rw [sub_nonneg, le_div_iff₀ hn0, one_mul]; exact (Nat.le_floor_iff hx0).1 hn.2)]
      _ = ∑ n ∈ Finset.range N, Λ n * max (x / n - 1) 0 := by
          refine Finset.sum_subset hsub fun n _ hn => ?_
          rw [Finset.mem_Icc, not_and_or] at hn
          rcases hn with h | h
          · have h0 : n = 0 := by omega
            subst h0; simp
          · have hxn : x < n := by
              by_contra hc; push Not at hc; exact h ((Nat.le_floor_iff hx0).2 hc)
            have hn0 : (0 : ℝ) < n := hx0.trans_lt hxn
            rw [max_eq_right (by rw [sub_nonpos, div_le_one hn0]; exact hxn.le), mul_zero]
  · push Not at hx0
    rw [Nat.floor_of_nonpos hx0.le, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [max_eq_right (by rw [sub_nonpos, div_le_one hn0]; linarith), mul_zero]

private lemma Sz_eq_tsum (x : ℝ) : Sz x = ∑' n, Λ n * max (x / n - 1) 0 := by
  have hN : x < ((⌊x⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one x]
  rw [Sz_eq_sum_range hN]
  symm
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  have hxn : x < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [max_eq_right (by rw [sub_nonpos, div_le_one hn0]; exact hxn.le), mul_zero]

private lemma Sz_continuousAt (y : ℝ) : ContinuousAt (fun x => (Sz x : ℂ)) y := by
  have hyN : y < ((⌊y⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one y]
  have hg : Continuous (fun x : ℝ =>
      ((∑ n ∈ Finset.range (⌊y⌋₊ + 2), Λ n * max (x / n - 1) 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (((continuous_id.div_const _).sub continuous_const).max continuous_const))
  refine hg.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hyN] with x hx
  rw [Sz_eq_sum_range hx]

private lemma Sz_measurable : Measurable Sz :=
  continuous_iff_continuousAt.mpr (fun y => by
    have := (Complex.continuous_re.continuousAt.comp (Sz_continuousAt y))
    simpa [Function.comp_def] using this) |>.measurable

private lemma mxS_mellin {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => ((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) ∧
    ∫ x in Ioi (1 : ℝ), ((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : (-s).re < -1 := by simp; linarith
  have hb : (-s - 1).re < -1 := by simp; linarith
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  have hfun : (fun x : ℝ => ((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (Ioi (n : ℝ)).indicator (fun x : ℝ => ((x / n - 1 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    funext x
    by_cases hx : x ∈ Ioi (n : ℝ)
    · rw [Set.indicator_of_mem hx, max_eq_left (by rw [sub_nonneg, le_div_iff₀ hn0, one_mul]; exact (Set.mem_Ioi.mp hx).le)]
    · rw [Set.indicator_of_notMem hx,
        max_eq_right (by rw [sub_nonpos, div_le_one hn0]; exact le_of_not_gt (fun h => hx h)),
        Complex.ofReal_zero, zero_mul]
  have heq : EqOn (fun x : ℝ => ((x / n - 1 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => 1 / (n : ℂ) * (x : ℂ) ^ (-s) - (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hn0 hx).ne'
    have hpow : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      calc (x : ℂ) ^ (-s) = (x : ℂ) ^ ((-s - 1) + 1) := by rw [sub_add_cancel]
        _ = (x : ℂ) ^ (-s - 1) * x := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    show ((x / n - 1 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) = 1 / (n : ℂ) * (x : ℂ) ^ (-s) - (x : ℂ) ^ (-s - 1)
    rw [hpow]; push_cast; ring
  have hA : IntegrableOn (fun x : ℝ => 1 / (n : ℂ) * (x : ℂ) ^ (-s)) (Ioi (n : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt ha hn0).const_mul (1 / (n : ℂ))
  have hB : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hb hn0
  have hg : IntegrableOn (fun x : ℝ => ((x / n - 1 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    IntegrableOn.congr_fun (hA.sub hB) heq.symm measurableSet_Ioi
  rw [hfun]
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hg).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hn1),
    setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hA hB, integral_const_mul,
    integral_Ioi_cpow_of_lt ha hn0, integral_Ioi_cpow_of_lt hb hn0, sub_add_cancel,
    Complex.ofReal_natCast, Complex.cpow_add _ _ hnC, Complex.cpow_one]
  field_simp; ring

private lemma mxS_mellin_real {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun x : ℝ => max (x / n - 1) 0 * x ^ (-σ - 1)) (Ioi 1) ∧
    ∫ x in Ioi (1 : ℝ), max (x / n - 1) 0 * x ^ (-σ - 1) = (n : ℝ) ^ (-σ) / (σ * (σ - 1)) := by
  have hC := mxS_mellin hn (s := (σ : ℂ)) (by simpa using hσ)
  have hre_eq : ∀ x ∈ Ioi (1 : ℝ),
      (((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-(σ : ℂ) - 1)) =
        ((max (x / n - 1) 0 * x ^ (-σ - 1) : ℝ) : ℂ) := fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le]; simp
  have hintC := hC.1.congr_fun hre_eq measurableSet_Ioi
  have hintR : IntegrableOn (fun x : ℝ => max (x / n - 1) 0 * x ^ (-σ - 1)) (Ioi 1) := by
    have := Complex.reCLM.integrable_comp hintC
    simpa [IntegrableOn, Function.comp_def] using this
  refine ⟨hintR, ?_⟩
  have hv := hC.2
  rw [setIntegral_congr_fun measurableSet_Ioi hre_eq, integral_complex_ofReal] at hv
  have hv_re := congrArg Complex.re hv
  simp only [Complex.ofReal_re] at hv_re
  rw [hv_re]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : ((n : ℂ) ^ (-(σ : ℂ)) / ((σ : ℂ) * ((σ : ℂ) - 1))) =
      (((n : ℝ) ^ (-σ) / (σ * (σ - 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hn0.le]; simp
  rw [hcast, Complex.ofReal_re]

private lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-σ)) := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  refine Summable.of_nonneg_of_le
    (fun _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun n => ?_) hs.norm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [LSeries.norm_term_eq, if_neg hn.ne']
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [div_eq_mul_inv, ← Real.rpow_neg hnpos.le]

private lemma mellin_Sz {w : ℂ} (hw : 1 < w.re) :
    mellin (fun x : ℝ => (Sz x : ℂ)) (-w) =
      -(deriv riemannZeta w / riemannZeta w) / (w * (w - 1)) := by
  rw [mellin]
  have hzero : ∀ t ∈ Ioi (0 : ℝ) \ Ioi 1, (t : ℂ) ^ (-w - 1) • ((Sz t : ℝ) : ℂ) = 0 := fun t ht => by
    rw [Sz_eq_zero_of_le_one (not_lt.1 ht.2)]; simp
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) hzero]
  simp_rw [smul_eq_mul, mul_comm ((_ : ℂ) ^ (-w - 1))]
  let F : ℕ → ℝ → ℂ := fun n x => ((Λ n : ℝ) : ℂ) * (((max (x / n - 1) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 1))
  have hint : ∀ n, IntegrableOn (F n) (Ioi 1) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · exact (mxS_mellin hn hw).1.const_mul _
  have hnorm : ∀ n, ∫ x in Ioi (1 : ℝ), ‖F n x‖ = Λ n * (n : ℝ) ^ (-w.re) / (w.re * (w.re - 1)) := fun n => by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ => Λ n * (max (x / n - 1) 0 * x ^ (-w.re - 1))) (fun x hx => by
        have hx0 : 0 < x := zero_lt_one.trans hx
        simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (le_max_right _ _), Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        congr 3),
      integral_const_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [(mxS_mellin_real hn hw).2]; ring
  have hsum : Summable (fun n => ∫ x in Ioi (1 : ℝ), ‖F n x‖) := by
    simp_rw [hnorm]; exact (summable_vonMangoldt_rpow hw).div_const _
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (Sz x : ℂ) * (x : ℂ) ^ (-w - 1) = ∑' n, F n x := fun x _ => by
    rw [Sz_eq_tsum, Complex.ofReal_tsum, ← tsum_mul_right]
    congr 1; funext n; simp only [F]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hint hsum]
  have hterm : ∀ n : ℕ, ∫ x in Ioi (1 : ℝ), F n x = LSeries.term ↗Λ w n / (w * (w - 1)) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · simp only [F]
      rw [integral_const_mul, (mxS_mellin hn hw).2, LSeries.term_of_ne_zero hn.ne', cpow_neg]; ring
  simp_rw [hterm]
  rw [tsum_div_const, ← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw]
  ring

private lemma mellinConvergent_Sz {σ₀ : ℝ} (hσ : 1 < σ₀) :
    MellinConvergent (fun x : ℝ => (Sz x : ℂ)) ((-σ₀ : ℝ) : ℂ) := by
  unfold MellinConvergent
  have hI1_real : IntegrableOn (fun x : ℝ => |Sz x| * x ^ (-σ₀ - 1)) (Ioi 1) := by
    have key := integrable_tsum_of_nonneg (μ := volume.restrict (Ioi (1 : ℝ)))
      (φ := fun n x => Λ n * (max (x / n - 1) 0 * x ^ (-σ₀ - 1)))
      (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (mxS_mellin_real hn hσ).1.const_mul _)
      (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)))
      (fun x => by
        have hN : x < ((⌊x⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one x]
        refine summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 2)) fun n hn => ?_
        rw [Finset.mem_range, not_lt] at hn
        have hxn : x < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [max_eq_right (by rw [sub_nonpos, div_le_one hn0]; exact hxn.le), zero_mul, mul_zero])
      (by
        have : (fun n => ∫ x in Ioi (1 : ℝ), Λ n * (max (x / n - 1) 0 * x ^ (-σ₀ - 1))) =
            fun n : ℕ => Λ n * (n : ℝ) ^ (-σ₀) / (σ₀ * (σ₀ - 1)) := by
          funext n; rw [integral_const_mul]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [(mxS_mellin_real hn hσ).2]; ring
        rw [this]; exact (summable_vonMangoldt_rpow hσ).div_const _)
    refine key.mono' (by have := Sz_measurable; fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxp : 0 ≤ x ^ (-σ₀ - 1) := Real.rpow_nonneg hx0.le _
    have hSz_nn : 0 ≤ Sz x := by
      rw [Sz_eq_tsum]
      exact tsum_nonneg fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hxp), abs_of_nonneg hSz_nn, Sz_eq_tsum,
      ← tsum_mul_right]
    exact le_of_eq (tsum_congr fun n => by ring)
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((-σ₀ : ℝ) : ℂ) - 1) • ((Sz t : ℝ) : ℂ)) (Ioi 1) := by
    refine hI1_real.mono'
      (((Complex.continuous_ofReal.measurable.pow_const _).smul
        (Complex.continuous_ofReal.measurable.comp Sz_measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.norm_real,
      Real.norm_eq_abs]
    simp [mul_comm]
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact (integrableOn_zero.congr_fun (fun t ht => by simp [Sz_eq_zero_of_le_one ht.2])
    measurableSet_Ioc).union hI1

private lemma perron_integrable_Fy {y : ℝ} (hy : 0 < y) {σ₀ : ℝ} (hσ : 1 < σ₀) :
    Integrable (fun t : ℝ => Fy y (pt σ₀ t)) := by
  have hcont : Continuous (fun t : ℝ => Fy y (pt σ₀ t)) := by
    have hU : ∀ t : ℝ, 1 < (pt σ₀ t).re := fun t => by simpa [pt] using hσ
    have hzd : DifferentiableOn ℂ riemannZeta {s : ℂ | 1 < s.re} := fun s hs =>
      (differentiableAt_riemannZeta (fun h => by rw [h] at hs; simp at hs)).differentiableWithinAt
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hderiv : ContinuousOn (deriv riemannZeta) {s : ℂ | 1 < s.re} :=
      ((hzd.analyticOnNhd hopen).deriv).continuousOn
    have hline : Continuous (fun t : ℝ => pt σ₀ t) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    unfold Fy
    refine Continuous.div (Continuous.mul (Continuous.neg (Continuous.div
      (hderiv.comp_continuous hline hU) (hzd.continuousOn.comp_continuous hline hU)
      (fun t => riemannZeta_ne_zero_of_one_lt_re (hU t))))
      (hline.const_cpow (Or.inl (by exact_mod_cast hy.ne'))))
      (hline.mul (hline.sub continuous_const)) fun t => ?_
    have h1 := hU t
    exact mul_ne_zero (fun h => by rw [h] at h1; norm_num at h1)
      (fun h => by rw [sub_eq_zero.mp h] at h1; simp at h1)
  have hm : 0 < min ((σ₀ - 1) ^ 2) 1 := lt_min (by nlinarith) one_pos
  have hS : 0 ≤ ∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ := tsum_nonneg fun _ => norm_nonneg _
  have hs_sum : LSeriesSummable ↗Λ (σ₀ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      ((∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖) * y ^ σ₀ / min ((σ₀ - 1) ^ 2) 1))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hre : 1 < (pt σ₀ t).re := by simpa [pt] using hσ
  have hre' : (pt σ₀ t).re = σ₀ := by simp [pt]
  have hFeq : Fy y (pt σ₀ t) = LSeries ↗Λ (pt σ₀ t) * (y : ℂ) ^ (pt σ₀ t) / (pt σ₀ t * (pt σ₀ t - 1)) := by
    unfold Fy; rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]; ring
  have hL : ‖LSeries ↗Λ (pt σ₀ t)‖ ≤ ∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ := by
    have heq : ∀ n, ‖LSeries.term ↗Λ (pt σ₀ t) n‖ = ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ := fun n => by
      simp [LSeries.norm_term_eq, hre']
    calc ‖∑' n, LSeries.term ↗Λ (pt σ₀ t) n‖ ≤ ∑' n, ‖LSeries.term ↗Λ (pt σ₀ t) n‖ :=
          norm_tsum_le_tsum_norm (hs_sum.norm.congr fun n => (heq n).symm)
      _ = _ := by simp_rw [heq]
  have hD : min ((σ₀ - 1) ^ 2) 1 * (1 + t ^ 2) ≤ ‖pt σ₀ t * (pt σ₀ t - 1)‖ := by
    set m := min ((σ₀ - 1) ^ 2) 1
    have hm1 : m ≤ 1 := min_le_right _ _
    have hm2 : m ≤ (σ₀ - 1) ^ 2 := min_le_left _ _
    have hn1 : ‖pt σ₀ t‖ ^ 2 = σ₀ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt]; ring
    have hn2 : ‖pt σ₀ t - 1‖ ^ 2 = (σ₀ - 1) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt]; ring
    have key : (m * (1 + t ^ 2)) ^ 2 ≤ (σ₀ ^ 2 + t ^ 2) * ((σ₀ - 1) ^ 2 + t ^ 2) := by
      rw [sq]; exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    rw [norm_mul]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
      (key.trans (by rw [mul_pow, hn1, hn2]))
  rw [hFeq, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, hre']
  have hy' : 0 < y ^ σ₀ := Real.rpow_pos_of_pos hy σ₀
  calc ‖LSeries ↗Λ (pt σ₀ t)‖ * y ^ σ₀ / ‖pt σ₀ t * (pt σ₀ t - 1)‖
      ≤ (∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖) * y ^ σ₀ / (min ((σ₀ - 1) ^ 2) 1 * (1 + t ^ 2)) :=
        div_le_div₀ (mul_nonneg hS hy'.le) (mul_le_mul_of_nonneg_right hL hy'.le) (by positivity) hD
    _ = _ := by field_simp

private lemma perron_Sz (y : ℝ) (hy : 1 ≤ y) (σ₀ : ℝ) (hσ : 1 < σ₀) :
    Integrable (fun t : ℝ => Fy y (pt σ₀ t)) ∧
    ((Sz y : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Fy y (pt σ₀ t) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  refine ⟨perron_integrable_Fy hy0 hσ, ?_⟩
  have hVI : VerticalIntegrable (mellin (fun x : ℝ => (Sz x : ℂ))) (-σ₀) := by
    unfold VerticalIntegrable
    have hF := (perron_integrable_Fy one_pos hσ).comp_neg
    refine hF.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    have hre : 1 < (pt σ₀ (-t)).re := by simpa [pt] using hσ
    rw [show ((-σ₀ : ℝ) : ℂ) + t * I = -(pt σ₀ (-t)) by simp [pt]; ring, mellin_Sz hre]
    unfold Fy; simp [Complex.one_cpow]
  have hinv := mellinInv_mellin_eq (-σ₀) (fun x : ℝ => (Sz x : ℂ)) hy0
    (mellinConvergent_Sz hσ) hVI (Sz_continuousAt y)
  rw [← hinv, mellinInv, Complex.real_smul]
  push_cast; congr 1
  rw [← integral_neg_eq_self (fun t : ℝ => Fy y (pt σ₀ t)) volume]
  congr 1; funext t
  have hre : 1 < (pt σ₀ (-t)).re := by simpa [pt] using hσ
  rw [show -(σ₀ : ℂ) + t * I = -(pt σ₀ (-t)) by simp [pt]; ring, mellin_Sz hre, neg_neg]
  unfold Fy; rw [smul_eq_mul]; ring

private lemma rectShift_Fy {y b T : ℝ} (hy : 0 < y) (hb0 : 0 < b) (hb1 : b < 1) (hT : 0 < T)
    (hz : ∀ w : ℂ, b ≤ w.re → w.re ≤ 2 → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0) :
    rectInt (Fy y) b 2 (-T) T =
      2 * (Real.pi : ℂ) * I * ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) := by
  let hfun : ℂ → ℂ := fun s => (1 - (s - 1) * (deriv zetaOne s / zetaOne s)) * ((y : ℂ) ^ s / s)
  let U : Set ℂ := {s : ℂ | zetaOne s ≠ 0 ∧ s ≠ 0}
  have hUo : IsOpen U :=
    (isOpen_ne_fun differentiable_zetaOne.continuous continuous_const).inter isOpen_ne
  have h1U : (1 : ℂ) ∈ U := ⟨by simp [zetaOne_one], one_ne_zero⟩
  have hU_sub : (Set.uIcc b 2 ×ℂ Set.uIcc (-T) T) ⊆ U := by
    intro w hw
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    refine ⟨?_, hw0⟩
    rw [zetaOne_ne_zero_iff]
    by_cases hw1 : w = 1
    · exact Or.inl hw1
    · exact Or.inr (hz w hw.1.1 hw.1.2 (abs_le.mpr hw.2) hw1)
  have hhdiff : DifferentiableOn ℂ hfun U := fun s hs => by
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    exact (((differentiableAt_const _).sub ((differentiableAt_id.sub_const 1).mul
      ((differentiable_zetaOne.deriv s).div (differentiable_zetaOne s) hs.1))).mul
      ((differentiableAt_id.const_cpow (Or.inl hy0)).div differentiableAt_id hs.2)).differentiableWithinAt
  have hGdiff : DifferentiableOn ℂ (dslope (dslope hfun 1) 1) (Set.uIcc b 2 ×ℂ Set.uIcc (-T) T) :=
    (((differentiableOn_dslope (hUo.mem_nhds h1U)).mpr
      ((differentiableOn_dslope (hUo.mem_nhds h1U)).mpr hhdiff)).mono hU_sub)
  have hh1 : hfun 1 = (y : ℂ) := by simp [hfun]
  have hhd1 : deriv hfun 1 = (y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y := by
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hB : DifferentiableAt ℂ (fun s => deriv zetaOne s / zetaOne s) 1 :=
      (differentiable_zetaOne.deriv 1).div (differentiable_zetaOne 1) (by simp [zetaOne_one])
    have hk := (((hasDerivAt_id' (1 : ℂ)).sub_const 1).mul hB.hasDerivAt).const_sub 1
    have hc : HasDerivAt (fun s : ℂ => (y : ℂ) ^ s) ((y : ℂ) ^ (1 : ℂ) * Complex.log y) 1 := by
      simpa using (hasStrictDerivAt_const_cpow (x := (y : ℂ)) (y := 1) (Or.inl hy0)).hasDerivAt
    have hh := hk.mul (hc.div (hasDerivAt_id' (1 : ℂ)) one_ne_zero)
    rw [show deriv hfun 1 = _ from hh.deriv, ← Complex.ofReal_log hy.le, deriv_zetaOne_one, zetaOne_one]
    simp; ring
  have hGeq : ∀ w : ℂ, w ≠ 1 → w ∈ U →
      Fy y w = dslope (dslope hfun 1) 1 w + (y : ℂ) / (w - 1) ^ 2 +
        ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) / (w - 1) := by
    intro w hw1 hwU
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hwz : riemannZeta w ≠ 0 := (zetaOne_ne_zero_iff.mp hwU.1).resolve_left hw1
    have e1 := sub_smul_dslope hfun 1 w
    have e2 := sub_smul_dslope (dslope hfun 1) 1 w
    rw [dslope_same] at e2
    simp only [smul_eq_mul] at e1 e2
    rw [hh1] at e1; rw [hhd1] at e2
    have hkey : hfun w = (y : ℂ) + (w - 1) * (((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) +
        (w - 1) * dslope (dslope hfun 1) 1 w) := by linear_combination -e1 - (w - 1) * e2
    have hFy : Fy y w = hfun w / (w - 1) ^ 2 := by
      unfold Fy hfun
      rw [logDeriv_riemannZeta_eq_neg_inv_add hw1 hwz]
      have hw0 : w ≠ 0 := hwU.2
      field_simp [hw0, hw1']; ring
    rw [hFy, hkey]; field_simp [hw1']; ring
  -- Define a global function matching `Fy y` on the rectangle boundary so `rectInt_double_pole` applies cleanly
  let g_ext : ℂ → ℂ := fun w =>
    dslope (dslope hfun 1) 1 w + (y : ℂ) / (w - 1) ^ 2 +
      ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) / (w - 1)
  have hrect_eq : rectInt (Fy y) b 2 (-T) T = rectInt g_ext b 2 (-T) T := by
    unfold rectInt
    have congr_seg : ∀ (γ : ℝ → ℂ) (s t : ℝ),
        (∀ u ∈ Set.uIcc s t, γ u ∈ Set.uIcc b 2 ×ℂ Set.uIcc (-T) T ∧ γ u ≠ 1) →
        ∫ u in s..t, Fy y (γ u) = ∫ u in s..t, g_ext (γ u) := fun γ s t h =>
      intervalIntegral.integral_congr fun u hu => hGeq _ (h u hu).2 (hU_sub (h u hu).1)
    rw [congr_seg (fun x => pt x (-T)) b 2 (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩,
           fun h => by have := congrArg Complex.im h; simp [pt] at this; linarith⟩),
        congr_seg (fun x => pt x T) b 2 (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩,
           fun h => by have := congrArg Complex.im h; simp [pt] at this; linarith⟩),
        congr_seg (fun t => pt 2 t) (-T) T (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩,
           fun h => by have := congrArg Complex.re h; simp [pt] at this⟩),
        congr_seg (fun t => pt b t) (-T) T (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩,
           fun h => by have := congrArg Complex.re h; simp [pt] at this; linarith⟩)]
  rw [hrect_eq]
  exact rectInt_double_pole g_ext (dslope (dslope hfun 1) 1) (y : ℂ)
    ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) 1 b 2 (-T) T
    (by simpa using hb1) (by norm_num) (by simp; linarith) (by simpa using hT) hGdiff
    (fun _ _ => rfl)

private lemma majorant_log_div_sq {u : ℝ} (hu : 3 ≤ u) :
    (1 + Real.log (u + 2)) / (u * u) ≤ 20 * (1 + u) ^ (-(3 / 2 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 ≤ 1 + u := by linarith
  have hp : 0 < 1 + u := by linarith
  have hS : 1 ≤ Real.sqrt (1 + u) := Real.one_le_sqrt.mpr h1
  have hS₂ : Real.sqrt (u + 2) ≤ 2 * Real.sqrt (1 + u) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u + 2), Real.sq_sqrt hp.le, Real.sqrt_nonneg (u + 2)]
  have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ u + 2) (by norm_num : 0 < (1 / 2 : ℝ))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hnum : 1 + Real.log (u + 2) ≤ 5 * Real.sqrt (1 + u) := by linarith
  have hid : (1 + u) ^ (-(3 / 2 : ℝ)) = Real.sqrt (1 + u) / (1 + u) ^ 2 := by
    rw [show -(3 / 2 : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub hp,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hid]
  calc _ ≤ 5 * Real.sqrt (1 + u) / (u * u) := by gcongr
    _ ≤ _ := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (1 + u) ^ 2 ≤ 4 * (u * u) := by nlinarith [sq_nonneg (u - 1)]
      nlinarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (1 + u))]

private lemma Gz_bound_of_RH_strip (hRH : RiemannHypothesis) {b : ℝ} (hb0 : 1 / 2 < b) (hb1 : b < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |AlpogeSimplified.ZetaEngine.Gz y| ≤ M * y ^ b := by
  have hzf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 :=
    fun _ hs hs1 => riemannZeta_ne_zero_of_RH hRH hs hs1
  obtain ⟨C, hC, hstrip⟩ := logDeriv_fixed_strip le_rfl hb0 hb1 hzf
  have hkb : ∀ {x t y : ℝ}, b ≤ x → x ≤ 2 → 3 ≤ |t| → 0 < y →
      ‖Fy y (pt x t)‖ ≤ C * (1 + Real.log (|t| + 2)) * y ^ x / (|t| * |t|) := by
    intro x t y hx hx2 ht hy
    have hre : (pt x t).re = x := by simp [pt]
    have hd1 : |t| ≤ ‖pt x t‖ := by simpa [pt] using Complex.abs_im_le_norm (pt x t)
    have hd2 : |t| ≤ ‖pt x t - 1‖ := by simpa [pt] using Complex.abs_im_le_norm (pt x t - 1)
    have hden : |t| * |t| ≤ ‖pt x t‖ * ‖pt x t - 1‖ := mul_le_mul hd1 hd2 (abs_nonneg _) (norm_nonneg _)
    rw [Fy, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, hre]
    exact div_le_div₀ (by positivity [Real.log_nonneg (by linarith : 1 ≤ |t| + 2)])
      (mul_le_mul_of_nonneg_right (hstrip x t hx hx2 ht) (Real.rpow_nonneg hy.le _))
      (mul_pos (by linarith) (by linarith)) hden
  let w : ℝ → ℝ := fun t => ‖Fy 1 (pt b t)‖
  have hw : Integrable w := by
    have hcont : Continuous (fun t : ℝ => Fy 1 (pt b t)) := by
      have hU : ∀ t : ℝ, pt b t ≠ 1 := fun t h => by
        have := congrArg Complex.re h; simp [pt] at this; linarith
      have hU0 : ∀ t : ℝ, pt b t ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp [pt] at this; linarith
      have hzd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
        fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
      have hline : Continuous (fun t : ℝ => pt b t) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      unfold Fy
      exact Continuous.div (Continuous.mul (Continuous.neg (Continuous.div
        ((hzd.deriv isOpen_ne).continuousOn.comp_continuous hline hU)
        (hzd.continuousOn.comp_continuous hline hU)
        (fun t => hzf _ (by simpa [pt] using hb0) (hU t))))
        (hline.const_cpow (Or.inl one_ne_zero)))
        (hline.mul (hline.sub continuous_const)) (fun t => mul_ne_zero (hU0 t) (sub_ne_zero.mpr (hU t)))
    have hmaj : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by norm_num)
    refine hcont.norm.locallyIntegrable.integrable_of_isBigO_cocompact ?_ (hmaj.integrableAtFilter _)
    refine Asymptotics.IsBigO.of_bound (C * 20) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 3] with t ht
    rw [Real.norm_eq_abs] at ht
    have h := hkb le_rfl (by linarith) ht zero_lt_one
    simp only [Real.one_rpow, mul_one] at h
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_eq_abs]
    calc ‖Fy 1 (pt b t)‖ ≤ C * (1 + Real.log (|t| + 2)) / (|t| * |t|) := h
      _ = C * ((1 + Real.log (|t| + 2)) / (|t| * |t|)) := mul_div_assoc _ _ _
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (majorant_log_div_sq ht) hC
  have hM : 0 ≤ ∫ t, w t := integral_nonneg fun _ => norm_nonneg _
  refine ⟨3 + ∫ t, w t, by linarith, fun y hy => ?_⟩
  have hy0 := zero_lt_one.trans_le hy
  have hb2 : b ≤ 2 := by linarith
  have hpow : 1 ≤ y ^ b := Real.one_le_rpow hy (by linarith)
  obtain ⟨hint, hper⟩ := perron_Sz y hy 2 (by norm_num)
  have hlim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Fy y (pt 2 t)) atTop
      (𝓝 (∫ t, Fy y (pt 2 t))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨t₀, h₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) 1 one_pos)
  let T := max (max t₀ 3) ((C * 2 * y ^ 2) * (2 - b))
  have hT : 3 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  have hE : ‖(∫ t, Fy y (pt 2 t)) - (∫ t in (-T)..T, Fy y (pt 2 t))‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact (h₀ T ((le_max_left _ _).trans (le_max_left _ _))).le
  have hH : ∀ v : ℝ, |v| = T → ‖∫ x in b..2, Fy y (pt x v)‖ ≤ 1 := fun v hv => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := 2)
      (f := fun x : ℝ => Fy y (pt x v)) (C := (C * 2 * y ^ 2) / T) (fun x hx => by
        rw [Set.uIoc_of_le hb2] at hx
        have hk := hkb hx.1.le hx.2 (hv ▸ hT) hy0
        rw [hv] at hk
        have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < T + 2)
        have hp : y ^ x ≤ y ^ (2 : ℕ) := by exact_mod_cast Real.rpow_le_rpow_of_exponent_le hy hx.2
        refine hk.trans ?_
        calc _ ≤ C * (2 * T) * y ^ 2 / (T * T) := by gcongr; linarith
          _ = (C * 2 * y ^ 2) / T := by field_simp)
    rw [abs_of_nonneg (sub_nonneg.mpr hb2), div_mul_eq_mul_div] at h
    exact h.trans ((div_le_one hTpos).mpr (le_max_right _ _))
  have hL : ‖∫ t in (-T)..T, Fy y (pt b t)‖ ≤ y ^ b * ∫ t, w t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc _ ≤ ∫ t in Ioc (-T) T, y ^ b * w t := by
          refine norm_integral_le_of_norm_le (hw.const_mul _).integrableOn (Eventually.of_forall fun t => ?_)
          simp only [w, Fy, norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
            Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_one, Real.one_rpow, mul_one,
            show (pt b t).re = b by simp [pt]]
          exact le_of_eq (by ring)
      _ ≤ ∫ t, y ^ b * w t := setIntegral_le_integral (hw.const_mul _)
            (Eventually.of_forall fun _ => mul_nonneg (zero_le_one.trans hpow) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  have hr := rectShift_Fy hy0 (by linarith) hb1 hTpos (fun z h _ _ hne => hzf z (hb0.trans_le h) hne)
  unfold rectInt at hr
  have hmain := norm_sub_le_of_rect ((Sz y : ℝ) : ℂ)
    ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y)
    (∫ t in (-T)..T, Fy y (pt 2 t)) (∫ t in (-T)..T, Fy y (pt b t))
    ((∫ t, Fy y (pt 2 t)) - (∫ t in (-T)..T, Fy y (pt 2 t)))
    (∫ x in b..2, Fy y (pt x (-T))) (∫ x in b..2, Fy y (pt x T))
    (by simpa using hper) hr
  have heq : ((AlpogeSimplified.ZetaEngine.Gz y : ℝ) : ℂ) = ((Sz y : ℝ) : ℂ) -
      ((y : ℂ) * Real.log y - (1 + Real.eulerMascheroniConstant) * y) := by
    unfold AlpogeSimplified.ZetaEngine.Gz Sz; push_cast; ring
  have hnrm := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs] at hnrm
  rw [← hnrm] at hmain
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc |AlpogeSimplified.ZetaEngine.Gz y| ≤ 2 * Real.pi * |AlpogeSimplified.ZetaEngine.Gz y| :=
        le_mul_of_one_le_left (abs_nonneg _) hpi
    _ ≤ _ := hmain
    _ ≤ 1 + 1 + 1 + y ^ b * ∫ t, w t :=
        add_le_add (add_le_add (add_le_add hE (hH (-T) (by rw [abs_neg, abs_of_pos hTpos])))
          (hH T (abs_of_pos hTpos))) hL
    _ ≤ (3 + ∫ t, w t) * y ^ b := by nlinarith

/-- **Theorem 1 (Exact IFF Characterization of Alpöge's Ramp `Gz`)**:
`RiemannHypothesis` holds if and only if Alpöge's centered prime ramp `Gz y` satisfies
`|Gz y| ≤ M * y ^ (1/2 + ε)` uniformly on `y ≥ 1` for every `ε > 0`. -/
theorem RH_iff_Gz_rpow_bound :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y →
        |AlpogeSimplified.ZetaEngine.Gz y| ≤ M * y ^ (1 / 2 + ε) := by
  constructor
  · intro hRH ε hε
    let u : ℝ := min ε (1 / 4)
    have hu : 0 < u := lt_min hε (by norm_num)
    have hb0 : 1 / 2 < 1 / 2 + u := by linarith
    have hb1 : 1 / 2 + u < 1 := by linarith [min_le_right ε (1 / 4 : ℝ)]
    obtain ⟨M, hM, hbd⟩ := Gz_bound_of_RH_strip hRH hb0 hb1
    refine ⟨M, hM, fun y hy => (hbd y hy).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [min_le_left ε (1 / 4 : ℝ)])) hM
  · intro hbd
    apply AlpogeSimplified.ZetaEngine.riemannHypothesis_of_geometric_windows
    intro θ hθhalf _
    obtain ⟨M, _, hM⟩ := hbd (θ - 1 / 2) (by linarith)
    refine ⟨M, fun Y₀ => ⟨max Y₀ 1, le_max_left _ _, fun y hy => ?_⟩⟩
    have hy1 : 1 ≤ y := (le_max_right Y₀ 1).trans hy.1
    have := (le_abs_self _).trans (hM y hy1)
    rwa [show 1 / 2 + (θ - 1 / 2) = θ by ring] at this

/-! ==========================================================================
## Section 5: Smoothed `ψ₁`, Finite-Difference Contour Shift, & Sharp `ψ(x)` Bound
========================================================================== -/

/-- Perron integrand for `ψ₁(x) = ∑_{n ≤ x} Λ(n) (x - n)`. -/
def Fpsi (x : ℝ) (w : ℂ) : ℂ :=
  -(deriv riemannZeta w / riemannZeta w) * (x : ℂ) ^ (w + 1) / (w * (w + 1))

/-- Finite-difference Perron integrand for `ψ₁(a + h) - ψ₁(a)`. -/
def Fdiff (a h : ℝ) (w : ℂ) : ℂ :=
  Fpsi (a + h) w - Fpsi a w

private lemma psi1_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : psi1 x = 0 := by
  unfold psi1
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hx0 : 0 ≤ x := by
    by_contra h; push Not at h
    rw [Nat.floor_of_nonpos h.le] at hn; omega
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 hn.2
  have hn1 : n = 1 := by
    have : n ≤ 1 := by exact_mod_cast hnx.trans hx
    omega
  subst hn1; simp

private lemma psi1_eq_sum_range {N : ℕ} {x : ℝ} (hx : x < N) :
    psi1 x = ∑ n ∈ Finset.range N, Λ n * max (x - n) 0 := by
  unfold psi1
  by_cases hx0 : 0 ≤ x
  · have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range N := fun n hn => by
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]
      exact_mod_cast lt_of_le_of_lt ((Nat.le_floor_iff hx0).1 hn.2) hx
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - n)
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * max (x - n) 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff hx0).1 hn.2))]
      _ = ∑ n ∈ Finset.range N, Λ n * max (x - n) 0 := by
          refine Finset.sum_subset hsub fun n _ hn => ?_
          rw [Finset.mem_Icc, not_and_or] at hn
          rcases hn with h | h
          · have h0 : n = 0 := by omega
            subst h0; simp
          · have hxn : x < n := by
              by_contra hc; push Not at hc; exact h ((Nat.le_floor_iff hx0).2 hc)
            rw [max_eq_right (by linarith), mul_zero]
  · push Not at hx0
    rw [Nat.floor_of_nonpos hx0.le, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [max_eq_right (by linarith), mul_zero]

private lemma psi1_eq_tsum (x : ℝ) : psi1 x = ∑' n, Λ n * max (x - n) 0 := by
  have hN : x < ((⌊x⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one x]
  rw [psi1_eq_sum_range hN]
  symm
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  have hxn : x < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  rw [max_eq_right (by linarith), mul_zero]

private lemma psi1_continuousAt (y : ℝ) : ContinuousAt (fun x => (psi1 x : ℂ)) y := by
  have hyN : y < ((⌊y⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one y]
  have hg : Continuous (fun x : ℝ =>
      ((∑ n ∈ Finset.range (⌊y⌋₊ + 2), Λ n * max (x - n) 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun n _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))
  refine hg.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hyN] with x hx
  rw [psi1_eq_sum_range hx]

private lemma psi1_measurable : Measurable psi1 :=
  continuous_iff_continuousAt.mpr (fun y => by
    have := (Complex.continuous_re.continuousAt.comp (psi1_continuousAt y))
    simpa [Function.comp_def] using this) |>.measurable

/-- Exact elementary finite-difference monotonicity sandwich:
`(ψ₁(x) - ψ₁(x - h)) / h ≤ ψ(x) ≤ (ψ₁(x + h) - ψ₁(x)) / h`. -/
private lemma psi1_diff_sandwich {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (_hhx : h ≤ x) :
    (psi1 x - psi1 (x - h)) / h ≤ chebyshevPsi x ∧
    chebyshevPsi x ≤ (psi1 (x + h) - psi1 x) / h := by
  have hN1 : x < ((⌊x + h⌋₊ + 2 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (x + h); push_cast; linarith
  have hN2 : x + h < ((⌊x + h⌋₊ + 2 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (x + h); push_cast; linarith
  have hN0 : x - h < ((⌊x + h⌋₊ + 2 : ℕ) : ℝ) := by linarith
  set N := ⌊x + h⌋₊ + 2
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range N := fun n hn => by
    rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]
    exact_mod_cast lt_of_le_of_lt ((Nat.le_floor_iff hx).1 hn.2) hN1
  constructor
  · rw [div_le_iff₀ hh, psi1_eq_sum_range hN1, psi1_eq_sum_range hN0, ← Finset.sum_sub_distrib]
    have hpsi : chebyshevPsi x * h = ∑ n ∈ Finset.range N, (if n ∈ Finset.Icc 1 ⌊x⌋₊ then Λ n * h else 0) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        chebyshevPsi, Finset.sum_mul]
    rw [hpsi]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← mul_sub]
    split_ifs with hn
    · refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
      rcases le_or_gt (x - h - n) 0 with hle | hgt
      · rw [max_eq_right hle, sub_zero]
        exact max_le (by linarith) hh.le
      · rw [max_eq_left hgt.le, max_eq_left (by linarith)]; linarith
    · rw [Finset.mem_Icc, not_and_or] at hn
      rcases hn with h1 | h2
      · have h0 : n = 0 := by omega
        subst h0; simp
      · have hxn : x < n := by by_contra hc; push Not at hc; exact h2 ((Nat.le_floor_iff hx).2 hc)
        rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, mul_zero]
  · rw [le_div_iff₀ hh, psi1_eq_sum_range hN2, psi1_eq_sum_range hN1, ← Finset.sum_sub_distrib]
    have hpsi : chebyshevPsi x * h = ∑ n ∈ Finset.range N, (if n ∈ Finset.Icc 1 ⌊x⌋₊ then Λ n * h else 0) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        chebyshevPsi, Finset.sum_mul]
    rw [hpsi]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← mul_sub]
    split_ifs with hn
    · rw [Finset.mem_Icc] at hn
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).1 hn.2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring_nf; rfl
    · refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
      exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

private lemma mxPsi_mellin {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => ((max (x - n) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) (Ioi 1) ∧
    ∫ x in Ioi (1 : ℝ), ((max (x - n) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2) =
      (n : ℂ) ^ (-s) / (s * (s + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : (-s - 1).re < -1 := by simp; linarith
  have hb : (-s - 2).re < -1 := by simp; linarith
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hfun : (fun x : ℝ => ((max (x - n) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      (Ioi (n : ℝ)).indicator (fun x : ℝ => ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) := by
    funext x
    by_cases hx : x ∈ Ioi (n : ℝ)
    · rw [Set.indicator_of_mem hx, max_eq_left (sub_nonneg.mpr (Set.mem_Ioi.mp hx).le)]
    · rw [Set.indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),
        Complex.ofReal_zero, zero_mul]
  have heq : EqOn (fun x : ℝ => ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))
      (fun x : ℝ => (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2)) (Ioi (n : ℝ)) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hn0 hx).ne'
    have hpow : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) * x := by
      calc (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ ((-s - 2) + 1) := by congr 1; ring
        _ = (x : ℂ) ^ (-s - 2) * x := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    show ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2) = (x : ℂ) ^ (-s - 1) - (n : ℂ) * (x : ℂ) ^ (-s - 2)
    rw [hpow]; push_cast; ring
  have hA : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt ha hn0
  have hB : IntegrableOn (fun x : ℝ => (n : ℂ) * (x : ℂ) ^ (-s - 2)) (Ioi (n : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hb hn0).const_mul (n : ℂ)
  have hg : IntegrableOn (fun x : ℝ => ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) (Ioi (n : ℝ)) :=
    IntegrableOn.congr_fun (hA.sub hB) heq.symm measurableSet_Ioi
  rw [hfun]
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hg).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hn1),
    setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hA hB, integral_const_mul,
    integral_Ioi_cpow_of_lt ha hn0, integral_Ioi_cpow_of_lt hb hn0,
    Complex.ofReal_natCast,
    show -s - 1 + 1 = -s by ring, show -s - 2 + 1 = -s - 1 by ring,
    show (n : ℂ) * (-(n : ℂ) ^ (-s - 1) / (-s - 1)) = -(n : ℂ) ^ (-s) / (-s - 1) by
      have : (n : ℂ) * (n : ℂ) ^ (-s - 1) = (n : ℂ) ^ (-s) := by
        calc (n : ℂ) * (n : ℂ) ^ (-s - 1) = (n : ℂ) ^ (-s - 1) * (n : ℂ) ^ (1 : ℂ) := by
              rw [Complex.cpow_one, mul_comm]
          _ = (n : ℂ) ^ ((-s - 1) + 1) := (Complex.cpow_add _ _ hnC).symm
          _ = (n : ℂ) ^ (-s) := by rw [sub_add_cancel]
      rw [mul_div_assoc', mul_neg, this]]
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hns1 : -s - 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  field_simp [hs0, hs1, hns, hns1]; ring

private lemma mxPsi_mellin_real {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun x : ℝ => max (x - n) 0 * x ^ (-σ - 2)) (Ioi 1) ∧
    ∫ x in Ioi (1 : ℝ), max (x - n) 0 * x ^ (-σ - 2) = (n : ℝ) ^ (-σ) / (σ * (σ + 1)) := by
  have hC := mxPsi_mellin hn (s := (σ : ℂ)) (by simpa using hσ)
  have hre_eq : ∀ x ∈ Ioi (1 : ℝ),
      (((max (x - n) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-(σ : ℂ) - 2)) =
        ((max (x - n) 0 * x ^ (-σ - 2) : ℝ) : ℂ) := fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le]; simp
  have hintC := hC.1.congr_fun hre_eq measurableSet_Ioi
  have hintR : IntegrableOn (fun x : ℝ => max (x - n) 0 * x ^ (-σ - 2)) (Ioi 1) := by
    simpa [IntegrableOn, Function.comp_def] using Complex.reCLM.integrable_comp hintC
  refine ⟨hintR, ?_⟩
  have hv := hC.2
  rw [setIntegral_congr_fun measurableSet_Ioi hre_eq, integral_complex_ofReal] at hv
  have hv_re := congrArg Complex.re hv
  simp only [Complex.ofReal_re] at hv_re
  rw [hv_re]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : ((n : ℂ) ^ (-(σ : ℂ)) / ((σ : ℂ) * ((σ : ℂ) + 1))) =
      (((n : ℝ) ^ (-σ) / (σ * (σ + 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_cpow hn0.le]; simp
  rw [hcast, Complex.ofReal_re]

private lemma mellin_psi1 {w : ℂ} (hw : 1 < w.re) :
    mellin (fun x : ℝ => (psi1 x : ℂ)) (-(w + 1)) =
      -(deriv riemannZeta w / riemannZeta w) / (w * (w + 1)) := by
  rw [mellin]
  have hzero : ∀ t ∈ Ioi (0 : ℝ) \ Ioi 1, (t : ℂ) ^ (-(w + 1) - 1) • ((psi1 t : ℝ) : ℂ) = 0 :=
    fun t ht => by rw [psi1_eq_zero_of_le_one (not_lt.1 ht.2)]; simp
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) hzero]
  simp_rw [smul_eq_mul, mul_comm ((_ : ℂ) ^ (-(w + 1) - 1)), show -(w + 1) - 1 = -w - 2 by ring]
  let F : ℕ → ℝ → ℂ := fun n x => ((Λ n : ℝ) : ℂ) * (((max (x - n) 0 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 2))
  have hint : ∀ n, IntegrableOn (F n) (Ioi 1) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · exact (mxPsi_mellin hn hw).1.const_mul _
  have hnorm : ∀ n, ∫ x in Ioi (1 : ℝ), ‖F n x‖ = Λ n * (n : ℝ) ^ (-w.re) / (w.re * (w.re + 1)) := fun n => by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ => Λ n * (max (x - n) 0 * x ^ (-w.re - 2))) (fun x hx => by
        have hx0 : 0 < x := zero_lt_one.trans hx
        simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (le_max_right _ _), Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        congr 3),
      integral_const_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [(mxPsi_mellin_real hn hw).2]; ring
  have hsum : Summable (fun n => ∫ x in Ioi (1 : ℝ), ‖F n x‖) := by
    simp_rw [hnorm]; exact (summable_vonMangoldt_rpow hw).div_const _
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (psi1 x : ℂ) * (x : ℂ) ^ (-w - 2) = ∑' n, F n x := fun x _ => by
    rw [psi1_eq_tsum, Complex.ofReal_tsum, ← tsum_mul_right]
    congr 1; funext n; simp only [F]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hint hsum]
  have hterm : ∀ n : ℕ, ∫ x in Ioi (1 : ℝ), F n x = LSeries.term ↗Λ w n / (w * (w + 1)) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · simp only [F]
      rw [integral_const_mul, (mxPsi_mellin hn hw).2, LSeries.term_of_ne_zero hn.ne', cpow_neg]; ring
  simp_rw [hterm]
  rw [tsum_div_const, ← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw]
  ring

private lemma mellinConvergent_psi1 {σ₀ : ℝ} (hσ : 1 < σ₀) :
    MellinConvergent (fun x : ℝ => (psi1 x : ℂ)) ((-(σ₀ + 1) : ℝ) : ℂ) := by
  unfold MellinConvergent
  have hI1_real : IntegrableOn (fun x : ℝ => |psi1 x| * x ^ (-σ₀ - 2)) (Ioi 1) := by
    have key := integrable_tsum_of_nonneg (μ := volume.restrict (Ioi (1 : ℝ)))
      (φ := fun n x => Λ n * (max (x - n) 0 * x ^ (-σ₀ - 2)))
      (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (mxPsi_mellin_real hn hσ).1.const_mul _)
      (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)))
      (fun x => by
        have hN : x < ((⌊x⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one x]
        refine summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 2)) fun n hn => ?_
        rw [Finset.mem_range, not_lt] at hn
        have hxn : x < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
        rw [max_eq_right (by linarith), zero_mul, mul_zero])
      (by
        have : (fun n => ∫ x in Ioi (1 : ℝ), Λ n * (max (x - n) 0 * x ^ (-σ₀ - 2))) =
            fun n : ℕ => Λ n * (n : ℝ) ^ (-σ₀) / (σ₀ * (σ₀ + 1)) := by
          funext n; rw [integral_const_mul]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [(mxPsi_mellin_real hn hσ).2]; ring
        rw [this]; exact (summable_vonMangoldt_rpow hσ).div_const _)
    refine key.mono' (by have := psi1_measurable; fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxp : 0 ≤ x ^ (-σ₀ - 2) := Real.rpow_nonneg hx0.le _
    have hnn : 0 ≤ psi1 x := by
      rw [psi1_eq_tsum]
      exact tsum_nonneg fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hxp), abs_of_nonneg hnn, psi1_eq_tsum,
      ← tsum_mul_right]
    exact le_of_eq (tsum_congr fun n => by ring)
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((-(σ₀ + 1) : ℝ) : ℂ) - 1) • ((psi1 t : ℝ) : ℂ)) (Ioi 1) := by
    refine hI1_real.mono'
      (((Complex.continuous_ofReal.measurable.pow_const _).smul
        (Complex.continuous_ofReal.measurable.comp psi1_measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.norm_real,
      Real.norm_eq_abs]
    simp only [sub_re, ofReal_re, one_re]
    rw [show -(σ₀ + 1) - 1 = -σ₀ - 2 by ring, mul_comm]
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact (integrableOn_zero.congr_fun (fun t ht => by simp [psi1_eq_zero_of_le_one ht.2])
    measurableSet_Ioc).union hI1

private lemma perron_integrable_Fpsi {x : ℝ} (hx : 0 < x) {σ₀ : ℝ} (hσ : 1 < σ₀) :
    Integrable (fun t : ℝ => Fpsi x (pt σ₀ t)) := by
  have hcont : Continuous (fun t : ℝ => Fpsi x (pt σ₀ t)) := by
    have hU : ∀ t : ℝ, 1 < (pt σ₀ t).re := fun t => by simpa [pt] using hσ
    have hzd : DifferentiableOn ℂ riemannZeta {s : ℂ | 1 < s.re} := fun s hs =>
      (differentiableAt_riemannZeta (fun h => by rw [h] at hs; simp at hs)).differentiableWithinAt
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hderiv : ContinuousOn (deriv riemannZeta) {s : ℂ | 1 < s.re} :=
      ((hzd.analyticOnNhd hopen).deriv).continuousOn
    have hline : Continuous (fun t : ℝ => pt σ₀ t) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    unfold Fpsi
    refine Continuous.div (Continuous.mul (Continuous.neg (Continuous.div
      (hderiv.comp_continuous hline hU) (hzd.continuousOn.comp_continuous hline hU)
      (fun t => riemannZeta_ne_zero_of_one_lt_re (hU t))))
      ((hline.add continuous_const).const_cpow (Or.inl (by exact_mod_cast hx.ne'))))
      (hline.mul (hline.add continuous_const)) fun t => ?_
    have h1 := hU t
    exact mul_ne_zero (fun h => by rw [h] at h1; norm_num at h1)
      (fun h => by have := congrArg Complex.re h; simp [pt] at this; linarith)
  have hS : 0 ≤ ∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ := tsum_nonneg fun _ => norm_nonneg _
  have hs_sum : LSeriesSummable ↗Λ (σ₀ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      ((∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖) * x ^ (σ₀ + 1)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hre : 1 < (pt σ₀ t).re := by simpa [pt] using hσ
  have hre' : (pt σ₀ t).re = σ₀ := by simp [pt]
  have hFeq : Fpsi x (pt σ₀ t) = LSeries ↗Λ (pt σ₀ t) * (x : ℂ) ^ (pt σ₀ t + 1) / (pt σ₀ t * (pt σ₀ t + 1)) := by
    unfold Fpsi; rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]; ring
  have hL : ‖LSeries ↗Λ (pt σ₀ t)‖ ≤ ∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ := by
    have heq : ∀ n, ‖LSeries.term ↗Λ (pt σ₀ t) n‖ = ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ := fun n => by
      simp [LSeries.norm_term_eq, hre']
    calc ‖∑' n, LSeries.term ↗Λ (pt σ₀ t) n‖ ≤ ∑' n, ‖LSeries.term ↗Λ (pt σ₀ t) n‖ :=
          norm_tsum_le_tsum_norm (hs_sum.norm.congr fun n => (heq n).symm)
      _ = _ := by simp_rw [heq]
  have hD : 1 + t ^ 2 ≤ ‖pt σ₀ t * (pt σ₀ t + 1)‖ := by
    have hn1 : ‖pt σ₀ t‖ ^ 2 = σ₀ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt]; ring
    have hn2 : ‖pt σ₀ t + 1‖ ^ 2 = (σ₀ + 1) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt]; ring
    have key : (1 + t ^ 2) ^ 2 ≤ (σ₀ ^ 2 + t ^ 2) * ((σ₀ + 1) ^ 2 + t ^ 2) := by
      rw [sq]; exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    rw [norm_mul]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
      (key.trans (by rw [mul_pow, hn1, hn2]))
  rw [hFeq, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    show (pt σ₀ t + 1).re = σ₀ + 1 by simp [pt]]
  have hx' : 0 < x ^ (σ₀ + 1) := Real.rpow_pos_of_pos hx (σ₀ + 1)
  calc ‖LSeries ↗Λ (pt σ₀ t)‖ * x ^ (σ₀ + 1) / ‖pt σ₀ t * (pt σ₀ t + 1)‖
      ≤ (∑' n, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖) * x ^ (σ₀ + 1) / (1 + t ^ 2) :=
        div_le_div₀ (mul_nonneg hS hx'.le) (mul_le_mul_of_nonneg_right hL hx'.le) (by positivity) hD
    _ = _ := by rw [div_eq_mul_inv]

private lemma perron_psi1 (x : ℝ) (hx : 1 ≤ x) (σ₀ : ℝ) (hσ : 1 < σ₀) :
    Integrable (fun t : ℝ => Fpsi x (pt σ₀ t)) ∧
    ((psi1 x : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Fpsi x (pt σ₀ t) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  refine ⟨perron_integrable_Fpsi hx0 hσ, ?_⟩
  have hVI : VerticalIntegrable (mellin (fun u : ℝ => (psi1 u : ℂ))) (-(σ₀ + 1)) := by
    unfold VerticalIntegrable
    have hF := (perron_integrable_Fpsi one_pos hσ).comp_neg
    refine hF.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    have hre : 1 < (pt σ₀ (-t)).re := by simpa [pt] using hσ
    rw [show ((-(σ₀ + 1) : ℝ) : ℂ) + t * I = -(pt σ₀ (-t) + 1) by simp [pt]; ring, mellin_psi1 hre]
    unfold Fpsi; simp [Complex.one_cpow]
  have hinv := mellinInv_mellin_eq (-(σ₀ + 1)) (fun u : ℝ => (psi1 u : ℂ)) hx0
    (mellinConvergent_psi1 hσ) hVI (psi1_continuousAt x)
  rw [← hinv, mellinInv, Complex.real_smul]
  push_cast; congr 1
  rw [← integral_neg_eq_self (fun t : ℝ => Fpsi x (pt σ₀ t)) volume]
  congr 1; funext t
  have hre : 1 < (pt σ₀ (-t)).re := by simpa [pt] using hσ
  rw [show -((σ₀ : ℂ) + 1) + t * I = -(pt σ₀ (-t) + 1) by simp [pt]; ring, mellin_psi1 hre, neg_neg]
  unfold Fpsi; rw [smul_eq_mul]; ring

private lemma rectShift_Fpsi {x b T : ℝ} (hx : 0 < x) (hb0 : 0 < b) (hb1 : b < 1) (hT : 0 < T)
    (hz : ∀ w : ℂ, b ≤ w.re → w.re ≤ 2 → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0) :
    rectInt (Fpsi x) b 2 (-T) T = 2 * (Real.pi : ℂ) * I * ((x : ℂ) ^ 2 / 2) := by
  let K : ℂ → ℂ := fun w => (x : ℂ) ^ (w + 1) / (w * (w + 1))
  let U : Set ℂ := {w : ℂ | zetaOne w ≠ 0 ∧ w ≠ 0 ∧ w + 1 ≠ 0}
  have hUo : IsOpen U :=
    (isOpen_ne_fun differentiable_zetaOne.continuous continuous_const).inter
      (isOpen_ne.inter (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const))
  have h1U : (1 : ℂ) ∈ U := ⟨by simp [zetaOne_one], one_ne_zero, by norm_num⟩
  have hU_sub : (Set.uIcc b 2 ×ℂ Set.uIcc (-T) T) ⊆ U := by
    intro w hw
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have hw1p : w + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hw.1.1]
    refine ⟨?_, hw0, hw1p⟩
    rw [zetaOne_ne_zero_iff]
    by_cases hw1 : w = 1
    · exact Or.inl hw1
    · exact Or.inr (hz w hw.1.1 hw.1.2 (abs_le.mpr hw.2) hw1)
  have hKdiff : DifferentiableOn ℂ K U := fun w hw => by
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    exact (((differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hw.2.1 hw.2.2)).differentiableWithinAt
  let G : ℂ → ℂ := fun w => dslope K 1 w - (deriv zetaOne w / zetaOne w) * K w
  have hGdiff : DifferentiableOn ℂ G (Set.uIcc b 2 ×ℂ Set.uIcc (-T) T) := by
    refine ((differentiableOn_dslope (hUo.mem_nhds h1U)).mpr hKdiff).sub ?_ |>.mono hU_sub
    intro w hw
    exact (((differentiable_zetaOne.deriv w).div (differentiable_zetaOne w) hw.1).mul
      (hKdiff.differentiableAt (hUo.mem_nhds hw))).differentiableWithinAt
  have hK1 : K 1 = (x : ℂ) ^ 2 / 2 := by
    simp only [K, one_add_one_eq_two, one_mul]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hGeq : ∀ w : ℂ, w ≠ 1 → w ∈ U →
      Fpsi x w = G w + ((x : ℂ) ^ 2 / 2) / (w - 1) := by
    intro w hw1 hwU
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hwz : riemannZeta w ≠ 0 := (zetaOne_ne_zero_iff.mp hwU.1).resolve_left hw1
    have hdsl := sub_smul_dslope K 1 w
    simp only [smul_eq_mul] at hdsl
    have hKw : K w = K 1 + (w - 1) * dslope K 1 w := by linear_combination -hdsl
    have hF : Fpsi x w = ((w - 1)⁻¹ - deriv zetaOne w / zetaOne w) * K w := by
      unfold Fpsi K
      rw [logDeriv_riemannZeta_eq_neg_inv_add hw1 hwz]
      ring
    rw [hF, sub_mul]
    conv_lhs => lhs; rw [hKw, hK1]
    simp only [G]
    field_simp [hw1']; ring
  let g_ext : ℂ → ℂ := fun w => G w + ((x : ℂ) ^ 2 / 2) / (w - 1)
  have hrect_eq : rectInt (Fpsi x) b 2 (-T) T = rectInt g_ext b 2 (-T) T := by
    unfold rectInt
    have congr_seg : ∀ (γ : ℝ → ℂ) (s t : ℝ),
        (∀ u ∈ Set.uIcc s t, γ u ∈ Set.uIcc b 2 ×ℂ Set.uIcc (-T) T ∧ γ u ≠ 1) →
        ∫ u in s..t, Fpsi x (γ u) = ∫ u in s..t, g_ext (γ u) := fun γ s t h =>
      intervalIntegral.integral_congr fun u hu => hGeq _ (h u hu).2 (hU_sub (h u hu).1)
    rw [congr_seg (fun x => pt x (-T)) b 2 (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩,
           fun h => by have := congrArg Complex.im h; simp [pt] at this; linarith⟩),
        congr_seg (fun x => pt x T) b 2 (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simpa [pt] using hu, by simp [pt]⟩,
           fun h => by have := congrArg Complex.im h; simp [pt] at this; linarith⟩),
        congr_seg (fun t => pt 2 t) (-T) T (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩,
           fun h => by have := congrArg Complex.re h; simp [pt] at this⟩),
        congr_seg (fun t => pt b t) (-T) T (fun u hu =>
          ⟨Complex.mem_reProdIm.2 ⟨by simp [pt], by simpa [pt] using hu⟩,
           fun h => by have := congrArg Complex.re h; simp [pt] at this; linarith⟩)]
  rw [hrect_eq]
  exact rectInt_simple_pole g_ext G ((x : ℂ) ^ 2 / 2) 1 b 2 (-T) T
    (by simpa using hb1) (by norm_num) (by simp; linarith) (by simpa using hT) hGdiff
    (fun _ _ => rfl)

private lemma Fpsi_continuousOn_rectBoundary {x b T : ℝ} (hx : 0 < x) (hb0 : 0 < b) (hb1 : b < 1)
    (hT : 0 < T) (hz : ∀ w : ℂ, b ≤ w.re → w.re ≤ 2 → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0) :
    IntervalIntegrable (fun u : ℝ => Fpsi x (pt u (-T))) volume b 2 ∧
    IntervalIntegrable (fun u : ℝ => Fpsi x (pt u T)) volume b 2 ∧
    IntervalIntegrable (fun t : ℝ => Fpsi x (pt 2 t)) volume (-T) T ∧
    IntervalIntegrable (fun t : ℝ => Fpsi x (pt b t)) volume (-T) T := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hdz : ContinuousOn (deriv riemannZeta) {w : ℂ | w ≠ 1} :=
    (hzd.deriv isOpen_ne).continuousOn
  have seg : ∀ (γ : ℝ → ℂ) (s t : ℝ), Continuous γ →
      (∀ u ∈ Set.uIcc s t, b ≤ (γ u).re ∧ (γ u).re ≤ 2 ∧ |(γ u).im| ≤ T ∧ γ u ≠ 1) →
      IntervalIntegrable (fun u => Fpsi x (γ u)) volume s t := fun γ s t hγ h => by
    refine ContinuousOn.intervalIntegrable ?_
    unfold Fpsi
    refine ContinuousOn.div (ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.div
      (hdz.comp hγ.continuousOn fun u hu => (h u hu).2.2.2)
      (hzd.continuousOn.comp hγ.continuousOn fun u hu => (h u hu).2.2.2)
      (fun u hu => hz _ (h u hu).1 (h u hu).2.1 (h u hu).2.2.1 (h u hu).2.2.2)))
      ((hγ.continuousOn.add continuousOn_const).const_cpow (Or.inl hxC)))
      (hγ.continuousOn.mul (hγ.continuousOn.add continuousOn_const)) fun u hu => ?_
    have hr := (h u hu).1
    exact mul_ne_zero (fun h0 => by rw [h0] at hr; simp at hr; linarith)
      (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine seg (fun u => pt u (-T)) b 2 (continuous_pt_horiz (-T)) fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact ⟨by simpa [pt] using hu.1, by simpa [pt] using hu.2,
      by simp [pt, abs_of_pos hT], fun h => by have := congrArg Complex.im h; simp [pt] at this; linarith⟩
  · refine seg (fun u => pt u T) b 2 (continuous_pt_horiz T) fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact ⟨by simpa [pt] using hu.1, by simpa [pt] using hu.2,
      by simp [pt, abs_of_pos hT], fun h => by have := congrArg Complex.im h; simp [pt] at this; linarith⟩
  · refine seg (fun t => pt 2 t) (-T) T (continuous_pt_vert 2) fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact ⟨by simp [pt]; linarith, by simp [pt], by simpa [pt] using abs_le.mpr hu,
      fun h => by have := congrArg Complex.re h; simp [pt] at this⟩
  · refine seg (fun t => pt b t) (-T) T (continuous_pt_vert b) fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact ⟨by simp [pt], by simp [pt]; linarith, by simpa [pt] using abs_le.mpr hu,
      fun h => by have := congrArg Complex.re h; simp [pt] at this; linarith⟩

/-- Key exact integral identity for the finite-difference kernel on `|t| ≤ U`:
`((a+h)^{w+1} - a^{w+1}) / (w+1) = ∫_a^{a+h} u^w du`, giving norm `≤ (a+h)^{Re(w)} * h`. -/
private lemma norm_cpow_diff_div_le {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {w : ℂ} (hw : 0 < w.re) :
    ‖((a + h : ℂ) ^ (w + 1) - (a : ℂ) ^ (w + 1)) / (w + 1)‖ ≤ (a + h) ^ w.re * h := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]; intro hmem; linarith [hmem.1]
  have hne : w ≠ -1 := fun heq => by have := congrArg Complex.re heq; simp at this; linarith
  have hint : ∫ u in a..(a + h), (u : ℂ) ^ w =
      (((a + h : ℝ) : ℂ) ^ (w + 1) - (a : ℂ) ^ (w + 1)) / (w + 1) :=
    integral_cpow (Or.inr ⟨hne, h0⟩)
  push_cast at hint
  rw [← hint]
  have hbd : ∀ u ∈ Set.uIoc a (a + h), ‖(u : ℂ) ^ w‖ ≤ (a + h) ^ w.re := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans ha hu.1)]
    exact Real.rpow_le_rpow (lt_trans ha hu.1).le hu.2 hw.le
  calc ‖∫ u in a..(a + h), (u : ℂ) ^ w‖ ≤ (a + h) ^ w.re * |(a + h) - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (a + h) ^ w.re * h := by rw [add_sub_cancel_left, abs_of_pos hh]

/-- Exact elementary tail integral `∫_{t > U} (1 + log(t + 2)) / t² dt ≤ (2 + log(U + 2)) / U`. -/
private lemma integral_tail_log_div_sq_clean {U : ℝ} (hU : 1 ≤ U) :
    IntegrableOn (fun t : ℝ => (1 + Real.log (t + 2)) / t ^ 2) (Ioi U) ∧
    ∫ t in Ioi U, (1 + Real.log (t + 2)) / t ^ 2 ≤ (2 + Real.log (U + 2)) / U := by
  have hU0 : 0 < U := by linarith
  have hder : ∀ t ∈ Ici U, HasDerivAt (fun x : ℝ => -(2 + Real.log (x + 2)) / x)
      ((2 + Real.log (t + 2) - t / (t + 2)) / t ^ 2) t := fun t ht => by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hU0 ht).ne'
    have ht2 : t + 2 ≠ 0 := (by linarith [show U ≤ t from ht] : 0 < t + 2).ne'
    have h1 : HasDerivAt (fun x : ℝ => -(2 + Real.log (x + 2))) (-(t + 2)⁻¹) t := by
      have hlog : HasDerivAt (fun x : ℝ => Real.log (x + 2)) (t + 2)⁻¹ t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log ht2).comp t ((hasDerivAt_id' t).add_const (2 : ℝ))
      exact (hlog.const_add (2 : ℝ)).neg
    refine (h1.div (hasDerivAt_id' t) ht0).congr_deriv ?_
    field_simp [ht0, ht2]; ring
  have hdom_G' : IntegrableOn (fun t : ℝ => (2 + Real.log (t + 2) - t / (t + 2)) / t ^ 2) (Ioi U) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hU0).const_mul 6).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hlogc : ContinuousOn (fun t : ℝ => Real.log (t + 2)) (Ioi U) :=
        ContinuousOn.log (continuousOn_id.add continuousOn_const) (fun t ht => by
          linarith [show U < t from ht])
      exact ((continuousOn_const.add hlogc).sub
        (continuousOn_id.div (continuousOn_id.add continuousOn_const) (fun t ht => by
          change t + 2 ≠ 0; linarith [show U < t from ht]))).div
        (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (lt_trans hU0 ht).ne')
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht1 : 1 < t := lt_of_le_of_lt hU ht
      have ht0 : 0 < t := by linarith
      have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ t + 2) (by norm_num : 0 < (1 / 2 : ℝ))
      rw [← Real.sqrt_eq_rpow] at hlog
      have hsq : Real.sqrt (t + 2) ≤ 2 * Real.sqrt t :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt ht0.le]⟩
      have h1 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
      have h2 : t / (t + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h3 : 0 ≤ t / (t + 2) := by positivity
      have h4 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1.le
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg t))]
      have hid : t ^ (-(3 / 2 : ℝ)) = Real.sqrt t / t ^ 2 := by
        rw [show -(3 / 2 : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub ht0,
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [hid, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  have htend : Tendsto (fun x : ℝ => -(2 + Real.log (x + 2)) / x) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (6 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ t + 2) (by norm_num : 0 < (1 / 2 : ℝ))
    rw [← Real.sqrt_eq_rpow] at hlog
    have hsq : Real.sqrt (t + 2) ≤ 2 * Real.sqrt t :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt ht0.le]⟩
    have h4 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht.le
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht0,
      abs_of_nonneg (by linarith [Real.log_nonneg (by linarith : 1 ≤ t + 2)])]
    have hid : t ^ (-(1 / 2 : ℝ)) = Real.sqrt t / t := by
      rw [show -(1 / 2 : ℝ) = 1 / 2 - (1 : ℕ) by norm_num, Real.rpow_sub ht0,
        Real.rpow_natCast, pow_one, Real.sqrt_eq_rpow]
    rw [hid, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hder hdom_G' htend
  have hint_f : IntegrableOn (fun t : ℝ => (1 + Real.log (t + 2)) / t ^ 2) (Ioi U) := by
    refine hdom_G'.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hlogc : ContinuousOn (fun t : ℝ => Real.log (t + 2)) (Ioi U) :=
        ContinuousOn.log (continuousOn_id.add continuousOn_const) (fun t ht => by linarith [show U < t from ht])
      exact (continuousOn_const.add hlogc).div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (lt_trans hU0 ht).ne')
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht0 : 0 < t := lt_trans hU0 ht
      have h1 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith [show U < t from ht])
      have h2 : t / (t + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg t))]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  refine ⟨hint_f, ?_⟩
  have hle : ∫ t in Ioi U, (1 + Real.log (t + 2)) / t ^ 2 ≤
      ∫ t in Ioi U, (2 + Real.log (t + 2) - t / (t + 2)) / t ^ 2 := by
    refine setIntegral_mono_on hint_f hdom_G' measurableSet_Ioi fun t ht => ?_
    have h2 : t / (t + 2) ≤ 1 := (div_le_one (by linarith [show U < t from ht])).mpr (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  rw [hftc, zero_sub, neg_div, neg_neg] at hle
  exact hle

/-- Core finite-difference contour-shift bound on `Re(s) = b ∈ (1/2, 1)` under RH:
for all `1 ≤ a`, `0 < h ≤ a`,
`|(ψ₁(a + h) - ψ₁(a)) / h - (a + h / 2)| ≤ K * (a + h)^b * (2 + log ((a + h)/h + 2))^2`. -/
private lemma psi1_finite_diff_bound (hRH : RiemannHypothesis) {b : ℝ} (hb0 : 1 / 2 < b) (hb1 : b < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a h : ℝ, 1 ≤ a → 0 < h → h ≤ a →
      |(psi1 (a + h) - psi1 a) / h - (a + h / 2)| ≤
        K * (a + h) ^ b * (2 + Real.log ((a + h) / h + 2)) ^ 2 := by
  have hzf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 :=
    fun _ hs hs1 => riemannZeta_ne_zero_of_RH hRH hs hs1
  obtain ⟨C₀, hC₀, hstrip⟩ := logDeriv_fixed_strip le_rfl hb0 hb1 hzf
  obtain ⟨C₁, hC₁, hline⟩ := logDeriv_vertical_line_bound le_rfl hb0 hb1 hzf
  refine ⟨3 + 12 * C₁, by positivity, fun a h ha hh hha => ?_⟩
  have ha0 : 0 < a := by linarith
  have hah : 1 ≤ a + h := by linarith
  have hah0 : 0 < a + h := by linarith
  have hb2 : b ≤ 2 := by linarith
  obtain ⟨hint1, hper1⟩ := perron_psi1 (a + h) hah 2 (by norm_num)
  obtain ⟨hint0, hper0⟩ := perron_psi1 a ha 2 (by norm_num)
  have hint_diff : Integrable (fun t : ℝ => Fdiff a h (pt 2 t)) := hint1.sub hint0
  have hper_diff : ((psi1 (a + h) - psi1 a : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Fdiff a h (pt 2 t) := by
    push_cast; rw [hper1, hper0, ← mul_sub, ← integral_sub hint1 hint0]; rfl
  -- Bound horizontal edges for T ≥ 3
  have hkb_psi : ∀ {x σ v : ℝ}, 1 ≤ x → b ≤ σ → σ ≤ 2 → 3 ≤ |v| →
      ‖Fpsi x (pt σ v)‖ ≤ C₀ * (1 + Real.log (|v| + 2)) * x ^ 3 / (|v| * |v|) := by
    intro x σ v hx hσ hσ2 hv
    have hx0 : 0 < x := by linarith
    have hd1 : |v| ≤ ‖pt σ v‖ := by simpa [pt] using Complex.abs_im_le_norm (pt σ v)
    have hd2 : |v| ≤ ‖pt σ v + 1‖ := by simpa [pt] using Complex.abs_im_le_norm (pt σ v + 1)
    have hden : |v| * |v| ≤ ‖pt σ v‖ * ‖pt σ v + 1‖ := mul_le_mul hd1 hd2 (abs_nonneg _) (norm_nonneg _)
    have hre_p : (pt σ v + 1).re = σ + 1 := by simp [pt]
    rw [Fpsi, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre_p]
    have hp : x ^ (σ + 1) ≤ x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_le_rpow_of_exponent_le hx (by linarith : σ + 1 ≤ (3 : ℝ))
    exact div_le_div₀ (by positivity [Real.log_nonneg (by linarith : 1 ≤ |v| + 2)])
      (mul_le_mul (hstrip σ v hσ hσ2 hv) hp (Real.rpow_nonneg hx0.le _)
        (mul_nonneg hC₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ |v| + 2)])))
      (mul_pos (by linarith) (by linarith)) hden
  -- Pick T large enough so tail error and both horizontal edges are ≤ h
  have hlim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Fdiff a h (pt 2 t)) atTop
      (𝓝 (∫ t, Fdiff a h (pt 2 t))) :=
    intervalIntegral_tendsto_integral hint_diff tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨t₀, h₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) h hh)
  let U : ℝ := (a + h) / h
  have hU2 : 2 ≤ U := by
    dsimp [U]; rw [le_div_iff₀ hh]; linarith
  have hU1 : 1 ≤ U := by linarith
  let Hconst := (C₀ * 4 * (a + h) ^ 3) * (2 - b)
  let T := max (max t₀ (max U 3)) (Hconst / h)
  have hT3 : 3 ≤ T := ((le_max_right U 3).trans (le_max_right t₀ _)).trans (le_max_left _ _)
  have hTU : U ≤ T := ((le_max_left U 3).trans (le_max_right t₀ _)).trans (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  have hE : ‖(∫ t, Fdiff a h (pt 2 t)) - (∫ t in (-T)..T, Fdiff a h (pt 2 t))‖ ≤ h := by
    rw [← dist_eq_norm, dist_comm]
    exact (h₀ T ((le_max_left t₀ _).trans (le_max_left _ _))).le
  have hH : ∀ v : ℝ, |v| = T → ‖∫ σ in b..2, Fdiff a h (pt σ v)‖ ≤ h := fun v hv => by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := 2)
      (f := fun σ : ℝ => Fdiff a h (pt σ v)) (C := (C₀ * 4 * (a + h) ^ 3) / T) (fun σ hσ => by
        rw [Set.uIoc_of_le hb2] at hσ
        have hk1 := hkb_psi hah hσ.1.le hσ.2 (hv ▸ hT3)
        have hk0 := hkb_psi ha hσ.1.le hσ.2 (hv ▸ hT3)
        rw [hv] at hk1 hk0
        have ha3 : a ^ 3 ≤ (a + h) ^ 3 := pow_le_pow_left₀ ha0.le (by linarith) 3
        have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < T + 2)
        have hsub : ‖Fdiff a h (pt σ v)‖ ≤ ‖Fpsi (a + h) (pt σ v)‖ + ‖Fpsi a (pt σ v)‖ :=
          norm_sub_le _ _
        refine hsub.trans ?_
        calc ‖Fpsi (a + h) (pt σ v)‖ + ‖Fpsi a (pt σ v)‖
            ≤ C₀ * (1 + Real.log (T + 2)) * (a + h) ^ 3 / (T * T) +
                C₀ * (1 + Real.log (T + 2)) * a ^ 3 / (T * T) := add_le_add hk1 hk0
          _ ≤ C₀ * (2 * T) * (a + h) ^ 3 / (T * T) + C₀ * (2 * T) * (a + h) ^ 3 / (T * T) := by
              gcongr <;> linarith
          _ = (C₀ * 4 * (a + h) ^ 3) / T := by field_simp; ring)
    rw [abs_of_nonneg (sub_nonneg.mpr hb2), div_mul_eq_mul_div] at hbd
    refine hbd.trans ?_
    rw [div_le_iff₀ hTpos]
    have h1 : Hconst / h ≤ T := le_max_right _ _
    rw [div_le_iff₀ hh] at h1
    dsimp [Hconst] at h1 ⊢; linarith
  -- Rectangle residue identity for Fdiff
  have hzRect : ∀ w : ℂ, b ≤ w.re → w.re ≤ 2 → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0 :=
    fun w h1 _ _ hne => hzf w (hb0.trans_le h1) hne
  have hreg1 := Fpsi_continuousOn_rectBoundary hah0 (by linarith) hb1 hTpos hzRect
  have hreg0 := Fpsi_continuousOn_rectBoundary ha0 (by linarith) hb1 hTpos hzRect
  have hr : rectInt (Fdiff a h) b 2 (-T) T =
      2 * (Real.pi : ℂ) * I * (((a + h : ℝ) : ℂ) ^ 2 / 2 - (a : ℂ) ^ 2 / 2) := by
    unfold Fdiff
    rw [rectInt_sub _ _ b 2 (-T) T hreg1.1 hreg0.1 hreg1.2.1 hreg0.2.1
          hreg1.2.2.1 hreg0.2.2.1 hreg1.2.2.2 hreg0.2.2.2,
        rectShift_Fpsi hah0 (by linarith) hb1 hTpos hzRect,
        rectShift_Fpsi ha0 (by linarith) hb1 hTpos hzRect]
    push_cast; ring
  -- Bound the vertical integral ∫_{-T}^T ‖Fdiff a h (pt b t)‖ dt by splitting at |t| ≤ U vs |t| > U
  have hL : ‖∫ t in (-T)..T, Fdiff a h (pt b t)‖ ≤
      12 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := by
    have hcont_left : ContinuousOn (fun t : ℝ => ‖Fdiff a h (pt b t)‖) (Set.Icc (-T) T) := by
      have hsub := (hreg1.2.2.2.sub hreg0.2.2.2)
      -- Directly prove continuity on ℝ
      have hU_ne : ∀ t : ℝ, pt b t ≠ 1 := fun t h => by
        have := congrArg Complex.re h; simp [pt] at this; linarith
      have hU_ne0 : ∀ t : ℝ, pt b t ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp [pt] at this; linarith
      have hU_ne1 : ∀ t : ℝ, pt b t + 1 ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp [pt] at this; linarith
      have hzd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
        fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      have hlineC : Continuous (fun t : ℝ => pt b t) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcF : ∀ x : ℝ, 0 < x → Continuous (fun t : ℝ => Fpsi x (pt b t)) := fun x hx0 => by
        unfold Fpsi
        exact Continuous.div (Continuous.mul (Continuous.neg (Continuous.div
          ((hzd.deriv isOpen_ne).continuousOn.comp_continuous hlineC hU_ne)
          (hzd.continuousOn.comp_continuous hlineC hU_ne)
          (fun t => hzf _ (by simpa [pt] using hb0) (hU_ne t))))
          ((hlineC.add continuous_const).const_cpow (Or.inl (by exact_mod_cast hx0.ne'))))
          (hlineC.mul (hlineC.add continuous_const)) (fun t => mul_ne_zero (hU_ne0 t) (hU_ne1 t))
      exact ((hcF (a + h) hah0).sub (hcF a ha0)).norm.continuousOn
    have hint_norm : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume (-T) T :=
      (hcont_left.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hsplit : ∫ t in (-T)..T, ‖Fdiff a h (pt b t)‖ =
        (∫ t in (-T)..(-U), ‖Fdiff a h (pt b t)‖) +
        (∫ t in (-U)..U, ‖Fdiff a h (pt b t)‖) +
        (∫ t in U..T, ‖Fdiff a h (pt b t)‖) := by
      have i1 : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume (-T) (-U) :=
        hint_norm.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
      have i2 : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume (-U) U :=
        hint_norm.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
      have i3 : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume U T :=
        hint_norm.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
    -- Region 1: |t| ≤ U
    have hmid : ∫ t in (-U)..U, ‖Fdiff a h (pt b t)‖ ≤
        8 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith)
      have hbd1 : ∀ t ∈ Set.Icc (-U) U, ‖Fdiff a h (pt b t)‖ ≤
          4 * C₁ * h * (a + h) ^ b * (1 + Real.log (U + 2)) * (|t| + 1)⁻¹ := fun t ht => by
        have htU : |t| ≤ U := abs_le.mpr ht
        have hF : Fdiff a h (pt b t) =
            -(deriv riemannZeta (pt b t) / riemannZeta (pt b t)) *
              ((((a + h : ℂ) ^ (pt b t + 1) - (a : ℂ) ^ (pt b t + 1)) / (pt b t + 1)) / pt b t) := by
          unfold Fdiff Fpsi; push_cast
          have h1 : pt b t ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [pt] at this; linarith
          have h2 : pt b t + 1 ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [pt] at this; linarith
          field_simp [h1, h2]; ring
        rw [hF, norm_mul, norm_neg]
        conv_lhs => rhs; rw [norm_div]
        have hnum := norm_cpow_diff_div_le ha0 hh (w := pt b t) (by simp [pt]; linarith)
        simp only [pt, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at hnum
        have hw1 : |t| ≤ ‖pt b t‖ := by simpa [pt] using Complex.abs_im_le_norm (pt b t)
        have hw2 : 1 / 2 ≤ ‖pt b t‖ := by
          have := Complex.abs_re_le_norm (pt b t); simp [pt] at this
          rw [abs_of_pos (by linarith)] at this; linarith
        have hden : (|t| + 1) / 4 ≤ ‖pt b t‖ := by linarith
        have hlog_le : 1 + Real.log (|t| + 2) ≤ 1 + Real.log (U + 2) := by
          have := Real.log_le_log (by linarith [abs_nonneg t]) (by linarith : |t| + 2 ≤ U + 2)
          linarith
        have hζ := (hline t).trans (mul_le_mul_of_nonneg_left hlog_le hC₁)
        have hdiv : ‖((a + h : ℂ) ^ (pt b t + 1) - (a : ℂ) ^ (pt b t + 1)) / (pt b t + 1)‖ / ‖pt b t‖ ≤
            ((a + h) ^ b * h) / ((|t| + 1) / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        calc ‖deriv riemannZeta (pt b t) / riemannZeta (pt b t)‖ *
              (‖((a + h : ℂ) ^ (pt b t + 1) - (a : ℂ) ^ (pt b t + 1)) / (pt b t + 1)‖ / ‖pt b t‖)
            ≤ (C₁ * (1 + Real.log (U + 2))) * (((a + h) ^ b * h) / ((|t| + 1) / 4)) :=
              mul_le_mul hζ hdiv (by positivity) (by positivity)
          _ = 4 * C₁ * h * (a + h) ^ b * (1 + Real.log (U + 2)) * (|t| + 1)⁻¹ := by field_simp
      have hinv_cont : Continuous (fun t : ℝ => (|t| + 1)⁻¹) :=
        Continuous.inv₀ (continuous_abs.add continuous_const)
          (fun t => by linarith [abs_nonneg t])
      have hinv_int : IntervalIntegrable (fun t : ℝ => (|t| + 1)⁻¹) volume (-U) U :=
        hinv_cont.intervalIntegrable _ _
      have hinv_val : ∫ t in (-U)..U, (|t| + 1)⁻¹ = 2 * Real.log (U + 1) := by
        have h1 : IntervalIntegrable (fun t : ℝ => (|t| + 1)⁻¹) volume (-U) 0 :=
          hinv_cont.intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun t : ℝ => (|t| + 1)⁻¹) volume 0 U :=
          hinv_cont.intervalIntegrable _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hpos : ∫ t in (0 : ℝ)..U, (|t| + 1)⁻¹ = Real.log (U + 1) := by
          have hc : ∫ t in (0 : ℝ)..U, (|t| + 1)⁻¹ = ∫ t in (0 : ℝ)..U, (t + 1)⁻¹ :=
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le (by linarith)] at ht; rw [abs_of_nonneg ht.1]
          rw [hc]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := U)
            (f := fun t : ℝ => Real.log (t + 1)) (f' := fun t : ℝ => (t + 1)⁻¹)
            (fun t ht => by
              rw [Set.uIcc_of_le (by linarith)] at ht
              simpa [Function.comp_def] using (Real.hasDerivAt_log (by linarith [ht.1] : t + 1 ≠ 0)).comp t
                ((hasDerivAt_id' t).add_const (1 : ℝ)))
            ((ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
              (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; change t + 1 ≠ 0; linarith [ht.1])).intervalIntegrable)
          simpa using hftc
        have hneg : ∫ t in (-U)..(0 : ℝ), (|t| + 1)⁻¹ = ∫ t in (0 : ℝ)..U, (|t| + 1)⁻¹ := by
          have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := U) (fun t : ℝ => (|t| + 1)⁻¹)
          simpa [abs_neg] using this.symm
        rw [hneg, hpos]; ring
      have hint_mid : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume (-U) U :=
        hint_norm.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
      calc ∫ t in (-U)..U, ‖Fdiff a h (pt b t)‖
          ≤ ∫ t in (-U)..U, (4 * C₁ * h * (a + h) ^ b * (1 + Real.log (U + 2))) * (|t| + 1)⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) hint_mid (hinv_int.const_mul _) hbd1
        _ = (4 * C₁ * h * (a + h) ^ b * (1 + Real.log (U + 2))) * (2 * Real.log (U + 1)) := by
            rw [intervalIntegral.integral_const_mul, hinv_val]
        _ ≤ 8 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := by
            have hle1 : Real.log (U + 1) ≤ Real.log (U + 2) :=
              Real.log_le_log (by linarith) (by linarith)
            have hle2 : (1 + Real.log (U + 2)) * Real.log (U + 1) ≤ (2 + Real.log (U + 2)) ^ 2 := by
              nlinarith [Real.log_nonneg (by linarith : 1 ≤ U + 1)]
            have hfac : 0 ≤ 8 * C₁ * h * (a + h) ^ b := by positivity
            calc _ = (8 * C₁ * h * (a + h) ^ b) * ((1 + Real.log (U + 2)) * Real.log (U + 1)) := by ring
              _ ≤ (8 * C₁ * h * (a + h) ^ b) * (2 + Real.log (U + 2)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hle2 hfac
              _ = _ := by ring
    -- Region 2: U ≤ |t| ≤ T (both positive and negative tails!)
    have hbd2 : ∀ t : ℝ, U ≤ |t| → ‖Fdiff a h (pt b t)‖ ≤
        2 * C₁ * (a + h) ^ (b + 1) * ((1 + Real.log (|t| + 2)) / |t| ^ 2) := fun t ht => by
      have ht0 : 0 < |t| := by linarith
      have hF : Fdiff a h (pt b t) =
          -(deriv riemannZeta (pt b t) / riemannZeta (pt b t)) *
            ((a + h : ℂ) ^ (pt b t + 1) - (a : ℂ) ^ (pt b t + 1)) / (pt b t * (pt b t + 1)) := by
        unfold Fdiff Fpsi; push_cast; ring
      rw [hF, norm_div, norm_mul, norm_neg]
      have hnum : ‖(a + h : ℂ) ^ (pt b t + 1) - (a : ℂ) ^ (pt b t + 1)‖ ≤ 2 * (a + h) ^ (b + 1) := by
        have h1 : ‖((a + h : ℝ) : ℂ) ^ (pt b t + 1)‖ = (a + h) ^ (b + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hah0]; simp [pt]
        have h2 : ‖(a : ℂ) ^ (pt b t + 1)‖ = a ^ (b + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ha0]; simp [pt]
        have h3 : a ^ (b + 1) ≤ (a + h) ^ (b + 1) :=
          Real.rpow_le_rpow ha0.le (by linarith) (by linarith)
        push_cast at h1
        calc _ ≤ ‖(a + h : ℂ) ^ (pt b t + 1)‖ + ‖(a : ℂ) ^ (pt b t + 1)‖ := norm_sub_le _ _
          _ = (a + h) ^ (b + 1) + a ^ (b + 1) := by rw [h1, h2]
          _ ≤ 2 * (a + h) ^ (b + 1) := by linarith
      have hd1 : |t| ≤ ‖pt b t‖ := by simpa [pt] using Complex.abs_im_le_norm (pt b t)
      have hd2 : |t| ≤ ‖pt b t + 1‖ := by simpa [pt] using Complex.abs_im_le_norm (pt b t + 1)
      have hden : |t| ^ 2 ≤ ‖pt b t * (pt b t + 1)‖ := by
        rw [norm_mul, sq]; exact mul_le_mul hd1 hd2 (abs_nonneg _) (norm_nonneg _)
      calc ‖deriv riemannZeta (pt b t) / riemannZeta (pt b t)‖ *
            ‖(a + h : ℂ) ^ (pt b t + 1) - (a : ℂ) ^ (pt b t + 1)‖ / ‖pt b t * (pt b t + 1)‖
          ≤ (C₁ * (1 + Real.log (|t| + 2))) * (2 * (a + h) ^ (b + 1)) / |t| ^ 2 :=
            div_le_div₀ (by positivity [Real.log_nonneg (by linarith : 1 ≤ |t| + 2)])
              (mul_le_mul (hline t) hnum (norm_nonneg _)
                (mul_nonneg hC₁ (by linarith [Real.log_nonneg (by linarith : 1 ≤ |t| + 2)])))
              (pow_pos ht0 2) hden
        _ = 2 * C₁ * (a + h) ^ (b + 1) * ((1 + Real.log (|t| + 2)) / |t| ^ 2) := by ring
    obtain ⟨htail_int, htail_le⟩ := integral_tail_log_div_sq_clean hU1
    have htail_pos : ∫ t in U..T, ‖Fdiff a h (pt b t)‖ ≤
        2 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) := by
      have hint_UT : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume U T :=
        hint_norm.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
      have hint_g : IntervalIntegrable (fun t : ℝ => (1 + Real.log (t + 2)) / t ^ 2) volume U T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTU]
        exact htail_int.mono_set Set.Ioc_subset_Ioi_self
      calc ∫ t in U..T, ‖Fdiff a h (pt b t)‖
          ≤ ∫ t in U..T, (2 * C₁ * (a + h) ^ (b + 1)) * ((1 + Real.log (t + 2)) / t ^ 2) :=
            intervalIntegral.integral_mono_on hTU hint_UT (hint_g.const_mul _) fun t ht => by
              have h1 := hbd2 t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
              rwa [abs_of_pos (by linarith [ht.1])] at h1
        _ = (2 * C₁ * (a + h) ^ (b + 1)) * ∫ t in U..T, (1 + Real.log (t + 2)) / t ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 * C₁ * (a + h) ^ (b + 1)) * ∫ t in Ioi U, (1 + Real.log (t + 2)) / t ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [intervalIntegral.integral_of_le hTU]
            exact setIntegral_mono_set htail_int
              ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
                div_nonneg (by linarith [Real.log_nonneg (by linarith [show U < t from ht] : 1 ≤ t + 2)]) (sq_nonneg t))
              Set.Ioc_subset_Ioi_self.eventuallyLE
        _ ≤ (2 * C₁ * (a + h) ^ (b + 1)) * ((2 + Real.log (U + 2)) / U) :=
            mul_le_mul_of_nonneg_left htail_le (by positivity)
        _ = 2 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) := by
            have hpow_eq : (a + h) ^ (b + 1) / U = h * (a + h) ^ b := by
              rw [Real.rpow_add hah0, Real.rpow_one]; dsimp [U]; field_simp [hh.ne', hah0.ne']
            calc _ = 2 * C₁ * ((a + h) ^ (b + 1) / U) * (2 + Real.log (U + 2)) := by ring
              _ = _ := by rw [hpow_eq]; ring
    have htail_neg : ∫ t in (-T)..(-U), ‖Fdiff a h (pt b t)‖ ≤
        2 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) := by
      have hint_TU : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b t)‖) volume (-T) (-U) :=
        hint_norm.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
      have hcomp := intervalIntegral.integral_comp_neg (a := U) (b := T) (fun t : ℝ => ‖Fdiff a h (pt b t)‖)
      rw [← hcomp]
      have hint_neg : IntervalIntegrable (fun t : ℝ => ‖Fdiff a h (pt b (-t))‖) volume U T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hTU]
        exact hcont_left.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hint_g : IntervalIntegrable (fun t : ℝ => (1 + Real.log (t + 2)) / t ^ 2) volume U T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTU]
        exact htail_int.mono_set Set.Ioc_subset_Ioi_self
      calc ∫ t in U..T, ‖Fdiff a h (pt b (-t))‖
          ≤ ∫ t in U..T, (2 * C₁ * (a + h) ^ (b + 1)) * ((1 + Real.log (t + 2)) / t ^ 2) :=
            intervalIntegral.integral_mono_on hTU hint_neg (hint_g.const_mul _) fun t ht => by
              have h1 := hbd2 (-t) (by rw [abs_neg, abs_of_pos (by linarith [ht.1])]; exact ht.1)
              rwa [abs_neg, abs_of_pos (by linarith [ht.1])] at h1
        _ = (2 * C₁ * (a + h) ^ (b + 1)) * ∫ t in U..T, (1 + Real.log (t + 2)) / t ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 * C₁ * (a + h) ^ (b + 1)) * ((2 + Real.log (U + 2)) / U) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∫ t in U..T, (1 + Real.log (t + 2)) / t ^ 2
                ≤ ∫ t in Ioi U, (1 + Real.log (t + 2)) / t ^ 2 := by
                  rw [intervalIntegral.integral_of_le hTU]
                  exact setIntegral_mono_set htail_int
                    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
                      div_nonneg (by linarith [Real.log_nonneg (by linarith [show U < t from ht] : 1 ≤ t + 2)]) (sq_nonneg t))
                    Set.Ioc_subset_Ioi_self.eventuallyLE
              _ ≤ (2 + Real.log (U + 2)) / U := htail_le
        _ = 2 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) := by
            have hpow_eq : (a + h) ^ (b + 1) / U = h * (a + h) ^ b := by
              rw [Real.rpow_add hah0, Real.rpow_one]; dsimp [U]; field_simp [hh.ne', hah0.ne']
            calc _ = 2 * C₁ * ((a + h) ^ (b + 1) / U) * (2 + Real.log (U + 2)) := by ring
              _ = _ := by rw [hpow_eq]; ring
    have hlog_ge : 1 ≤ 2 + Real.log (U + 2) := by linarith [Real.log_nonneg (by linarith : 1 ≤ U + 2)]
    calc ‖∫ t in (-T)..T, Fdiff a h (pt b t)‖
        ≤ ∫ t in (-T)..T, ‖Fdiff a h (pt b t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = (∫ t in (-T)..(-U), ‖Fdiff a h (pt b t)‖) + (∫ t in (-U)..U, ‖Fdiff a h (pt b t)‖) +
            (∫ t in U..T, ‖Fdiff a h (pt b t)‖) := hsplit
      _ ≤ 2 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) +
            8 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 +
            2 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) :=
          add_le_add (add_le_add htail_neg hmid) htail_pos
      _ ≤ 12 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := by
          have hsq : 2 + Real.log (U + 2) ≤ (2 + Real.log (U + 2)) ^ 2 := by nlinarith
          have hfac : 0 ≤ 4 * C₁ * h * (a + h) ^ b := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsq hfac]
  -- Combine via `norm_sub_le_of_rect` and divide by `h`
  unfold rectInt at hr
  have hmain := norm_sub_le_of_rect ((psi1 (a + h) - psi1 a : ℝ) : ℂ)
    (((a + h : ℝ) : ℂ) ^ 2 / 2 - (a : ℂ) ^ 2 / 2)
    (∫ t in (-T)..T, Fdiff a h (pt 2 t)) (∫ t in (-T)..T, Fdiff a h (pt b t))
    ((∫ t, Fdiff a h (pt 2 t)) - (∫ t in (-T)..T, Fdiff a h (pt 2 t)))
    (∫ σ in b..2, Fdiff a h (pt σ (-T))) (∫ σ in b..2, Fdiff a h (pt σ T))
    (by simpa using hper_diff) hr
  have hreal : ((psi1 (a + h) - psi1 a : ℝ) : ℂ) - (((a + h : ℝ) : ℂ) ^ 2 / 2 - (a : ℂ) ^ 2 / 2) =
      (((psi1 (a + h) - psi1 a) - (h * a + h ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hmain
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have habs_le : |(psi1 (a + h) - psi1 a) - (h * a + h ^ 2 / 2)| ≤
      3 * h + 12 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := by
    calc |(psi1 (a + h) - psi1 a) - (h * a + h ^ 2 / 2)|
        ≤ 2 * Real.pi * |(psi1 (a + h) - psi1 a) - (h * a + h ^ 2 / 2)| :=
          le_mul_of_one_le_left (abs_nonneg _) hpi
      _ ≤ _ := hmain
      _ ≤ h + h + h + 12 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 :=
          add_le_add (add_le_add (add_le_add hE (hH (-T) (by rw [abs_neg, abs_of_pos hTpos])))
            (hH T (abs_of_pos hTpos))) hL
      _ = _ := by ring
  have hdiv_eq : (psi1 (a + h) - psi1 a) / h - (a + h / 2) =
      ((psi1 (a + h) - psi1 a) - (h * a + h ^ 2 / 2)) / h := by
    field_simp [hh.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have h1_pow : 1 ≤ (a + h) ^ b := Real.one_le_rpow hah (by linarith)
  have h1_log : 1 ≤ (2 + Real.log (U + 2)) ^ 2 := by
    have : 1 ≤ 2 + Real.log (U + 2) := by linarith [Real.log_nonneg (by linarith : 1 ≤ U + 2)]
    nlinarith
  have h1_prod : 1 ≤ (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := one_le_mul_of_one_le_of_one_le h1_pow h1_log
  calc |(psi1 (a + h) - psi1 a) - (h * a + h ^ 2 / 2)|
      ≤ 3 * h + 12 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := habs_le
    _ ≤ 3 * h * ((a + h) ^ b * (2 + Real.log (U + 2)) ^ 2) +
          12 * C₁ * h * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 := by nlinarith
    _ = (3 + 12 * C₁) * (a + h) ^ b * (2 + Real.log (U + 2)) ^ 2 * h := by ring

/-- Helper: absorb `(2 + log (2*x + 2))^2` into `x ^ d` for any `d > 0`. -/
private lemma log_sq_le_const_mul_rpow {d : ℝ} (hd : 0 < d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 2 ≤ x → (2 + Real.log (2 * x + 2)) ^ 2 ≤ M * x ^ d := by
  have hd2 : 0 < d / 2 := by linarith
  refine ⟨(2 + 4 ^ (d / 2) / (d / 2)) ^ 2, sq_nonneg _, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h4x : 2 * x + 2 ≤ 4 * x := by linarith
  have hlog : Real.log (2 * x + 2) ≤ (4 * x) ^ (d / 2) / (d / 2) :=
    (Real.log_le_log (by linarith) h4x).trans (Real.log_le_rpow_div (by linarith) hd2)
  have hmul : (4 * x) ^ (d / 2) = 4 ^ (d / 2) * x ^ (d / 2) :=
    Real.mul_rpow (by norm_num) hx0.le
  have h1x : 1 ≤ x ^ (d / 2) := Real.one_le_rpow (by linarith) hd2.le
  have hlin : 2 + Real.log (2 * x + 2) ≤ (2 + 4 ^ (d / 2) / (d / 2)) * x ^ (d / 2) := by
    have hlog' : Real.log (2 * x + 2) ≤ (4 ^ (d / 2) / (d / 2)) * x ^ (d / 2) := by
      rw [hmul, mul_div_right_comm] at hlog; exact hlog
    nlinarith [show 0 ≤ 4 ^ (d / 2) / (d / 2) by positivity]
  have hnn : 0 ≤ 2 + Real.log (2 * x + 2) := by linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * x + 2)]
  calc (2 + Real.log (2 * x + 2)) ^ 2
      ≤ ((2 + 4 ^ (d / 2) / (d / 2)) * x ^ (d / 2)) ^ 2 := pow_le_pow_left₀ hnn hlin 2
    _ = (2 + 4 ^ (d / 2) / (d / 2)) ^ 2 * (x ^ (d / 2)) ^ 2 := by ring
    _ = (2 + 4 ^ (d / 2) / (d / 2)) ^ 2 * x ^ d := by
        rw [← Real.rpow_natCast (x ^ (d / 2)) 2, ← Real.rpow_mul hx0.le]
        congr 2; push_cast; ring

/-- **Theorem 2 (SHARP Chebyshev `ψ(x)` Theorem under RH)**:
Under `RiemannHypothesis`, for every `ε > 0`, `|ψ(x) - x| ≤ C * x ^ (1/2 + ε)` for all `x ≥ 2`. -/
theorem RH_implies_chebyshevPsi_bound (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε) := by
  let u : ℝ := min ε (1 / 4)
  have hu : 0 < u := lt_min hε (by norm_num)
  let b : ℝ := 1 / 2 + u / 2
  have hb0 : 1 / 2 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith [min_le_right ε (1 / 4 : ℝ)]
  obtain ⟨K, hK, hdiff⟩ := psi1_finite_diff_bound hRH hb0 hb1
  obtain ⟨Mlog, hMlog, hlog⟩ := log_sq_le_const_mul_rpow (d := u / 2) (by linarith)
  let Cbig : ℝ := 1 + K * 2 ^ b * Mlog
  let Csmall : ℝ := chebyshevPsi 4 + 4
  have hCsmall : 0 ≤ Csmall := by
    dsimp [Csmall, chebyshevPsi]
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 ⌊(4 : ℝ)⌋₊) (fun n _ => ArithmeticFunction.vonMangoldt_nonneg (n := n))]
  refine ⟨max Cbig Csmall, le_max_of_le_right hCsmall, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  by_cases hx4 : 4 ≤ x
  · -- Main regime `x ≥ 4`: set `h = √x`, apply finite-difference sandwich on `(x, √x)` and `(x - √x, √x)`!
    let h := Real.sqrt x
    have hh0 : 0 < h := Real.sqrt_pos.mpr hx0
    have hh2 : 2 ≤ h := by
      dsimp [h]; rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
    have hh_half : h ≤ x / 2 := by
      have hsq : h * h = x := Real.mul_self_sqrt hx0.le
      nlinarith
    have hsand := psi1_diff_sandwich hx0.le hh0 (by linarith)
    -- Upper difference `(x, h)`:
    have hup := hdiff x h hx1 hh0 (by linarith)
    -- Lower difference `(x - h, h)`:
    have hlo := hdiff (x - h) h (by linarith) hh0 (by linarith)
    rw [sub_add_cancel] at hlo
    -- Simplify upper & lower error terms:
    have hU_up : (x + h) / h + 2 ≤ 2 * x + 2 := by
      have : (x + h) / h ≤ 2 * x := by rw [div_le_iff₀ hh0]; nlinarith
      linarith
    have hU_lo : x / h + 2 ≤ 2 * x + 2 := by
      have : x / h ≤ 2 * x := by rw [div_le_iff₀ hh0]; nlinarith
      linarith
    have hlog_up : (2 + Real.log ((x + h) / h + 2)) ^ 2 ≤ Mlog * x ^ (u / 2) := by
      have hpos_up : 0 ≤ (x + h) / h := by positivity
      have h1 : 0 ≤ 2 + Real.log ((x + h) / h + 2) := by
        linarith [Real.log_nonneg (by linarith : 1 ≤ (x + h) / h + 2)]
      have h2 : 2 + Real.log ((x + h) / h + 2) ≤ 2 + Real.log (2 * x + 2) := by
        linarith [Real.log_le_log (by linarith : 0 < (x + h) / h + 2) hU_up]
      exact (pow_le_pow_left₀ h1 h2 2).trans (hlog x hx)
    have hlog_lo : (2 + Real.log (x / h + 2)) ^ 2 ≤ Mlog * x ^ (u / 2) := by
      have hpos_lo : 0 ≤ x / h := by positivity
      have h1 : 0 ≤ 2 + Real.log (x / h + 2) := by
        linarith [Real.log_nonneg (by linarith : 1 ≤ x / h + 2)]
      have h2 : 2 + Real.log (x / h + 2) ≤ 2 + Real.log (2 * x + 2) := by
        linarith [Real.log_le_log (by linarith : 0 < x / h + 2) hU_lo]
      exact (pow_le_pow_left₀ h1 h2 2).trans (hlog x hx)
    have hpow_up : (x + h) ^ b ≤ 2 ^ b * x ^ b := by
      calc (x + h) ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = 2 ^ b * x ^ b := Real.mul_rpow (by norm_num) hx0.le
    have hpow_lo : x ^ b ≤ 2 ^ b * x ^ b := by
      have : 1 ≤ (2 : ℝ) ^ b := Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith [Real.rpow_nonneg hx0.le b]
    have hpow_combine : x ^ b * x ^ (u / 2) = x ^ (1 / 2 + u) := by
      rw [← Real.rpow_add hx0]; congr 1; dsimp [b]; ring
    have hpow_le_eps : x ^ (1 / 2 + u) ≤ x ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left ε (1 / 4 : ℝ)])
    have hh_le_pow : h / 2 ≤ 1 * x ^ (1 / 2 + u) := by
      rw [one_mul, show h = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x]
      have : x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 + u) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith [Real.rpow_nonneg hx0.le (1 / 2 : ℝ)]
    have herr_up : K * (x + h) ^ b * (2 + Real.log ((x + h) / h + 2)) ^ 2 ≤
        K * 2 ^ b * Mlog * x ^ (1 / 2 + u) := by
      calc K * (x + h) ^ b * (2 + Real.log ((x + h) / h + 2)) ^ 2
          ≤ K * (2 ^ b * x ^ b) * (Mlog * x ^ (u / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_up hK) hlog_up (sq_nonneg _) (by positivity)
        _ = K * 2 ^ b * Mlog * (x ^ b * x ^ (u / 2)) := by ring
        _ = K * 2 ^ b * Mlog * x ^ (1 / 2 + u) := by rw [hpow_combine]
    have herr_lo : K * x ^ b * (2 + Real.log (x / h + 2)) ^ 2 ≤
        K * 2 ^ b * Mlog * x ^ (1 / 2 + u) := by
      calc K * x ^ b * (2 + Real.log (x / h + 2)) ^ 2
          ≤ K * (2 ^ b * x ^ b) * (Mlog * x ^ (u / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_lo hK) hlog_lo (sq_nonneg _) (by positivity)
        _ = K * 2 ^ b * Mlog * (x ^ b * x ^ (u / 2)) := by ring
        _ = K * 2 ^ b * Mlog * x ^ (1 / 2 + u) := by rw [hpow_combine]
    have hpsi_upper : chebyshevPsi x - x ≤ Cbig * x ^ (1 / 2 + u) := by
      have h1 := (abs_le.mp hup).2
      dsimp [Cbig]; linarith [hsand.2, hh_le_pow, herr_up]
    have hpsi_lower : -(Cbig * x ^ (1 / 2 + u)) ≤ chebyshevPsi x - x := by
      have h1 := (abs_le.mp hlo).1
      dsimp [Cbig]; linarith [hsand.1, hh_le_pow, herr_lo]
    have hCbig_nn : 0 ≤ Cbig := by dsimp [Cbig]; positivity
    calc |chebyshevPsi x - x| ≤ Cbig * x ^ (1 / 2 + u) := abs_le.mpr ⟨hpsi_lower, hpsi_upper⟩
      _ ≤ Cbig * x ^ (1 / 2 + ε) := mul_le_mul_of_nonneg_left hpow_le_eps hCbig_nn
      _ ≤ max Cbig Csmall * x ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _)
  · -- Small regime `2 ≤ x < 4`: direct bound by `Csmall = ψ(4) + 4`
    push Not at hx4
    have hpsi_nn : 0 ≤ chebyshevPsi x :=
      Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_le4 : chebyshevPsi x ≤ chebyshevPsi 4 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.trans (Nat.floor_mono hx4.le)⟩
    have h1pow : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
    calc |chebyshevPsi x - x| ≤ chebyshevPsi x + x := by rw [abs_le]; constructor <;> linarith
      _ ≤ Csmall := by dsimp [Csmall]; linarith
      _ = Csmall * 1 := (mul_one _).symm
      _ ≤ Csmall * x ^ (1 / 2 + ε) := mul_le_mul_of_nonneg_left h1pow hCsmall
      _ ≤ max Cbig Csmall * x ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)

/-! ==========================================================================
## Section 6: Unconditional Prime-Power Tail & Sharp Chebyshev `θ(x)` Bound
========================================================================== -/

/-- Unconditional lower bound: `0 ≤ ψ(x) - θ(x)` for all `x`. -/
theorem chebyshevPsi_sub_chebyshevTheta_nonneg (x : ℝ) :
    0 ≤ chebyshevPsi x - chebyshevTheta x := by
  unfold chebyshevPsi chebyshevTheta
  rw [sub_nonneg]
  have heq : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- Unconditional prime-power tail bound: for all `x ≥ 2`,
`ψ(x) - θ(x) ≤ (log 2)⁻¹ * √x * (log x)²`. -/
theorem chebyshevPsi_sub_chebyshevTheta_le {x : ℝ} (hx : 2 ≤ x) :
    chebyshevPsi x - chebyshevTheta x ≤ (Real.log 2)⁻¹ * Real.sqrt x * (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hfloor_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have heq_theta : chebyshevTheta x = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p := by
    unfold chebyshevTheta
    refine Finset.sum_congr rfl fun p hp =>
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  have hdiff : chebyshevPsi x - chebyshevTheta x =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), Λ n := by
    unfold chebyshevPsi
    rw [heq_theta, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime (fun n => Λ n)]
    ring
  rw [hdiff]
  -- Further filter to `IsPrimePow n` (all other terms have `Λ n = 0`)
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hfilter : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), Λ n = ∑ n ∈ S, Λ n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      simp only [S, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) fun n hn hnS => ?_
    simp only [S, Finset.mem_filter, not_and] at hn hnS
    have hnotpp : ¬ IsPrimePow n := hnS hn.1 hn.2
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnotpp]
  rw [hfilter]
  -- Each term in `S` has `Λ n ≤ log x`
  have hterm : ∀ n ∈ S, Λ n ≤ Real.log x := fun n hn => by
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn.1.1)
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le hx0.le)
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn0 hnx)
  -- Inject `S` into `(Icc 1 ⌊√x⌋₊) ×ˢ (Icc 2 (Nat.log 2 ⌊x⌋₊))` via `n ↦ (n.minFac, n.factorization n.minFac)`
  have hmin_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := fun {p k} hp hk => by
    have hne1 : p ^ k ≠ 1 := fun h => hp.ne_one ((Nat.pow_eq_one.mp h).resolve_right hk.ne')
    have hm_prime : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
    have hdvd : (p ^ k).minFac ∣ p := hm_prime.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact (Nat.prime_dvd_prime_iff_eq hm_prime hp).mp hdvd
  let T := Finset.Icc 1 ⌊Real.sqrt x⌋₊ ×ˢ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊)
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun n => (n.minFac, n.factorization n.minFac)) ?_ ?_
    · intro n hn
      rw [Finset.mem_coe] at hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnx⟩, hnotp, hpp⟩ := hn
      obtain ⟨p, k, hp_nat, hkpos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
      have hp : p.Prime := hp_nat
      have hmin : n.minFac = p := by rw [← hpk]; exact hmin_pow hp hkpos
      have hfac : n.factorization p = k := by
        rw [← hpk, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hp.factorization_self, mul_one]
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hpk; exact hnotp (hpk ▸ hp)
      have hp_le_sqrt : p ≤ ⌊Real.sqrt x⌋₊ := by
        rw [Nat.le_floor_iff (Real.sqrt_nonneg x), Real.le_sqrt (Nat.cast_nonneg p) hx0.le]
        have hp2 : p ^ 2 ≤ ⌊x⌋₊ := by
          rw [← hpk] at hnx
          exact (Nat.pow_le_pow_right hp.pos hk2).trans hnx
        have hp2R : (p : ℝ) ^ 2 ≤ x :=
          (by exact_mod_cast hp2 : (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
        exact hp2R
      have hk_le_log : k ≤ Nat.log 2 ⌊x⌋₊ := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = n := hpk
          _ ≤ ⌊x⌋₊ := hnx
      rw [Finset.mem_coe]
      simp only [T, Finset.mem_product, Finset.mem_Icc, hmin, hfac]
      exact ⟨⟨hp.one_le, hp_le_sqrt⟩, ⟨hk2, hk_le_log⟩⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [Prod.mk.injEq] at hab
      simp only [S, Finset.mem_filter] at ha hb
      have hrec : ∀ n : ℕ, IsPrimePow n → n = n.minFac ^ (n.factorization n.minFac) := fun n hpp => by
        obtain ⟨p, k, hp, hkpos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
        have hmin : n.minFac = p := by rw [← hpk]; exact hmin_pow hp hkpos
        have hfac : n.factorization p = k := by
          rw [← hpk, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
        rw [hmin, hfac, hpk]
      rw [hrec a ha.2.2, hrec b hb.2.2, hab.2, hab.1]
  have hTcard : (T.card : ℝ) ≤ (Real.log 2)⁻¹ * Real.sqrt x * Real.log x := by
    have h1 : T.card = ⌊Real.sqrt x⌋₊ * (Nat.log 2 ⌊x⌋₊ - 1) := by
      simp [T, Finset.card_product, Nat.card_Icc]
    have h2 : (T.card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) := by
      rw [h1]; push_cast
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
    have hsqrt : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    have hlog2 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ (Real.log 2)⁻¹ * Real.log x := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
        have hnat : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfloor_pos.ne'
        exact (by exact_mod_cast hnat : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊).trans (Nat.floor_le hx0.le)
      have hlog_pow := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_pow
      rw [inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact hlog_pow
    calc (T.card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) := h2
      _ ≤ Real.sqrt x * ((Real.log 2)⁻¹ * Real.log x) :=
          mul_le_mul hsqrt hlog2 (Nat.cast_nonneg _) (Real.sqrt_nonneg x)
      _ = (Real.log 2)⁻¹ * Real.sqrt x * Real.log x := by ring
  calc ∑ n ∈ S, Λ n ≤ ∑ _n ∈ S, Real.log x := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.log_nonneg (by linarith))
    _ ≤ ((Real.log 2)⁻¹ * Real.sqrt x * Real.log x) * Real.log x :=
        mul_le_mul_of_nonneg_right hTcard (Real.log_nonneg (by linarith))
    _ = (Real.log 2)⁻¹ * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- **Theorem 3 (SHARP Chebyshev `θ(x)` Theorem under RH)**:
Under `RiemannHypothesis`, for every `ε > 0`, `|θ(x) - x| ≤ C * x ^ (1/2 + ε)` for all `x ≥ 2`. -/
theorem RH_implies_chebyshevTheta_bound (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε) := by
  obtain ⟨C₁, hC₁, hpsi⟩ := RH_implies_chebyshevPsi_bound hRH ε hε
  obtain ⟨Mlog, hMlog, hlog⟩ := log_sq_le_const_mul_rpow hε
  refine ⟨C₁ + (Real.log 2)⁻¹ * Mlog, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
    fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog_sq : (Real.log x) ^ 2 ≤ Mlog * x ^ ε := by
    have h1 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h2 : Real.log x ≤ 2 + Real.log (2 * x + 2) := by
      have := Real.log_le_log hx0 (by linarith : x ≤ 2 * x + 2); linarith
    exact (pow_le_pow_left₀ h1 h2 2).trans (hlog x hx)
  have htail : |chebyshevPsi x - chebyshevTheta x| ≤ (Real.log 2)⁻¹ * Mlog * x ^ (1 / 2 + ε) := by
    rw [abs_of_nonneg (chebyshevPsi_sub_chebyshevTheta_nonneg x)]
    have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
    calc chebyshevPsi x - chebyshevTheta x
        ≤ (Real.log 2)⁻¹ * Real.sqrt x * (Real.log x) ^ 2 := chebyshevPsi_sub_chebyshevTheta_le hx
      _ ≤ (Real.log 2)⁻¹ * Real.sqrt x * (Mlog * x ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_sq (mul_nonneg hlog2 (Real.sqrt_nonneg x))
      _ = (Real.log 2)⁻¹ * Mlog * (x ^ (1 / 2 : ℝ) * x ^ ε) := by rw [Real.sqrt_eq_rpow]; ring
      _ = (Real.log 2)⁻¹ * Mlog * x ^ (1 / 2 + ε) := by rw [← Real.rpow_add hx0]
  calc |chebyshevTheta x - x|
      = |(chebyshevPsi x - x) - (chebyshevPsi x - chebyshevTheta x)| := by ring_nf
    _ ≤ |chebyshevPsi x - x| + |chebyshevPsi x - chebyshevTheta x| := abs_sub _ _
    _ ≤ C₁ * x ^ (1 / 2 + ε) + (Real.log 2)⁻¹ * Mlog * x ^ (1 / 2 + ε) :=
        add_le_add (hpsi x hx) htail
    _ = (C₁ + (Real.log 2)⁻¹ * Mlog) * x ^ (1 / 2 + ε) := by ring

/-! ==========================================================================
## Section 7: Exact Abel Partial Summation, IBP for `li(x)`, & Sharp `π(x) - li(x)`
========================================================================== -/

/-- Unconditional exact Abel partial summation identity for `π(x)` and `θ(x)`:
for all `x ≥ 2`, `π(x) = θ(x) / log x + ∫_2^x θ(t) / (t (log t)²) dt`. -/
theorem primeCountingReal_eq_theta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2)) volume 2 x ∧
    primeCountingReal x =
      chebyshevTheta x / Real.log x + ∫ t in (2 : ℝ)..x, chebyshevTheta t / (t * (Real.log t) ^ 2) := by
  let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  -- On `[2, x]`, `θ(t) = ∑ p ∈ P, indicator (Ici p) (fun _ => log p) t`
  have hθ_eq : ∀ t ∈ Set.Icc (2 : ℝ) x,
      chebyshevTheta t / (t * (Real.log t) ^ 2) =
        ∑ p ∈ P, Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hsub : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime ⊆ P := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono ht.2)⟩, hp.2⟩
    have hsum : chebyshevTheta t = ∑ p ∈ P, if (p : ℝ) ≤ t then Real.log p else 0 := by
      unfold chebyshevTheta
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨⟨h1, h2.trans (Nat.floor_mono ht.2)⟩, hp⟩, (Nat.le_floor_iff ht0).mp h2⟩
      · rintro ⟨⟨⟨h1, _⟩, hp⟩, hpt⟩
        exact ⟨⟨h1, (Nat.le_floor_iff ht0).mpr hpt⟩, hp⟩
    rw [hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpt : (p : ℝ) ≤ t
    · simp [hpt]
    · simp [hpt]
  -- For each prime `p ∈ P`, evaluate the indicator integral over `[2, x]`
  have hterm : ∀ p ∈ P,
      IntervalIntegrable
        (Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2))) volume 2 x ∧
      ∫ t in (2 : ℝ)..x,
        Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2)) t =
        1 - Real.log p / Real.log x := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hpx : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le (by linarith))
    let g : ℝ → ℝ := fun u => Real.log p / (u * (Real.log u) ^ 2)
    have hg_cont : ContinuousOn g (Set.Icc (2 : ℝ) x) := by
      refine continuousOn_const.div (continuousOn_id.mul ((ContinuousOn.log continuousOn_id
        (fun u hu => (by linarith [hu.1] : u ≠ 0))).pow 2)) fun u hu => ?_
      have hu0 : (0 : ℝ) < u := by linarith [hu.1]
      have hlu : (0 : ℝ) < Real.log u := Real.log_pos (by linarith [hu.1])
      positivity
    have hg_int_2p : IntervalIntegrable (Set.indicator (Ici (p : ℝ)) g) volume 2 p := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp2]
      have hae : EqOn (Set.indicator (Ici (p : ℝ)) g) 0 (Ioo (2 : ℝ) p) := fun u hu =>
        Set.indicator_of_notMem (not_le.mpr hu.2) _
      exact (integrableOn_zero.congr_fun hae.symm measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hg_int_px : IntervalIntegrable (Set.indicator (Ici (p : ℝ)) g) volume p x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpx]
      have hcont_px : IntegrableOn g (Ioc (p : ℝ) x) :=
        (hg_cont.mono (Set.Icc_subset_Icc_left hp2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      exact hcont_px.congr_fun (fun u hu => (Set.indicator_of_mem (Set.mem_Ici.mpr hu.1.le) g).symm)
        measurableSet_Ioc
    refine ⟨hg_int_2p.trans hg_int_px, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_2p hg_int_px]
    have hzero : ∫ t in (2 : ℝ)..p, Set.indicator (Ici (p : ℝ)) g t = 0 := by
      rw [intervalIntegral.integral_of_le hp2, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
        Set.indicator_of_notMem (not_le.mpr hu.2) _
    have hsecond : ∫ t in (p : ℝ)..x, Set.indicator (Ici (p : ℝ)) g t = ∫ t in (p : ℝ)..x, g t := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hpx] at hu
      exact Set.indicator_of_mem (Set.mem_Ici.mpr hu.1) g
    have hftc : ∫ t in (p : ℝ)..x, g t = Real.log p * (-(Real.log x)⁻¹ - (-(Real.log p)⁻¹)) := by
      have hder : ∀ u ∈ Set.uIcc (p : ℝ) x,
          HasDerivAt (fun t : ℝ => Real.log p * (-(Real.log t)⁻¹)) (g u) u := fun u hu => by
        rw [Set.uIcc_of_le hpx] at hu
        have hu0 : u ≠ 0 := (by linarith [hu.1] : (0 : ℝ) < u).ne'
        have hlu : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
        have h1 : HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (1 / (u * (Real.log u) ^ 2)) u := by
          refine ((Real.hasDerivAt_log hu0).inv hlu).neg.congr_deriv ?_
          field_simp [hu0, hlu]
        refine (h1.const_mul (Real.log p)).congr_deriv ?_
        dsimp [g]; ring
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((hg_cont.mono (by rw [Set.uIcc_of_le hpx]; exact Set.Icc_subset_Icc_left hp2)).intervalIntegrable)
      rw [hval]; ring
    rw [hzero, zero_add, hsecond, hftc]
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith : (1 : ℝ) < p)).ne'
    have hlx : Real.log x ≠ 0 := (Real.log_pos (by linarith : (1 : ℝ) < x)).ne'
    field_simp [hlp, hlx]; ring
  have hsum_int : IntervalIntegrable
      (fun t => ∑ p ∈ P, Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2)) t)
      volume 2 x := by
    have h := IntervalIntegrable.sum P fun p hp => (hterm p hp).1
    have hfun : (∑ p ∈ P, Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2))) =
        (fun t => ∑ p ∈ P, Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2)) t) :=
      funext fun t => Finset.sum_apply t P _
    rwa [hfun] at h
  have hint_theta : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hsum_int ⊢
    exact hsum_int.congr_fun (fun t ht => (hθ_eq t ⟨ht.1.le, ht.2⟩).symm) measurableSet_Ioc
  refine ⟨hint_theta, ?_⟩
  have heval : ∫ t in (2 : ℝ)..x, chebyshevTheta t / (t * (Real.log t) ^ 2) =
      primeCountingReal x - chebyshevTheta x / Real.log x := by
    calc ∫ t in (2 : ℝ)..x, chebyshevTheta t / (t * (Real.log t) ^ 2)
        = ∫ t in (2 : ℝ)..x, ∑ p ∈ P,
            Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2)) t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le hx] at ht; exact hθ_eq t ht
      _ = ∑ p ∈ P, ∫ t in (2 : ℝ)..x,
            Set.indicator (Ici (p : ℝ)) (fun u : ℝ => Real.log p / (u * (Real.log u) ^ 2)) t :=
          intervalIntegral.integral_finsetSum fun p hp => (hterm p hp).1
      _ = ∑ p ∈ P, (1 - Real.log p / Real.log x) := Finset.sum_congr rfl fun p hp => (hterm p hp).2
      _ = (∑ _p ∈ P, (1 : ℝ)) - (∑ p ∈ P, Real.log p) / Real.log x := by
          rw [Finset.sum_sub_distrib, Finset.sum_div]
      _ = primeCountingReal x - chebyshevTheta x / Real.log x := by
          simp [primeCountingReal, chebyshevTheta, P]
  linarith

/-- Unconditional integration-by-parts identity for `li(x)`:
for all `x ≥ 2`, `li(x) = x / log x - 2 / log 2 + ∫_2^x dt / (log t)²`. -/
theorem logIntegral_eq_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    logIntegral x = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ := by
  have hcont1 : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    exact ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id (fun t ht => (by linarith [ht.1] : t ≠ 0)))
      (fun t ht => (Real.log_pos (by linarith [ht.1])).ne')
  have hcont2 : ContinuousOn (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    exact ContinuousOn.inv₀ ((ContinuousOn.log continuousOn_id
      (fun t ht => (by linarith [ht.1] : t ≠ 0))).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hftc : ∫ t in (2 : ℝ)..x, ((Real.log t)⁻¹ - ((Real.log t) ^ 2)⁻¹) =
      x / Real.log x - 2 / Real.log 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t / Real.log t) ?_
      (hcont1.sub hcont2).intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    refine ((hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlt).congr_deriv ?_
    field_simp [ht0, hlt]
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  unfold logIntegral; linarith

/-- **Theorem 4 (SHARP Prime-Counting `π(x) - li(x)` Bound under RH)**:
Under `RiemannHypothesis`, for every `ε > 0`, `|π(x) - li(x)| ≤ C * x ^ (1/2 + ε)` for all `x ≥ 2`. -/
theorem RH_implies_primeCounting_sub_li_bound (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε) := by
  obtain ⟨Cθ, hCθ, hθ⟩ := RH_implies_chebyshevTheta_bound hRH ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Cθ / Real.log 2 + 2 / Real.log 2 + 2 * Cθ / (Real.log 2) ^ 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hint_θ, habel⟩ := primeCountingReal_eq_theta_div_log_add_integral hx
  have hli := logIntegral_eq_div_log_add_integral hx
  have hcont2 : IntervalIntegrable (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) volume 2 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    exact ContinuousOn.inv₀ ((ContinuousOn.log continuousOn_id
      (fun t ht => (by linarith [ht.1] : t ≠ 0))).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hdiff_eq : primeCountingReal x - logIntegral x =
      (chebyshevTheta x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) := by
    have hsub_int : (∫ t in (2 : ℝ)..x, chebyshevTheta t / (t * (Real.log t) ^ 2)) -
        (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) =
        ∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) := by
      rw [← intervalIntegral.integral_sub hint_θ hcont2]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      field_simp [ht0, hlt]
    rw [habel, hli]
    have : (chebyshevTheta x - x) / Real.log x = chebyshevTheta x / Real.log x - x / Real.log x :=
      sub_div _ _ _
    linarith
  -- Bound the three pieces
  have h1 : |(chebyshevTheta x - x) / Real.log x| ≤ (Cθ / Real.log 2) * x ^ (1 / 2 + ε) := by
    have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hl2 hlx), div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (hθ x hx) hl2 hlx
  have h2 : |2 / Real.log 2| ≤ (2 / Real.log 2) * x ^ (1 / 2 + ε) := by
    rw [abs_of_pos (by positivity)]
    have h1pow : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
    nlinarith [show 0 < 2 / Real.log 2 by positivity]
  have h3 : |∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
      (2 * Cθ / (Real.log 2) ^ 2) * x ^ (1 / 2 + ε) := by
    have hpow_int : IntervalIntegrable (fun t : ℝ => t ^ (1 / 2 + ε - 1)) volume 2 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hpow_val : ∫ t in (2 : ℝ)..x, t ^ (1 / 2 + ε - 1) ≤ 2 * x ^ (1 / 2 + ε) := by
      have hne : (1 / 2 + ε - 1 : ℝ) ≠ -1 := by linarith
      have h0 : (0 : ℝ) ∉ Set.uIcc 2 x := by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]
      rw [integral_rpow (Or.inr ⟨hne, h0⟩), show 1 / 2 + ε - 1 + 1 = 1 / 2 + ε by ring]
      have h2nn : 0 ≤ (2 : ℝ) ^ (1 / 2 + ε) := by positivity
      have hden : (1 / 2 : ℝ) ≤ 1 / 2 + ε := by linarith
      calc (x ^ (1 / 2 + ε) - 2 ^ (1 / 2 + ε)) / (1 / 2 + ε)
          ≤ x ^ (1 / 2 + ε) / (1 / 2 + ε) := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ x ^ (1 / 2 + ε) / (1 / 2) := div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (by norm_num) hden
        _ = 2 * x ^ (1 / 2 + ε) := by ring
    have hint_diff : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume 2 x := by
      refine (hint_θ.sub hcont2).congr fun t ht => ?_
      rw [Set.uIoc_of_le hx] at ht
      have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      field_simp [ht0, hlt]
    calc |∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        = ‖∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in (2 : ℝ)..x, (Cθ / (Real.log 2) ^ 2) * t ^ (1 / 2 + ε - 1) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ (hpow_int.const_mul _)
          refine Eventually.of_forall fun t ht => ?_
          have ht2 : 2 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht0 (sq_pos_of_pos (lt_of_lt_of_le hl2 hlt)))]
          have htrpow : t ^ (1 / 2 + ε) / t = t ^ (1 / 2 + ε - 1) := by
            rw [Real.rpow_sub ht0, Real.rpow_one]
          calc |chebyshevTheta t - t| / (t * (Real.log t) ^ 2)
              ≤ (Cθ * t ^ (1 / 2 + ε)) / (t * (Real.log 2) ^ 2) :=
                div_le_div₀ (by positivity) (hθ t ht2) (by positivity)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl2.le hlt 2) ht0.le)
            _ = (Cθ / (Real.log 2) ^ 2) * (t ^ (1 / 2 + ε) / t) := by ring
            _ = (Cθ / (Real.log 2) ^ 2) * t ^ (1 / 2 + ε - 1) := by rw [htrpow]
      _ = (Cθ / (Real.log 2) ^ 2) * ∫ t in (2 : ℝ)..x, t ^ (1 / 2 + ε - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (Cθ / (Real.log 2) ^ 2) * (2 * x ^ (1 / 2 + ε)) :=
          mul_le_mul_of_nonneg_left hpow_val (by positivity)
      _ = (2 * Cθ / (Real.log 2) ^ 2) * x ^ (1 / 2 + ε) := by ring
  rw [hdiff_eq]
  have htri : |(chebyshevTheta x - x) / Real.log x + 2 / Real.log 2 +
          ∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
      |(chebyshevTheta x - x) / Real.log x| + |2 / Real.log 2| +
          |∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| := by
    linarith [abs_add_le ((chebyshevTheta x - x) / Real.log x + 2 / Real.log 2)
        (∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)),
      abs_add_le ((chebyshevTheta x - x) / Real.log x) (2 / Real.log 2)]
  calc |(chebyshevTheta x - x) / Real.log x + 2 / Real.log 2 +
          ∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ |(chebyshevTheta x - x) / Real.log x| + |2 / Real.log 2| +
          |∫ t in (2 : ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| := htri
    _ ≤ (Cθ / Real.log 2) * x ^ (1 / 2 + ε) + (2 / Real.log 2) * x ^ (1 / 2 + ε) +
          (2 * Cθ / (Real.log 2) ^ 2) * x ^ (1 / 2 + ε) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-! ==========================================================================
## Section 8: Prime Number Theorem & Short-Interval Primes under RH
========================================================================== -/

/-- **Theorem 5a (Prime Number Theorem for `ψ(x)` under RH)**: `ψ(x) / x → 1`. -/
theorem RH_implies_PNT_psi (hRH : RiemannHypothesis) :
    Tendsto (fun x : ℝ => chebyshevPsi x / x) atTop (nhds 1) := by
  obtain ⟨C, hC, hpsi⟩ := RH_implies_chebyshevPsi_bound hRH (1 / 4) (by norm_num)
  have h0 : Tendsto (fun x : ℝ => C * x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, show chebyshevPsi x / x - 1 = (chebyshevPsi x - x) / x by field_simp [hx0.ne'],
    abs_div, abs_of_pos hx0]
  calc |chebyshevPsi x - x| / x
      ≤ (C * x ^ (1 / 2 + (1 / 4 : ℝ))) / x := div_le_div_of_nonneg_right (hpsi x hx) hx0.le
    _ = C * x ^ (-(1 / 4 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hx0.ne']; congr 2; norm_num

/-- **Theorem 5a' (Prime Number Theorem for `θ(x)` under RH)**: `θ(x) / x → 1`. -/
theorem RH_implies_PNT_theta (hRH : RiemannHypothesis) :
    Tendsto (fun x : ℝ => chebyshevTheta x / x) atTop (nhds 1) := by
  obtain ⟨C, hC, hθ⟩ := RH_implies_chebyshevTheta_bound hRH (1 / 4) (by norm_num)
  have h0 : Tendsto (fun x : ℝ => C * x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, show chebyshevTheta x / x - 1 = (chebyshevTheta x - x) / x by field_simp [hx0.ne'],
    abs_div, abs_of_pos hx0]
  calc |chebyshevTheta x - x| / x
      ≤ (C * x ^ (1 / 2 + (1 / 4 : ℝ))) / x := div_le_div_of_nonneg_right (hθ x hx) hx0.le
    _ = C * x ^ (-(1 / 4 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hx0.ne']; congr 2; norm_num

/-- Elementary asymptotic `li(x) / (x / log x) → 1`. -/
private lemma tendsto_logIntegral_div_x_div_log :
    Tendsto (fun x : ℝ => logIntegral x / (x / Real.log x)) atTop (nhds 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0a : Tendsto (fun x : ℝ => (2 / Real.log 2) * (Real.log x / x)) atTop (nhds 0) := by
    have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using hlogx.const_mul (2 / Real.log 2)
  have h0b : Tendsto (fun x : ℝ => (Real.log 2)⁻¹ ^ 2 * (Real.log x / Real.sqrt x)) atTop (nhds 0) := by
    have hls : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => 4 * x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 : ℝ)
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg x)),
        Real.sqrt_eq_rpow]
      have hlr := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 4)
      calc Real.log x / x ^ (1 / 2 : ℝ)
          ≤ (x ^ (1 / 4 : ℝ) / (1 / 4)) / x ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hlr (Real.rpow_nonneg hx0.le _)
        _ = 4 * (x ^ (1 / 4 : ℝ) / x ^ (1 / 2 : ℝ)) := by ring
        _ = 4 * x ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_sub hx0]; norm_num
    simpa only [mul_zero] using hls.const_mul ((Real.log 2)⁻¹ ^ 2)
  have h0c : Tendsto (fun x : ℝ => 4 / Real.log x) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsum0 : Tendsto (fun x : ℝ => (2 / Real.log 2) * (Real.log x / x) +
      (Real.log 2)⁻¹ ^ 2 * (Real.log x / Real.sqrt x) + 4 / Real.log x) atTop (nhds 0) := by
    simpa using (h0a.add h0b).add h0c
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hsum0
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hsq2 : 2 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hsqx : Real.sqrt x ≤ x := by
    have : Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self hx0.le] at this
  have hcont : ContinuousOn (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) (Set.Icc 2 x) :=
    ContinuousOn.inv₀ ((ContinuousOn.log continuousOn_id (fun t ht => (by linarith [ht.1] : t ≠ 0))).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have i1 : IntervalIntegrable (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) volume 2 (Real.sqrt x) :=
    (hcont.mono (by rw [Set.uIcc_of_le hsq2]; exact Set.Icc_subset_Icc_right hsqx)).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => ((Real.log t) ^ 2)⁻¹) volume (Real.sqrt x) x :=
    (hcont.mono (by rw [Set.uIcc_of_le hsqx]; exact Set.Icc_subset_Icc_left hsq2)).intervalIntegrable
  have hsplit : ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ =
      (∫ t in (2 : ℝ)..Real.sqrt x, ((Real.log t) ^ 2)⁻¹) +
      (∫ t in Real.sqrt x..x, ((Real.log t) ^ 2)⁻¹) :=
    (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
  have hb1 : ∫ t in (2 : ℝ)..Real.sqrt x, ((Real.log t) ^ 2)⁻¹ ≤ Real.sqrt x * (Real.log 2)⁻¹ ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 : ℝ)) (b := Real.sqrt x)
      (f := fun t : ℝ => ((Real.log t) ^ 2)⁻¹) (C := (Real.log 2)⁻¹ ^ 2) (fun t ht => by
        rw [Set.uIoc_of_le hsq2] at ht
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1.le
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_pow]
        exact inv_anti₀ (sq_pos_of_pos hl2) (pow_le_pow_left₀ hl2.le hlt 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsq2)] at h
    calc _ ≤ |∫ t in (2 : ℝ)..Real.sqrt x, ((Real.log t) ^ 2)⁻¹| := le_abs_self _
      _ ≤ (Real.log 2)⁻¹ ^ 2 * (Real.sqrt x - 2) := h
      _ ≤ Real.sqrt x * (Real.log 2)⁻¹ ^ 2 := by nlinarith [sq_nonneg (Real.log 2)⁻¹]
  have hb2 : ∫ t in Real.sqrt x..x, ((Real.log t) ^ 2)⁻¹ ≤ 4 * x / (Real.log x) ^ 2 := by
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlsq : Real.log (Real.sqrt x) = Real.log x / 2 := by rw [Real.log_sqrt hx0.le]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.sqrt x) (b := x)
      (f := fun t : ℝ => ((Real.log t) ^ 2)⁻¹) (C := 4 / (Real.log x) ^ 2) (fun t ht => by
        rw [Set.uIoc_of_le hsqx] at ht
        have hlt : Real.log x / 2 ≤ Real.log t := by
          rw [← hlsq]; exact Real.log_le_log (by positivity) ht.1.le
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
        have hsq : (Real.log x / 2) ^ 2 ≤ (Real.log t) ^ 2 := pow_le_pow_left₀ (by positivity) hlt 2
        calc ((Real.log t) ^ 2)⁻¹ ≤ ((Real.log x / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
          _ = 4 / (Real.log x) ^ 2 := by field_simp [hlx.ne']; ring)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsqx)] at h
    calc _ ≤ |∫ t in Real.sqrt x..x, ((Real.log t) ^ 2)⁻¹| := le_abs_self _
      _ ≤ (4 / (Real.log x) ^ 2) * (x - Real.sqrt x) := h
      _ ≤ (4 / (Real.log x) ^ 2) * x := by
          exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x]) (by positivity)
      _ = 4 * x / (Real.log x) ^ 2 := by ring
  have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg hx2 (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hrel : logIntegral x / (x / Real.log x) - 1 =
      (-(2 / Real.log 2) + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) * (Real.log x / x) := by
    rw [logIntegral_eq_div_log_add_integral hx2]
    field_simp [hx0.ne', hlx.ne']; ring
  rw [Real.norm_eq_abs, hrel, abs_mul, abs_of_pos (div_pos hlx hx0)]
  have h1 : |-(2 / Real.log 2) + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹| ≤
      2 / Real.log 2 + (Real.sqrt x * (Real.log 2)⁻¹ ^ 2 + 4 * x / (Real.log x) ^ 2) := by
    calc _ ≤ |-(2 / Real.log 2)| + |∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹| := abs_add_le _ _
      _ = 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ := by
          rw [abs_neg, abs_of_pos (by positivity), abs_of_nonneg hint_nn]
      _ ≤ _ := by linarith [hsplit, hb1, hb2]
  calc |-(2 / Real.log 2) + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹| * (Real.log x / x)
      ≤ (2 / Real.log 2 + (Real.sqrt x * (Real.log 2)⁻¹ ^ 2 + 4 * x / (Real.log x) ^ 2)) *
          (Real.log x / x) := mul_le_mul_of_nonneg_right h1 (div_pos hlx hx0).le
    _ = (2 / Real.log 2) * (Real.log x / x) +
          (Real.log 2)⁻¹ ^ 2 * (Real.log x / Real.sqrt x) + 4 / Real.log x := by
        have hsq_mul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        field_simp [hx0.ne', hlx.ne', hsq0]
        nlinarith [hsq_mul]

/-- **Theorem 5b (Prime Number Theorem for `π(x)` under RH)**: `π(x) / (x / log x) → 1`. -/
theorem RH_implies_PNT_pi (hRH : RiemannHypothesis) :
    Tendsto (fun x : ℝ => primeCountingReal x / (x / Real.log x)) atTop (nhds 1) := by
  obtain ⟨C, hC, hpi⟩ := RH_implies_primeCounting_sub_li_bound hRH (1 / 4) (by norm_num)
  have hdiff : Tendsto (fun x : ℝ => (primeCountingReal x - logIntegral x) / (x / Real.log x)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => (8 * C) * x ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (8 * C)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (div_pos hx0 hlx), div_div_eq_mul_div]
    have hlog := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 8)
    calc |primeCountingReal x - logIntegral x| * Real.log x / x
        ≤ (C * x ^ (1 / 2 + (1 / 4 : ℝ))) * (x ^ (1 / 8 : ℝ) / (1 / 8)) / x :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hpi x hx) hlog hlx.le (by positivity)) hx0.le
      _ = (8 * C) * (x ^ (3 / 4 : ℝ) * x ^ (1 / 8 : ℝ) / x) := by norm_num; ring
      _ = (8 * C) * x ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_sub_one hx0.ne']; congr 2; norm_num
  have hsum := hdiff.add tendsto_logIntegral_div_x_div_log
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hne : x / Real.log x ≠ 0 := (div_pos hx0 hlx).ne'
  field_simp [hne]; ring

/-- **Theorem 5c (Short-Interval Primes under RH)**:
Under `RiemannHypothesis`, for every `ε > 0`, there is `X₀` such that for every `x ≥ X₀`,
there exists a prime `p` with `x < p ≤ x + x ^ (1/2 + ε)`. -/
theorem RH_implies_short_interval_prime (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε) := by
  let ε' : ℝ := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'le : ε' ≤ ε := min_le_left _ _
  let d : ℝ := ε' / 2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨C, hC, hθ⟩ := RH_implies_chebyshevTheta_bound hRH d hd
  -- Choose `X₀ ≥ 2` such that for `x ≥ X₀`, `x ^ d > C * (2 ^ (1/2 + d) + 1)`
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hd).eventually_gt_atTop (C * (2 ^ (1 / 2 + d) + 1)))
  refine ⟨max X₁ 2, fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  let y : ℝ := x + x ^ (1 / 2 + ε')
  have hyx : x ≤ y := by dsimp [y]; linarith [Real.rpow_nonneg hx0.le (1 / 2 + ε')]
  have hy2 : 2 ≤ y := hx2.trans hyx
  have hy2x : y ≤ 2 * x := by
    have hpow : x ^ (1 / 2 + ε') ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at hpow
    dsimp [y]; linarith
  have hθ_pos : 0 < chebyshevTheta y - chebyshevTheta x := by
    have h1 := (abs_le.mp (hθ y hy2)).1
    have h2 := (abs_le.mp (hθ x hx2)).2
    have hy_pow : y ^ (1 / 2 + d) ≤ 2 ^ (1 / 2 + d) * x ^ (1 / 2 + d) := by
      calc y ^ (1 / 2 + d) ≤ (2 * x) ^ (1 / 2 + d) :=
            Real.rpow_le_rpow (by positivity) hy2x (by linarith)
        _ = 2 ^ (1 / 2 + d) * x ^ (1 / 2 + d) := Real.mul_rpow (by norm_num) hx0.le
    have hgap : x ^ (1 / 2 + ε') = x ^ (1 / 2 + d) * x ^ d := by
      rw [← Real.rpow_add hx0]; congr 1; dsimp [d]; ring
    have hstrict : C * (2 ^ (1 / 2 + d) + 1) < x ^ d := hX₁ x hx1
    have hxp : 0 < x ^ (1 / 2 + d) := Real.rpow_pos_of_pos hx0 _
    have hmul : C * (2 ^ (1 / 2 + d) + 1) * x ^ (1 / 2 + d) < x ^ (1 / 2 + ε') := by
      rw [hgap, mul_comm (x ^ (1 / 2 + d))]
      exact mul_lt_mul_of_pos_right hstrict hxp
    have hCy : C * y ^ (1 / 2 + d) ≤ C * (2 ^ (1 / 2 + d) * x ^ (1 / 2 + d)) :=
      mul_le_mul_of_nonneg_left hy_pow hC
    dsimp [y] at h1 ⊢
    nlinarith
  -- A strictly positive difference `θ(y) - θ(x)` forces a prime in `(x, y]`!
  let Py := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  let Px := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hsub : Px ⊆ Py := fun p hp => by
    simp only [Px, Py, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hyx)⟩, hp.2⟩
  have hdiff_sum : chebyshevTheta y - chebyshevTheta x = ∑ p ∈ Py \ Px, Real.log p := by
    unfold chebyshevTheta
    change ∑ p ∈ Py, Real.log p - ∑ p ∈ Px, Real.log p = ∑ p ∈ Py \ Px, Real.log p
    rw [← Finset.sum_sdiff hsub]; ring
  have hne : (Py \ Px).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hdiff_sum
    linarith
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_sdiff] at hp
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp.1).2
  have hp_le_y : (p : ℝ) ≤ y :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).2).trans (Nat.floor_le (by linarith))
  have hx_lt_p : x < (p : ℝ) := by
    by_contra hle; push Not at hle
    exact hp.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, (Nat.le_floor_iff hx0.le).mpr hle⟩, hp_prime⟩)
  refine ⟨p, hp_prime, hx_lt_p, hp_le_y.trans ?_⟩
  dsimp [y]
  linarith [Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : 1 / 2 + ε' ≤ 1 / 2 + ε)]

/-! ==========================================================================
## Axiom Audit Prints
========================================================================== -/

#print axioms zetaGrowth
#print axioms zetaInvBound
#print axioms logDeriv_fixed_strip
#print axioms logDeriv_vertical_line_bound
#print axioms RH_iff_Gz_rpow_bound
#print axioms RH_implies_chebyshevPsi_bound
#print axioms RH_implies_chebyshevTheta_bound
#print axioms RH_implies_primeCounting_sub_li_bound
#print axioms RH_implies_PNT_psi
#print axioms RH_implies_PNT_theta
#print axioms RH_implies_PNT_pi
#print axioms RH_implies_short_interval_prime

end RHPrimeCounting

end
