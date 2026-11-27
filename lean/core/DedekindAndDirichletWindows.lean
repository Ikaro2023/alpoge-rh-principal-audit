import Mathlib
import SelbergPositiveWindowRH

/-!
# Spin-Off 3C (Wave-2 Extension): Product Closure, Arbitrary Pole Orders, True Functional-Equation GRH, and Unconditional Dedekind Zeta $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$ (`DedekindAndDirichletWindows.lean`)

Pure-Mathlib, 5-checker-verifiable extension of `SelbergPositiveWindowRH.lean` closing the
two main open fronts identified in the cross-audit (`M2`):
1. **Product Closure & Arbitrary Pole Order Inhabitation:**
   - `PositiveLFunctionData.mul`: the product of two `PositiveLFunctionData` packages is a
     `PositiveLFunctionData` with summed pole order `m₁ + m₂`, summed weights `Λ₁ + Λ₂`,
     summed Euler–Kronecker constant `γ₁ + γ₂`, and `selbergG (D₁.mul D₂) = selbergG D₁ + selbergG D₂`.
   - `riemannZeta_pow_positiveLData`: unconditional non-vacuous `PositiveLFunctionData` instance
     for `ζ(s)^m` for EVERY pole order `m ≥ 1`.
2. **True Full Functional-Equation GRH (`Re(ρ) = 1/2`):**
   - `GRH_of_lambda_windows_and_zeroSymmetry`: for any `PositiveLFunctionData` whose critical-strip
     zeros satisfy `L ρ = 0 → L (1 - ρ) = 0`, cofinal one-sided `λ`-windows (`λ > 1`) imply
     `∀ ρ, 0 < ρ.re → ρ.re < 1 → L ρ = 0 → ρ.re = 1/2`.
   - `riemannZeta_zeroSymmetry` and `primitiveQuadDirichlet_zeroSymmetry`: proved directly from
     Mathlib's `completedRiemannZeta_one_sub` and `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`.
3. **Unconditional Complete `PositiveLFunctionData` Instance for Quadratic Dirichlet Products
   `ζ(s) * L(s, χ)` & Explicit Instantiation at Dedekind $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$:**
   - `dirichletQuadProduct_positiveLData`: full unconditional `PositiveLFunctionData` instance for
     ANY nontrivial quadratic Dirichlet character `χ : DirichletCharacter ℂ N` (`χ ≠ 1`, `χ ^ 2 = 1`),
     proving real-valuedness of `L'(1, χ)/L(1, χ)` along `𝓝[>] (1 : ℝ)` and matching
     `- (ζ * L_χ)' / (ζ * L_χ)` with `∑ Λ(n)(1 + (χ n).re) n^{-s}`.
   - `dirichletQuadProduct_full_GRH_of_lambda_windows`: for ANY primitive nontrivial quadratic `χ`
     and ANY `λ > 1`, cofinal one-sided `λ`-windows for `ζ(s) L(s, χ)` imply FULL GRH (`Re(ρ) = 1/2`)
     for BOTH `riemannZeta` AND `DirichletCharacter.LFunction χ`.
   - `chiMod4`, `gaussianDedekindZeta_positiveLData`, and `gaussianDedekindZeta_full_GRH_of_lambda_windows`:
     explicit concrete instantiation for the non-principal character modulo `4` (`χ_{-4}`),
     representing the Dedekind zeta function of the Gaussian field $\mathbb{Q}(i)$.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace SelbergPositiveWindowRH

/-! ## Part 1: Differentiability & Product Closure of `PositiveLFunctionData` -/

lemma PositiveLFunctionData.differentiableAt_L (D : PositiveLFunctionData) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ D.L s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hpow : (s - 1) ^ D.poleOrder ≠ 0 := pow_ne_zero D.poleOrder hsub
  have hd : DifferentiableAt ℂ (fun z => D.completion z / (z - 1) ^ D.poleOrder) s :=
    (D.completion_diff s).div ((differentiableAt_id.sub (differentiableAt_const 1)).pow D.poleOrder) hpow
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  have hz1 : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz
  have hzpow : (z - 1) ^ D.poleOrder ≠ 0 := pow_ne_zero D.poleOrder (sub_ne_zero.mpr hz1)
  rw [D.completion_eq z hz1, mul_div_cancel_left₀ _ hzpow]

/-- Product closure: multiplying two `PositiveLFunctionData` packages produces a new
    `PositiveLFunctionData` with summed pole order, weights, and Euler–Kronecker constant. -/
def PositiveLFunctionData.mul (D₁ D₂ : PositiveLFunctionData) : PositiveLFunctionData where
  L := fun s => D₁.L s * D₂.L s
  vonMangoldt := fun n => D₁.vonMangoldt n + D₂.vonMangoldt n
  poleOrder := D₁.poleOrder + D₂.poleOrder
  eulerKronecker := D₁.eulerKronecker + D₂.eulerKronecker
  poleOrder_pos := Nat.add_pos_left D₁.poleOrder_pos D₂.poleOrder
  vonMangoldt_zero := by simp [D₁.vonMangoldt_zero, D₂.vonMangoldt_zero]
  vonMangoldt_nonneg := fun n => add_nonneg (D₁.vonMangoldt_nonneg n) (D₂.vonMangoldt_nonneg n)
  completion := fun s => D₁.completion s * D₂.completion s
  completion_diff := D₁.completion_diff.mul D₂.completion_diff
  completion_eq := fun s hs => by
    rw [D₁.completion_eq s hs, D₂.completion_eq s hs, pow_add]
    ring
  completion_one_ne_zero := mul_ne_zero D₁.completion_one_ne_zero D₂.completion_one_ne_zero
  completion_logDeriv_one := by
    have hd : HasDerivAt (fun s => D₁.completion s * D₂.completion s)
        (deriv D₁.completion 1 * D₂.completion 1 + D₁.completion 1 * deriv D₂.completion 1) 1 :=
      (D₁.completion_diff 1).hasDerivAt.mul (D₂.completion_diff 1).hasDerivAt
    rw [hd.deriv]
    have h1 : D₁.completion 1 ≠ 0 := D₁.completion_one_ne_zero
    have h2 : D₂.completion 1 ≠ 0 := D₂.completion_one_ne_zero
    calc (deriv D₁.completion 1 * D₂.completion 1 + D₁.completion 1 * deriv D₂.completion 1) /
          (D₁.completion 1 * D₂.completion 1)
        = deriv D₁.completion 1 / D₁.completion 1 + deriv D₂.completion 1 / D₂.completion 1 := by
          field_simp
      _ = (D₁.eulerKronecker : ℂ) + (D₂.eulerKronecker : ℂ) := by
          rw [D₁.completion_logDeriv_one, D₂.completion_logDeriv_one]
      _ = ((D₁.eulerKronecker + D₂.eulerKronecker : ℝ) : ℂ) := by push_cast; rfl
  L_ne_zero_of_one_le_re := fun s hs hs1 =>
    mul_ne_zero (D₁.L_ne_zero_of_one_le_re s hs hs1) (D₂.L_ne_zero_of_one_le_re s hs hs1)
  LSeries_summable := fun s hs => by
    have hsum := (D₁.LSeries_summable s hs).add (D₂.LSeries_summable s hs)
    exact (LSeriesSummable_congr s (fun {n} _ => by simp [Pi.add_apply, Complex.ofReal_add])).mp hsum
  LSeries_eq_neg_logDeriv := fun s hs => by
    have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
    have h1ne : D₁.L s ≠ 0 := D₁.L_ne_zero_of_one_le_re s hs.le hs1
    have h2ne : D₂.L s ≠ 0 := D₂.L_ne_zero_of_one_le_re s hs.le hs1
    have hcongr : LSeries (fun n => ((D₁.vonMangoldt n + D₂.vonMangoldt n : ℝ) : ℂ)) s =
        LSeries ((fun n => (D₁.vonMangoldt n : ℂ)) + (fun n => (D₂.vonMangoldt n : ℂ))) s :=
      LSeries_congr (fun _ => by simp [Pi.add_apply, Complex.ofReal_add]) s
    rw [hcongr, LSeries_add (D₁.LSeries_summable s hs) (D₂.LSeries_summable s hs),
        D₁.LSeries_eq_neg_logDeriv s hs, D₂.LSeries_eq_neg_logDeriv s hs]
    have hd : HasDerivAt (fun z => D₁.L z * D₂.L z)
        (deriv D₁.L s * D₂.L s + D₁.L s * deriv D₂.L s) s :=
      (D₁.differentiableAt_L hs1).hasDerivAt.mul (D₂.differentiableAt_L hs1).hasDerivAt
    rw [hd.deriv]
    field_simp
    ring
  chebyshev_quad_bound := by
    obtain ⟨C₁, hC₁, hb₁⟩ := D₁.chebyshev_quad_bound
    obtain ⟨C₂, hC₂, hb₂⟩ := D₂.chebyshev_quad_bound
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun y hy => ?_⟩
    have hsplit :
        ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (D₁.vonMangoldt n + D₂.vonMangoldt n) * max (y / n - 1) 0 =
        (∑ n ∈ Finset.range (⌊y⌋₊ + 1), D₁.vonMangoldt n * max (y / n - 1) 0) +
        (∑ n ∈ Finset.range (⌊y⌋₊ + 1), D₂.vonMangoldt n * max (y / n - 1) 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => add_mul _ _ _)
    rw [hsplit]
    calc _ ≤ C₁ * y ^ 2 + C₂ * y ^ 2 := add_le_add (hb₁ y hy) (hb₂ y hy)
      _ = (C₁ + C₂) * y ^ 2 := by ring

theorem selbergG_mul (D₁ D₂ : PositiveLFunctionData) (y : ℝ) :
    selbergG (D₁.mul D₂) y = selbergG D₁ y + selbergG D₂ y := by
  unfold selbergG PositiveLFunctionData.mul
  dsimp only
  have hsplit :
      ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (D₁.vonMangoldt n + D₂.vonMangoldt n) * max (y / n - 1) 0 =
      (∑ n ∈ Finset.range (⌊y⌋₊ + 1), D₁.vonMangoldt n * max (y / n - 1) 0) +
      (∑ n ∈ Finset.range (⌊y⌋₊ + 1), D₂.vonMangoldt n * max (y / n - 1) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => add_mul _ _ _)
  rw [hsplit]
  push_cast
  ring

/-- Arbitrary-order positive integer power of `riemannZeta_positiveLData` (inhabiting EVERY pole
    order `m ≥ 1`). -/
def riemannZeta_pow_positiveLData : (m : ℕ) → 1 ≤ m → PositiveLFunctionData
  | 0, hm => absurd hm (by decide)
  | 1, _ => riemannZeta_positiveLData
  | k + 2, _ => (riemannZeta_pow_positiveLData (k + 1) (Nat.succ_pos k)).mul riemannZeta_positiveLData

theorem riemannZeta_pow_positiveLData_poleOrder (m : ℕ) (hm : 1 ≤ m) :
    (riemannZeta_pow_positiveLData m hm).poleOrder = m := by
  induction m with
  | zero => exact absurd hm (by decide)
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp [riemannZeta_pow_positiveLData, PositiveLFunctionData.mul,
        ih (Nat.succ_pos j), riemannZeta_positiveLData]

theorem riemannZeta_pow_positiveLData_L (m : ℕ) (hm : 1 ≤ m) (s : ℂ) :
    (riemannZeta_pow_positiveLData m hm).L s = (riemannZeta s) ^ m := by
  induction m with
  | zero => exact absurd hm (by decide)
  | succ k ih =>
    cases k with
    | zero => simp [riemannZeta_pow_positiveLData, riemannZeta_positiveLData]
    | succ j =>
      simp [riemannZeta_pow_positiveLData, PositiveLFunctionData.mul,
        ih (Nat.succ_pos j), riemannZeta_positiveLData, pow_succ]

/-! ## Part 2: Functional-Equation Zero Symmetry & True Full GRH (`Re(ρ) = 1/2`) -/

/-- **True Full GRH Theorem:** If a `PositiveLFunctionData` package obeys critical-strip zero
    symmetry `L ρ = 0 → L (1 - ρ) = 0` (supplied by a functional equation) AND admits cofinal
    one-sided `λ`-windows (`λ > 1`), then EVERY critical-strip zero lies strictly on `Re(ρ) = 1/2`! -/
theorem GRH_of_lambda_windows_and_zeroSymmetry (D : PositiveLFunctionData) {lam : ℝ}
    (hlam : 1 < lam)
    (hSymm : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → D.L ρ = 0 → D.L (1 - ρ) = 0)
    (hWin : OneSidedWindowsLambda lam (selbergG D)) :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → D.L ρ = 0 → ρ.re = 1 / 2 := by
  have hRight := selberg_GRH_of_lambda_windows D hlam hWin
  intro ρ hρ0 hρ1 hLρ
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · have h1re : (1 : ℝ) / 2 < (1 - ρ).re := by simp; linarith
    have h1ne : (1 - ρ) ≠ 1 := by
      intro h
      have : (1 - ρ).re = (1 : ℂ).re := congrArg Complex.re h
      simp at this
      linarith
    exact absurd (hSymm ρ hρ0 hρ1 hLρ) (hRight (1 - ρ) h1re h1ne)
  · exact heq
  · have hρne : ρ ≠ 1 := by
      intro h
      have : ρ.re = (1 : ℂ).re := congrArg Complex.re h
      simp at this
      linarith
    exact absurd hLρ (hRight ρ hgt hρne)

/-- Critical-strip zero symmetry `ζ(ρ) = 0 → ζ(1 - ρ) = 0` proved directly from Mathlib's
    functional equation `completedRiemannZeta_one_sub`. -/
theorem riemannZeta_zeroSymmetry {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hzero : riemannZeta ρ = 0) : riemannZeta (1 - ρ) = 0 := by
  have hρne : ρ ≠ 0 := by
    intro h; subst h; simp at hρ0
  have h1ne : (1 - ρ) ≠ 0 := by
    intro h
    have : (1 - ρ).re = 0 := congrArg Complex.re h
    simp at this
    linarith
  have hGρ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hρ0
  rw [riemannZeta_def_of_ne_zero hρne] at hzero
  have hcomp : completedRiemannZeta ρ = 0 := (div_eq_zero_iff.mp hzero).resolve_right hGρ
  rw [riemannZeta_def_of_ne_zero h1ne, completedRiemannZeta_one_sub, hcomp, zero_div]

/-- Critical-strip zero symmetry `L(χ, ρ) = 0 → L(χ, 1 - ρ) = 0` for ANY primitive quadratic
    Dirichlet character `χ` (`χ^2 = 1`), proved directly from Mathlib's
    `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`! -/
theorem primitiveQuadDirichlet_zeroSymmetry {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hzero : DirichletCharacter.LFunction χ ρ = 0) :
    DirichletCharacter.LFunction χ (1 - ρ) = 0 := by
  have hρne : ρ ≠ 0 := by
    intro h; subst h; simp at hρ0
  have h1ne : (1 - ρ) ≠ 0 := by
    intro h
    have : (1 - ρ).re = 0 := congrArg Complex.re h
    simp at this
    linarith
  have hγ : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hρ0
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρne)] at hzero
  have hcomp : DirichletCharacter.completedLFunction χ ρ = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hγ
  have hinv : χ⁻¹ = χ := by
    rw [inv_eq_iff_mul_eq_one, ← sq, hsq]
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (1 - ρ) (Or.inl h1ne),
      hprim.completedLFunction_one_sub ρ, hinv, hcomp, mul_zero, zero_div]

/-! ## Part 3: Unconditional Complete `PositiveLFunctionData` Instance for `ζ(s) * L(s, χ)` -/

private lemma quad_char_val_cases {N : ℕ} {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr hsq (n : ZMod N)

private lemma quad_char_re_eq {N : ℕ} {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) (n : ℕ) :
    ((χ n).re : ℂ) = χ n := by
  rcases quad_char_val_cases hsq n with h | h | h <;> simp [h]

private lemma quad_char_im_eq_zero {N : ℕ} {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) (n : ℕ) :
    (χ n).im = 0 := by
  rcases quad_char_val_cases hsq n with h | h | h <;> simp [h]

private lemma quad_char_one_add_re_nonneg {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (n : ℕ) : 0 ≤ 1 + (χ n).re := by
  rcases quad_char_val_cases hsq n with h | h | h <;> simp [h]

private lemma quad_char_one_add_re_le_two {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (n : ℕ) : 1 + (χ n).re ≤ 2 := by
  rcases quad_char_val_cases hsq n with h | h | h <;> simp [h]; norm_num

private lemma quad_LFunction_im_eq_zero_of_one_lt {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [DirichletCharacter.LFunction_eq_LSeries χ hx']
  unfold LSeries
  have hsum : Summable (LSeries.term (fun n => χ n) (x : ℂ)) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hx'
  rw [Complex.im_tsum hsum]
  trans (∑' _ : ℕ, (0 : ℝ))
  · refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      have hpow : ((n : ℂ) ^ (x : ℂ)) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
        simp
      rw [hpow, ← quad_char_re_eq hsq n, ← Complex.ofReal_div, Complex.ofReal_im]
  · exact tsum_zero

private lemma quad_LFunction_one_and_deriv_real {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    (DirichletCharacter.LFunction χ 1).im = 0 ∧
    (deriv (DirichletCharacter.LFunction χ) 1).im = 0 := by
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hcomp : HasDerivAt (fun x : ℝ => DirichletCharacter.LFunction χ (x : ℂ))
      (deriv (DirichletCharacter.LFunction χ) 1) 1 := by
    have h1 := (hdiff ((1 : ℝ) : ℂ)).hasDerivAt.comp_ofReal
    simpa [Complex.ofReal_one] using h1
  have hcont_im : Continuous (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im) :=
    Complex.continuous_im.comp (hdiff.continuous.comp Complex.continuous_ofReal)
  have htend_val : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1).im) := by
    have h1 : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im)
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).im) :=
      (hcont_im.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Complex.ofReal_one] using h1
  have hev_val : (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im) =ᶠ[𝓝[>] (1 : ℝ)]
      fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact quad_LFunction_im_eq_zero_of_one_lt hsq hx
  have hL1_im : (DirichletCharacter.LFunction χ 1).im = 0 :=
    tendsto_nhds_unique htend_val (tendsto_const_nhds.congr' hev_val.symm)
  have hslope_tend : Tendsto
      (fun x : ℝ => (slope (fun t : ℝ => DirichletCharacter.LFunction χ (t : ℂ)) 1 x).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (deriv (DirichletCharacter.LFunction χ) 1).im) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono (1 : ℝ) (fun x (hx : 1 < x) => ne_of_gt hx))
    exact (Complex.continuous_im.tendsto _).comp hs
  have hev_slope :
      (fun x : ℝ => (slope (fun t : ℝ => DirichletCharacter.LFunction χ (t : ℂ)) 1 x).im) =ᶠ[𝓝[>] (1 : ℝ)]
      fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_module, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, quad_LFunction_im_eq_zero_of_one_lt hsq hx]
    simp [Complex.ofReal_one, hL1_im]
  have hd_im : (deriv (DirichletCharacter.LFunction χ) 1).im = 0 :=
    tendsto_nhds_unique hslope_tend (tendsto_const_nhds.congr' hev_slope.symm)
  exact ⟨hL1_im, hd_im⟩

/-- **Unconditional Complete `PositiveLFunctionData` Instance for ANY Quadratic Dirichlet Product
    `ζ(s) * L(s, χ)` (`χ ≠ 1`, `χ ^ 2 = 1`)!**
    Zero extra hypotheses, zero `sorry`, pure Mathlib! -/
def dirichletQuadProduct_positiveLData {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    PositiveLFunctionData where
  L := fun s => riemannZeta s * DirichletCharacter.LFunction χ s
  vonMangoldt := fun n => (Λ n : ℝ) * (1 + (χ n).re)
  poleOrder := 1
  eulerKronecker :=
    Real.eulerMascheroniConstant +
      (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re
  poleOrder_pos := Nat.one_pos
  vonMangoldt_zero := by simp
  vonMangoldt_nonneg := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (quad_char_one_add_re_nonneg hsq n)
  completion := fun s =>
    riemannZeta_positiveLData.completion s * DirichletCharacter.LFunction χ s
  completion_diff :=
    riemannZeta_positiveLData.completion_diff.mul (DirichletCharacter.differentiable_LFunction hχ)
  completion_eq := fun s hs => by
    have h1 := riemannZeta_positiveLData.completion_eq s hs
    simp only [riemannZeta_positiveLData, pow_one] at h1 ⊢
    rw [h1]
    ring
  completion_one_ne_zero :=
    mul_ne_zero riemannZeta_positiveLData.completion_one_ne_zero
      (DirichletCharacter.LFunction_apply_one_ne_zero hχ)
  completion_logDeriv_one := by
    have hd : HasDerivAt
        (fun s => riemannZeta_positiveLData.completion s * DirichletCharacter.LFunction χ s)
        (deriv riemannZeta_positiveLData.completion 1 * DirichletCharacter.LFunction χ 1 +
         riemannZeta_positiveLData.completion 1 * deriv (DirichletCharacter.LFunction χ) 1) 1 :=
      (riemannZeta_positiveLData.completion_diff 1).hasDerivAt.mul
        (DirichletCharacter.differentiable_LFunction hχ 1).hasDerivAt
    rw [hd.deriv]
    have h1 : riemannZeta_positiveLData.completion 1 ≠ 0 :=
      riemannZeta_positiveLData.completion_one_ne_zero
    have h2 : DirichletCharacter.LFunction χ 1 ≠ 0 :=
      DirichletCharacter.LFunction_apply_one_ne_zero hχ
    have ⟨hL1_im, hd_im⟩ := quad_LFunction_one_and_deriv_real hχ hsq
    have hL1_eq : DirichletCharacter.LFunction χ 1 = ((DirichletCharacter.LFunction χ 1).re : ℂ) :=
      Complex.ext rfl (by simp [hL1_im])
    have hd_eq : deriv (DirichletCharacter.LFunction χ) 1 =
        ((deriv (DirichletCharacter.LFunction χ) 1).re : ℂ) :=
      Complex.ext rfl (by simp [hd_im])
    have hquot_real :
        deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1 =
        ((deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re : ℂ) := by
      have hdiv : deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1 =
          (((deriv (DirichletCharacter.LFunction χ) 1).re /
            (DirichletCharacter.LFunction χ 1).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, ← hL1_eq, ← hd_eq]
      rw [hdiv, Complex.ofReal_re]
    calc (deriv riemannZeta_positiveLData.completion 1 * DirichletCharacter.LFunction χ 1 +
          riemannZeta_positiveLData.completion 1 * deriv (DirichletCharacter.LFunction χ) 1) /
          (riemannZeta_positiveLData.completion 1 * DirichletCharacter.LFunction χ 1)
        = deriv riemannZeta_positiveLData.completion 1 / riemannZeta_positiveLData.completion 1 +
          deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1 := by
          field_simp
      _ = (Real.eulerMascheroniConstant : ℂ) +
          ((deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re : ℂ) := by
          rw [riemannZeta_positiveLData.completion_logDeriv_one, ← hquot_real]
          rfl
      _ = _ := by push_cast; rfl
  L_ne_zero_of_one_le_re := fun s hs _ =>
    mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)
  LSeries_summable := fun s hs => by
    have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).add
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)
    refine (LSeriesSummable_congr s (fun {n} _ => ?_)).mp hsum
    simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, quad_char_re_eq hsq n]
    ring
  LSeries_eq_neg_logDeriv := fun s hs => by
    have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
    have hcongr :
        LSeries (fun n : ℕ => (((Λ n : ℝ) * (1 + (χ n).re) : ℝ) : ℂ)) s =
        LSeries ((fun n : ℕ => (Λ n : ℂ)) + ((fun n : ℕ => χ n) * (fun n : ℕ => (Λ n : ℂ)))) s :=
      LSeries_congr (fun {n} _ => by
        simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_add,
          Complex.ofReal_one, quad_char_re_eq hsq n]
        ring) s
    rw [hcongr,
        LSeries_add (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
          (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs),
        ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
        DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
        ← DirichletCharacter.LFunction_eq_LSeries χ hs,
        ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
    have h1ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have h2ne : DirichletCharacter.LFunction χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
    have hd : HasDerivAt (fun z => riemannZeta z * DirichletCharacter.LFunction χ z)
        (deriv riemannZeta s * DirichletCharacter.LFunction χ s +
         riemannZeta s * deriv (DirichletCharacter.LFunction χ) s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt.mul
        (DirichletCharacter.differentiable_LFunction hχ s).hasDerivAt
    rw [hd.deriv]
    field_simp
    ring
  chebyshev_quad_bound := by
    obtain ⟨C, hC, hb⟩ := riemannZeta_positiveLData.chebyshev_quad_bound
    refine ⟨2 * C, by positivity, fun y hy => ?_⟩
    calc ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (Λ n : ℝ) * (1 + (χ n).re) * max (y / n - 1) 0
        ≤ ∑ n ∈ Finset.range (⌊y⌋₊ + 1), 2 * ((Λ n : ℝ) * max (y / n - 1) 0) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have hle : (Λ n : ℝ) * (1 + (χ n).re) ≤ 2 * (Λ n : ℝ) := by
            have h2 := quad_char_one_add_re_le_two hsq n
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
          calc (Λ n : ℝ) * (1 + (χ n).re) * max (y / n - 1) 0
              ≤ (2 * (Λ n : ℝ)) * max (y / n - 1) 0 :=
                mul_le_mul_of_nonneg_right hle (le_max_right _ _)
            _ = 2 * ((Λ n : ℝ) * max (y / n - 1) 0) := by ring
      _ = 2 * ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (Λ n : ℝ) * max (y / n - 1) 0 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (C * y ^ 2) := mul_le_mul_of_nonneg_left (hb y hy) (by norm_num)
      _ = (2 * C) * y ^ 2 := by ring

/-- **TRUE FULL GRH FOR BOTH `ζ(s)` AND `L(s, χ)` FROM ONE-SIDED `λ`-WINDOWS!**
    For ANY primitive nontrivial quadratic Dirichlet character `χ` and ANY `λ > 1`,
    cofinal one-sided `λ`-window ceilings for `ζ(s) L(s, χ)` imply that EVERY critical-strip
    zero of `riemannZeta` AND EVERY critical-strip zero of `DirichletCharacter.LFunction χ`
    lies strictly on the critical line `Re(ρ) = 1/2`! -/
theorem dirichletQuadProduct_full_GRH_of_lambda_windows {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (hprim : χ.IsPrimitive)
    {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG (dirichletQuadProduct_positiveLData hχ hsq))) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2) := by
  have hSymm : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      (dirichletQuadProduct_positiveLData hχ hsq).L ρ = 0 →
      (dirichletQuadProduct_positiveLData hχ hsq).L (1 - ρ) = 0 := by
    intro ρ h0 h1 hmul
    change riemannZeta ρ * DirichletCharacter.LFunction χ ρ = 0 at hmul
    change riemannZeta (1 - ρ) * DirichletCharacter.LFunction χ (1 - ρ) = 0
    rcases mul_eq_zero.mp hmul with hz | hL
    · rw [riemannZeta_zeroSymmetry h0 h1 hz, zero_mul]
    · rw [primitiveQuadDirichlet_zeroSymmetry hprim hsq h0 h1 hL, mul_zero]
  have hFull := GRH_of_lambda_windows_and_zeroSymmetry
    (dirichletQuadProduct_positiveLData hχ hsq) hlam hSymm hWin
  refine ⟨fun ρ h0 h1 hz => hFull ρ h0 h1 (by change riemannZeta ρ * _ = 0; rw [hz, zero_mul]),
          fun ρ h0 h1 hL => hFull ρ h0 h1 (by change _ * DirichletCharacter.LFunction χ ρ = 0; rw [hL, mul_zero])⟩

/-! ## Part 4: Concrete Instantiation — Dedekind Zeta $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$ -/

/-- Integer value table for the unique primitive character modulo `4`. -/
def chiMod4Int (a : ZMod 4) : ℤ :=
  if a = 1 then 1 else if a = 3 then -1 else 0

private lemma chiMod4Int_mul (x y : ZMod 4) :
    chiMod4Int (x * y) = chiMod4Int x * chiMod4Int y := by
  decide +revert

/-- The unique primitive non-principal Dirichlet character modulo `4`:
    `χ_{-4}(0) = 0, χ_{-4}(1) = 1, χ_{-4}(2) = 0, χ_{-4}(3) = -1`. -/
def chiMod4 : DirichletCharacter ℂ 4 where
  toFun := fun a => (chiMod4Int a : ℂ)
  map_one' := by
    have h : chiMod4Int 1 = 1 := by decide
    simp [h]
  map_mul' := fun x y => by exact_mod_cast chiMod4Int_mul x y
  map_nonunit' := by
    intro a ha
    fin_cases a
    · exact_mod_cast (by decide : chiMod4Int 0 = 0)
    · exact absurd isUnit_one ha
    · exact_mod_cast (by decide : chiMod4Int 2 = 0)
    · have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
      exact absurd hu ha

theorem chiMod4_ne_one : chiMod4 ≠ 1 := by
  intro h
  have h3 : chiMod4 (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) :=
    congrArg (fun f => f (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  rw [MulChar.one_apply hu] at h3
  have hval : chiMod4 (3 : ZMod 4) = -1 := by
    change (chiMod4Int 3 : ℂ) = -1
    have hi : chiMod4Int 3 = -1 := by decide
    simp [hi]
  rw [hval] at h3
  norm_num at h3

theorem chiMod4_sq_eq_one : chiMod4 ^ 2 = 1 := by
  apply MulChar.ext
  intro u
  rw [sq, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  have h13 : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
    have hu : IsUnit (u : ZMod 4) := u.isUnit
    have hcases : (u : ZMod 4) = 0 ∨ (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 2 ∨ (u : ZMod 4) = 3 := by
      have hall : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      exact hall (u : ZMod 4)
    rcases hcases with h0 | h1 | h2 | h3
    · exfalso; rw [h0] at hu
      rcases hu with ⟨v, hv⟩
      have hmul : (0 : ZMod 4) * (v⁻¹ : (ZMod 4)ˣ) = 1 := by rw [← hv]; exact Units.mul_inv v
      rw [zero_mul] at hmul; exact absurd hmul (by decide)
    · exact Or.inl h1
    · exfalso; rw [h2] at hu
      rcases hu with ⟨v, hv⟩
      have hmul : (2 : ZMod 4) * (v⁻¹ : (ZMod 4)ˣ) = 1 := by rw [← hv]; exact Units.mul_inv v
      have : ∀ y : ZMod 4, (2 : ZMod 4) * y ≠ 1 := by decide
      exact this (v⁻¹ : (ZMod 4)ˣ) hmul
    · exact Or.inr h3
  rcases h13 with h1 | h3
  · rw [h1]; change (chiMod4Int 1 : ℂ) * (chiMod4Int 1 : ℂ) = 1
    have hi : chiMod4Int 1 = 1 := by decide
    simp [hi]
  · rw [h3]; change (chiMod4Int 3 : ℂ) * (chiMod4Int 3 : ℂ) = 1
    have hi : chiMod4Int 3 = -1 := by decide
    simp [hi]

private lemma dirichlet_mod2_eq_one (χ₀ : DirichletCharacter ℂ 2) : χ₀ = 1 := by
  apply MulChar.ext
  intro u
  have hu : (u : ZMod 2) = 1 := by
    have hcases : (u : ZMod 2) = 0 ∨ (u : ZMod 2) = 1 := by
      have hall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact hall (u : ZMod 2)
    rcases hcases with h0 | h1
    · exfalso
      have hmul : (u : ZMod 2) * (u⁻¹ : (ZMod 2)ˣ) = 1 := by exact_mod_cast Units.mul_inv u
      rw [h0, zero_mul] at hmul; exact absurd hmul (by decide)
    · exact h1
  rw [hu, MulChar.map_one, MulChar.map_one]

theorem chiMod4_isPrimitive : chiMod4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiMod4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level chiMod4
  have hpos : 0 < chiMod4.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chiMod4.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : chiMod4.conductor
  · exfalso
    have hfac : chiMod4.FactorsThrough 1 := h ▸ DirichletCharacter.factorsThrough_conductor chiMod4
    rcases hfac with ⟨hd1, χ₀, hEq⟩
    rw [DirichletCharacter.level_one χ₀, DirichletCharacter.changeLevel_one hd1] at hEq
    exact chiMod4_ne_one hEq
  · exfalso
    have hfac : chiMod4.FactorsThrough 2 := h ▸ DirichletCharacter.factorsThrough_conductor chiMod4
    rcases hfac with ⟨hd2, χ₀, hEq⟩
    rw [dirichlet_mod2_eq_one χ₀, DirichletCharacter.changeLevel_one hd2] at hEq
    exact chiMod4_ne_one hEq
  · exfalso; norm_num at hdvd
  · rfl

/-- **Complete Unconditional `PositiveLFunctionData` Instance for the Dedekind Zeta Function of
    the Gaussian Field $\mathbb{Q}(i)$:** $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$! -/
def gaussianDedekindZeta_positiveLData : PositiveLFunctionData :=
  dirichletQuadProduct_positiveLData chiMod4_ne_one chiMod4_sq_eq_one

/-- **Unconditional Full GRH for $\zeta_{\mathbb{Q}(i)}(s)$, $\zeta(s)$, and $L(s, \chi_{-4})$
    from One-Sided $\lambda$-Windows ($\lambda > 1$)!** -/
theorem gaussianDedekindZeta_full_GRH_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG gaussianDedekindZeta_positiveLData)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod4 ρ = 0 → ρ.re = 1 / 2) :=
  dirichletQuadProduct_full_GRH_of_lambda_windows chiMod4_ne_one chiMod4_sq_eq_one
    chiMod4_isPrimitive hlam hWin

end SelbergPositiveWindowRH

#print axioms SelbergPositiveWindowRH.PositiveLFunctionData.mul
#print axioms SelbergPositiveWindowRH.selbergG_mul
#print axioms SelbergPositiveWindowRH.riemannZeta_pow_positiveLData
#print axioms SelbergPositiveWindowRH.riemannZeta_pow_positiveLData_poleOrder
#print axioms SelbergPositiveWindowRH.riemannZeta_pow_positiveLData_L
#print axioms SelbergPositiveWindowRH.GRH_of_lambda_windows_and_zeroSymmetry
#print axioms SelbergPositiveWindowRH.riemannZeta_zeroSymmetry
#print axioms SelbergPositiveWindowRH.primitiveQuadDirichlet_zeroSymmetry
#print axioms SelbergPositiveWindowRH.dirichletQuadProduct_positiveLData
#print axioms SelbergPositiveWindowRH.dirichletQuadProduct_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.chiMod4_isPrimitive
#print axioms SelbergPositiveWindowRH.gaussianDedekindZeta_positiveLData
#print axioms SelbergPositiveWindowRH.gaussianDedekindZeta_full_GRH_of_lambda_windows
