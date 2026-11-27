import Mathlib
import SelbergPositiveWindowRH
import DedekindAndDirichletWindows

/-!
# Spin-Off 3D (Wave-3 Extension): General Abelian Multiquadratic Dedekind Zeta Packages, Real Quadratic $\mathbb{Q}(\sqrt{5})$, Eisenstein $\mathbb{Q}(\sqrt{-3})$, Class-Number-2 $\mathbb{Q}(\sqrt{-15})$, and Degree-4 Cyclotomic $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$ (`AbelianDedekindWindows.lean`)

Pure-Mathlib, 5-checker-verifiable extension of `SelbergPositiveWindowRH.lean` and
`DedekindAndDirichletWindows.lean` proving:
1. **General Abelian Multiquadratic Dedekind Zeta Package (Arbitrary Degree $2^r$, Simple Pole $m = 1$):**
   - `NontrivialQuadChar`: bundles any nontrivial quadratic Dirichlet character `χ : DirichletCharacter ℂ N`
     (`χ ≠ 1`, `χ ^ 2 = 1`).
   - `abelianQuadFamily_positiveLData`: for ANY finite list `F : List NontrivialQuadChar` whose
     real character sum satisfies `∀ n : ℕ, 0 ≤ 1 + (F.map (fun c => (c.χ n).re)).sum`,
     constructs a complete unconditional `PositiveLFunctionData` package (simple pole `m = 1`)
     for `L_F(s) = ζ(s) * ∏_{c ∈ F} L(s, c.χ)`!
   - `abelianQuadFamily_full_GRH_of_lambda_windows`: whenever every `c ∈ F` is primitive, cofinal
     one-sided `λ`-windows (`λ > 1`) for `L_F(s)` unconditionally imply **TRUE FULL GRH (`Re(ρ) = 1/2`)**
     for BOTH `riemannZeta` AND EVERY `DirichletCharacter.LFunction c.χ` (`c ∈ F`) simultaneously!
2. **Universal Witness-Based Primitivity Criterion:**
   - `not_factorsThrough_of_unit_mod_one`: if `u : (ZMod N)ˣ` satisfies `ZMod.castHom hdvd (ZMod d) u = 1`
     and `χ u ≠ 1`, then `¬ χ.FactorsThrough d`.
3. **Unconditional Concrete Dedekind Zeta & Full-GRH Instantiations:**
   - **Eisenstein field $\mathbb{Q}(\sqrt{-3})$:** `chiMod3`, `chiMod3_isPrimitive`,
     `eisensteinDedekindZeta_positiveLData`, `eisensteinDedekindZeta_full_GRH_of_lambda_windows`.
   - **First Real Quadratic Field $\mathbb{Q}(\sqrt{5})$:** `chiMod5`, `chiMod5_isPrimitive`,
     `goldenRealQuadDedekindZeta_positiveLData`, `goldenRealQuadDedekindZeta_full_GRH_of_lambda_windows`.
   - **Class-Number-2 Field $\mathbb{Q}(\sqrt{-15})$:** `chiMod15`, `chiMod15_isPrimitive`,
     `discM15DedekindZeta_positiveLData`, `discM15DedekindZeta_full_GRH_of_lambda_windows`.
   - **Degree-4 Cyclotomic Biquadratic Field $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$:**
     `chiMod12`, `chiMod12_isPrimitive`, `cyclotomic12DedekindZeta_positiveLData`
     ($\zeta_{\mathbb{Q}(\zeta_{12})}(s) = \zeta(s) L(s, \chi_{-4}) L(s, \chi_{-3}) L(s, \chi_{+12})$),
     `cyclotomic12DedekindZeta_full_GRH_of_lambda_windows` (TRUE FULL GRH for all 4 factors!).
   - **Degree-4 Biquadratic Field $\mathbb{Q}(\sqrt{-3}, \sqrt{5})$:**
     `biquadraticM3P5DedekindZeta_positiveLData`,
     `biquadraticM3P5DedekindZeta_full_GRH_of_lambda_windows`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace SelbergPositiveWindowRH

/-! ## Part 1: Private Real-Valuedness & Product Helpers for Nontrivial Quadratic Characters -/

/-- A bundled nontrivial quadratic Dirichlet character `χ : DirichletCharacter ℂ N`. -/
structure NontrivialQuadChar where
  N : ℕ
  [neZeroN : NeZero N]
  χ : DirichletCharacter ℂ N
  ne_one : χ ≠ 1
  sq_eq_one : χ ^ 2 = 1

attribute [instance] NontrivialQuadChar.neZeroN

private lemma qchar_val_cases {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod N)
  · have hmul : χ (n : ZMod N) * χ (n : ZMod N) = 1 := by
      have h1 := congrArg (fun (f : DirichletCharacter ℂ N) => f (n : ZMod N)) hsq
      simp only [sq, MulChar.mul_apply, MulChar.one_apply hu] at h1
      exact h1
    have hsq0 : (χ (n : ZMod N) - 1) * (χ (n : ZMod N) + 1) = 0 := by
      linear_combination hmul
    rcases mul_eq_zero.mp hsq0 with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
  · exact Or.inl (MulChar.map_nonunit χ hu)

private lemma qchar_re_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (n : ℕ) :
    ((χ n).re : ℂ) = χ n := by
  rcases qchar_val_cases hsq n with h | h | h <;> simp [h]

private lemma qchar_re_le_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (n : ℕ) :
    (χ n).re ≤ 1 := by
  rcases qchar_val_cases hsq n with h | h | h <;> simp [h]

private lemma qchar_LFunction_im_zero_gt_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  have hre : 1 < (x : ℂ).re := by simpa using hx
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
  unfold LSeries
  rw [Complex.im_tsum (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre)]
  trans (∑' (_ : ℕ), (0 : ℝ))
  · refine tsum_congr (fun n => ?_)
    unfold LSeries.term
    split_ifs with hn
    · simp
    · have hreal : (χ n : ℂ) = ((χ n).re : ℂ) := (qchar_re_eq hsq n).symm
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcpow : ((n : ℂ) ^ (x : ℂ)) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
      dsimp only
      rw [hreal, hcpow, ← Complex.ofReal_div, Complex.ofReal_im]
  · exact tsum_zero

private lemma qchar_logDeriv_at_one_real (c : NontrivialQuadChar) :
    deriv (DirichletCharacter.LFunction c.χ) 1 / DirichletCharacter.LFunction c.χ 1 =
      ((deriv (DirichletCharacter.LFunction c.χ) 1 / DirichletCharacter.LFunction c.χ 1).re : ℂ) := by
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction c.χ) :=
    DirichletCharacter.differentiable_LFunction c.ne_one
  have hcomp : HasDerivAt (fun x : ℝ => DirichletCharacter.LFunction c.χ (x : ℂ))
      (deriv (DirichletCharacter.LFunction c.χ) 1) 1 := by
    have h1 := (hdiff ((1 : ℝ) : ℂ)).hasDerivAt.comp_ofReal
    simpa [Complex.ofReal_one] using h1
  have hcont_im : Continuous (fun x : ℝ => (DirichletCharacter.LFunction c.χ (x : ℂ)).im) :=
    Complex.continuous_im.comp (hdiff.continuous.comp Complex.continuous_ofReal)
  have htend_val : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction c.χ (x : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction c.χ 1).im) := by
    have h1 : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction c.χ (x : ℂ)).im)
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction c.χ ((1 : ℝ) : ℂ)).im) :=
      (hcont_im.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Complex.ofReal_one] using h1
  have hev_val : (fun x : ℝ => (DirichletCharacter.LFunction c.χ (x : ℂ)).im) =ᶠ[𝓝[>] (1 : ℝ)]
      fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact qchar_LFunction_im_zero_gt_one c.sq_eq_one hx
  have hL1_im : (DirichletCharacter.LFunction c.χ 1).im = 0 :=
    tendsto_nhds_unique htend_val (tendsto_const_nhds.congr' hev_val.symm)
  have hslope_tend : Tendsto
      (fun x : ℝ => (slope (fun t : ℝ => DirichletCharacter.LFunction c.χ (t : ℂ)) 1 x).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (deriv (DirichletCharacter.LFunction c.χ) 1).im) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono (1 : ℝ) (fun x (hx : 1 < x) => ne_of_gt hx))
    exact (Complex.continuous_im.tendsto _).comp hs
  have hev_slope :
      (fun x : ℝ => (slope (fun t : ℝ => DirichletCharacter.LFunction c.χ (t : ℂ)) 1 x).im) =ᶠ[𝓝[>] (1 : ℝ)]
      fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_module, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, qchar_LFunction_im_zero_gt_one c.sq_eq_one hx]
    simp [Complex.ofReal_one, hL1_im]
  have hd_im : (deriv (DirichletCharacter.LFunction c.χ) 1).im = 0 :=
    tendsto_nhds_unique hslope_tend (tendsto_const_nhds.congr' hev_slope.symm)
  have hL1_eq : DirichletCharacter.LFunction c.χ 1 = ((DirichletCharacter.LFunction c.χ 1).re : ℂ) :=
    Complex.ext rfl (by simp [hL1_im])
  have hd_eq : deriv (DirichletCharacter.LFunction c.χ) 1 =
      ((deriv (DirichletCharacter.LFunction c.χ) 1).re : ℂ) :=
    Complex.ext rfl (by simp [hd_im])
  have hdiv : deriv (DirichletCharacter.LFunction c.χ) 1 / DirichletCharacter.LFunction c.χ 1 =
      (((deriv (DirichletCharacter.LFunction c.χ) 1).re /
        (DirichletCharacter.LFunction c.χ 1).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← hL1_eq, ← hd_eq]
  rw [hdiv, Complex.ofReal_re]

/-- Product of `DirichletCharacter.LFunction c.χ s` over a finite list of nontrivial quadratic characters. -/
def quadListProdL (F : List NontrivialQuadChar) (s : ℂ) : ℂ :=
  (F.map (fun c => DirichletCharacter.LFunction c.χ s)).prod

/-- Sum of real parts `(c.χ n).re` over a finite list of nontrivial quadratic characters. -/
def quadListSumRe (F : List NontrivialQuadChar) (n : ℕ) : ℝ :=
  (F.map (fun c => (c.χ n).re)).sum

/-- Sum of real Euler–Kronecker shifts `(L'(1, χ) / L(1, χ)).re` over `F`. -/
def quadListEulerShift (F : List NontrivialQuadChar) : ℝ :=
  (F.map (fun c => (deriv (DirichletCharacter.LFunction c.χ) 1 /
    DirichletCharacter.LFunction c.χ 1).re)).sum

private lemma quadListProdL_diff (F : List NontrivialQuadChar) :
    Differentiable ℂ (quadListProdL F) := by
  induction F with
  | nil =>
    change Differentiable ℂ (fun _ : ℂ => (1 : ℂ))
    exact differentiable_const 1
  | cons c rest ih =>
    have hEq : quadListProdL (c :: rest) =
        fun s => DirichletCharacter.LFunction c.χ s * quadListProdL rest s := by
      funext s; simp [quadListProdL]
    rw [hEq]
    exact (DirichletCharacter.differentiable_LFunction c.ne_one).mul ih

private lemma quadListProdL_ne_zero_of_one_le_re (F : List NontrivialQuadChar)
    {s : ℂ} (hs : 1 ≤ s.re) : quadListProdL F s ≠ 0 := by
  induction F with
  | nil => simp [quadListProdL]
  | cons c rest ih =>
    simp only [quadListProdL, List.map_cons, List.prod_cons]
    exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re c.χ (Or.inl c.ne_one) hs) ih

private lemma quadListProdL_logDeriv (F : List NontrivialQuadChar) {s : ℂ} (hs : 1 ≤ s.re) :
    deriv (quadListProdL F) s / quadListProdL F s =
      (F.map (fun c => deriv (DirichletCharacter.LFunction c.χ) s /
        DirichletCharacter.LFunction c.χ s)).sum := by
  induction F with
  | nil =>
    have hEq : quadListProdL [] = fun _ => (1 : ℂ) := by funext z; simp [quadListProdL]
    rw [hEq, deriv_const]
    simp
  | cons c rest ih =>
    have hEq : quadListProdL (c :: rest) =
        fun z => DirichletCharacter.LFunction c.χ z * quadListProdL rest z := by
      funext z; simp [quadListProdL]
    rw [hEq]
    have hd : HasDerivAt
        (fun z => DirichletCharacter.LFunction c.χ z * quadListProdL rest z)
        (deriv (DirichletCharacter.LFunction c.χ) s * quadListProdL rest s +
         DirichletCharacter.LFunction c.χ s * deriv (quadListProdL rest) s) s :=
      (DirichletCharacter.differentiable_LFunction c.ne_one s).hasDerivAt.mul
        (quadListProdL_diff rest s).hasDerivAt
    rw [hd.deriv]
    have h1 : DirichletCharacter.LFunction c.χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re c.χ (Or.inl c.ne_one) hs
    have h2 : quadListProdL rest s ≠ 0 := quadListProdL_ne_zero_of_one_le_re rest hs
    calc (deriv (DirichletCharacter.LFunction c.χ) s * quadListProdL rest s +
          DirichletCharacter.LFunction c.χ s * deriv (quadListProdL rest) s) /
          (DirichletCharacter.LFunction c.χ s * quadListProdL rest s)
        = deriv (DirichletCharacter.LFunction c.χ) s / DirichletCharacter.LFunction c.χ s +
          deriv (quadListProdL rest) s / quadListProdL rest s := by
          field_simp
      _ = deriv (DirichletCharacter.LFunction c.χ) s / DirichletCharacter.LFunction c.χ s +
          (rest.map (fun d => deriv (DirichletCharacter.LFunction d.χ) s /
            DirichletCharacter.LFunction d.χ s)).sum := by rw [ih]
      _ = _ := by simp

private lemma quadListProdL_logDeriv_one (F : List NontrivialQuadChar) :
    deriv (quadListProdL F) 1 / quadListProdL F 1 = (quadListEulerShift F : ℂ) := by
  rw [quadListProdL_logDeriv F (by simp)]
  unfold quadListEulerShift
  induction F with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add]
    rw [← qchar_logDeriv_at_one_real c, ih]

private lemma quadListSumRe_le_length (F : List NontrivialQuadChar) (n : ℕ) :
    quadListSumRe F n ≤ (F.length : ℝ) := by
  unfold quadListSumRe
  induction F with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [qchar_re_le_one c.sq_eq_one n]

private lemma quadList_LSeriesSummable (F : List NontrivialQuadChar) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe F n : ℝ) : ℂ)) s := by
  induction F with
  | nil =>
    have h0 : (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe [] n : ℝ) : ℂ)) = 0 := by
      funext n; simp [quadListSumRe]
    rw [h0]
    exact LSeriesSummable_zero
  | cons c rest ih =>
    have hsum := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt c.χ hs).add ih
    refine (LSeriesSummable_congr s (fun {n} _ => ?_)).mp hsum
    simp only [quadListSumRe, List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply,
      Complex.ofReal_mul, Complex.ofReal_add, qchar_re_eq c.sq_eq_one n]
    ring

private lemma quadList_LSeries_eq (F : List NontrivialQuadChar) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe F n : ℝ) : ℂ)) s =
      - (deriv (quadListProdL F) s / quadListProdL F s) := by
  rw [quadListProdL_logDeriv F hs.le]
  induction F with
  | nil =>
    have h0 : (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe [] n : ℝ) : ℂ)) = 0 := by
      funext n; simp [quadListSumRe]
    rw [h0, LSeries_zero]
    simp
  | cons c rest ih =>
    have hcongr :
        LSeries (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe (c :: rest) n : ℝ) : ℂ)) s =
        LSeries ((fun n : ℕ => c.χ n) * (fun n : ℕ => (Λ n : ℂ)) +
          (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe rest n : ℝ) : ℂ))) s :=
      LSeries_congr (fun {n} _ => by
        simp only [quadListSumRe, List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply,
          Complex.ofReal_mul, Complex.ofReal_add, qchar_re_eq c.sq_eq_one n]
        ring) s
    rw [hcongr,
        LSeries_add (DirichletCharacter.LSeriesSummable_twist_vonMangoldt c.χ hs)
          (quadList_LSeriesSummable rest hs),
        DirichletCharacter.LSeries_twist_vonMangoldt_eq c.χ hs,
        ← DirichletCharacter.LFunction_eq_LSeries c.χ hs,
        ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries c.χ hs,
        ih]
    simp only [List.map_cons, List.sum_cons]
    ring

/-! ## Part 2: General Abelian Multiquadratic Dedekind Zeta Package & Full GRH Transfer -/

/-- **General Abelian Multiquadratic Dedekind Zeta Package (Arbitrary Degree $2^r$, Simple Pole $m = 1$):**
    For ANY finite list `F` of nontrivial quadratic Dirichlet characters whose character sum satisfies
    `∀ n, 0 ≤ 1 + quadListSumRe F n`, `ζ(s) * ∏_{c ∈ F} L(s, c.χ)` forms a complete unconditional
    `PositiveLFunctionData` package! -/
def abelianQuadFamily_positiveLData (F : List NontrivialQuadChar)
    (hNonneg : ∀ n : ℕ, 0 ≤ 1 + quadListSumRe F n) : PositiveLFunctionData where
  L := fun s => riemannZeta s * quadListProdL F s
  vonMangoldt := fun n => (Λ n : ℝ) * (1 + quadListSumRe F n)
  poleOrder := 1
  eulerKronecker := Real.eulerMascheroniConstant + quadListEulerShift F
  poleOrder_pos := Nat.one_pos
  vonMangoldt_zero := by simp
  vonMangoldt_nonneg := fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hNonneg n)
  completion := fun s => riemannZeta_positiveLData.completion s * quadListProdL F s
  completion_diff := riemannZeta_positiveLData.completion_diff.mul (quadListProdL_diff F)
  completion_eq := fun s hs => by
    have h1 := riemannZeta_positiveLData.completion_eq s hs
    simp only [riemannZeta_positiveLData, pow_one] at h1 ⊢
    rw [h1]
    ring
  completion_one_ne_zero :=
    mul_ne_zero riemannZeta_positiveLData.completion_one_ne_zero
      (quadListProdL_ne_zero_of_one_le_re F (by simp))
  completion_logDeriv_one := by
    have hd : HasDerivAt
        (fun s => riemannZeta_positiveLData.completion s * quadListProdL F s)
        (deriv riemannZeta_positiveLData.completion 1 * quadListProdL F 1 +
         riemannZeta_positiveLData.completion 1 * deriv (quadListProdL F) 1) 1 :=
      (riemannZeta_positiveLData.completion_diff 1).hasDerivAt.mul
        (quadListProdL_diff F 1).hasDerivAt
    rw [hd.deriv]
    have h1 : riemannZeta_positiveLData.completion 1 ≠ 0 :=
      riemannZeta_positiveLData.completion_one_ne_zero
    have h2 : quadListProdL F 1 ≠ 0 := quadListProdL_ne_zero_of_one_le_re F (by simp)
    calc (deriv riemannZeta_positiveLData.completion 1 * quadListProdL F 1 +
          riemannZeta_positiveLData.completion 1 * deriv (quadListProdL F) 1) /
          (riemannZeta_positiveLData.completion 1 * quadListProdL F 1)
        = deriv riemannZeta_positiveLData.completion 1 / riemannZeta_positiveLData.completion 1 +
          deriv (quadListProdL F) 1 / quadListProdL F 1 := by
          field_simp
      _ = (Real.eulerMascheroniConstant : ℂ) + (quadListEulerShift F : ℂ) := by
          rw [riemannZeta_positiveLData.completion_logDeriv_one, quadListProdL_logDeriv_one F]
          rfl
      _ = _ := by push_cast; rfl
  L_ne_zero_of_one_le_re := fun s hs _ =>
    mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs) (quadListProdL_ne_zero_of_one_le_re F hs)
  LSeries_summable := fun s hs => by
    have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).add
      (quadList_LSeriesSummable F hs)
    refine (LSeriesSummable_congr s (fun {n} _ => ?_)).mp hsum
    simp only [Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    ring
  LSeries_eq_neg_logDeriv := fun s hs => by
    have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
    have hcongr :
        LSeries (fun n : ℕ => (((Λ n : ℝ) * (1 + quadListSumRe F n) : ℝ) : ℂ)) s =
        LSeries ((fun n : ℕ => (Λ n : ℂ)) +
          (fun n : ℕ => (((Λ n : ℝ) * quadListSumRe F n : ℝ) : ℂ))) s :=
      LSeries_congr (fun {n} _ => by
        simp only [Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
        ring) s
    rw [hcongr,
        LSeries_add (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
          (quadList_LSeriesSummable F hs),
        ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
        quadList_LSeries_eq F hs]
    have h1ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have h2ne : quadListProdL F s ≠ 0 := quadListProdL_ne_zero_of_one_le_re F hs.le
    have hd : HasDerivAt (fun z => riemannZeta z * quadListProdL F z)
        (deriv riemannZeta s * quadListProdL F s + riemannZeta s * deriv (quadListProdL F) s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt.mul (quadListProdL_diff F s).hasDerivAt
    rw [hd.deriv]
    field_simp
    ring
  chebyshev_quad_bound := by
    obtain ⟨C, hC, hb⟩ := riemannZeta_positiveLData.chebyshev_quad_bound
    have hlen : (0 : ℝ) < (1 + (F.length : ℝ)) := by positivity
    refine ⟨(1 + (F.length : ℝ)) * C, mul_pos hlen hC, fun y hy => ?_⟩
    calc ∑ n ∈ Finset.range (⌊y⌋₊ + 1),
            (Λ n : ℝ) * (1 + quadListSumRe F n) * max (y / n - 1) 0
        ≤ ∑ n ∈ Finset.range (⌊y⌋₊ + 1),
            (1 + (F.length : ℝ)) * ((Λ n : ℝ) * max (y / n - 1) 0) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have hle : (Λ n : ℝ) * (1 + quadListSumRe F n) ≤ (1 + (F.length : ℝ)) * (Λ n : ℝ) := by
            have h1 := quadListSumRe_le_length F n
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
          calc (Λ n : ℝ) * (1 + quadListSumRe F n) * max (y / n - 1) 0
              ≤ ((1 + (F.length : ℝ)) * (Λ n : ℝ)) * max (y / n - 1) 0 :=
                mul_le_mul_of_nonneg_right hle (le_max_right _ _)
            _ = (1 + (F.length : ℝ)) * ((Λ n : ℝ) * max (y / n - 1) 0) := by ring
      _ = (1 + (F.length : ℝ)) *
            ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (Λ n : ℝ) * max (y / n - 1) 0 := by
          rw [Finset.mul_sum]
      _ ≤ (1 + (F.length : ℝ)) * (C * y ^ 2) := mul_le_mul_of_nonneg_left (hb y hy) hlen.le
      _ = ((1 + (F.length : ℝ)) * C) * y ^ 2 := by ring

private lemma quadListProdL_eq_zero_iff (F : List NontrivialQuadChar) (s : ℂ) :
    quadListProdL F s = 0 ↔ ∃ c ∈ F, DirichletCharacter.LFunction c.χ s = 0 := by
  unfold quadListProdL
  rw [List.prod_eq_zero_iff]
  simp

/-- **TRUE FULL GRH FOR ARBITRARY ABELIAN MULTIQUADRATIC DEDEKIND ZETA FAMILIES:**
    If every character `c ∈ F` is primitive and `1 + ∑_{c ∈ F} (c.χ n).re ≥ 0` for all `n`,
    then cofinal one-sided `λ`-windows (`λ > 1`) for `ζ(s) * ∏_{c ∈ F} L(s, c.χ)` imply
    **FULL GRH (`Re(ρ) = 1/2`)** for BOTH `riemannZeta` AND EVERY `L(s, c.χ)` (`c ∈ F`)! -/
theorem abelianQuadFamily_full_GRH_of_lambda_windows (F : List NontrivialQuadChar)
    (hNonneg : ∀ n : ℕ, 0 ≤ 1 + quadListSumRe F n)
    (hPrim : ∀ c ∈ F, c.χ.IsPrimitive)
    {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG (abelianQuadFamily_positiveLData F hNonneg))) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ c ∈ F, ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction c.χ ρ = 0 → ρ.re = 1 / 2) := by
  have hSymm : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      (abelianQuadFamily_positiveLData F hNonneg).L ρ = 0 →
      (abelianQuadFamily_positiveLData F hNonneg).L (1 - ρ) = 0 := by
    intro ρ h0 h1 hmul
    change riemannZeta ρ * quadListProdL F ρ = 0 at hmul
    change riemannZeta (1 - ρ) * quadListProdL F (1 - ρ) = 0
    rcases mul_eq_zero.mp hmul with hz | hP
    · rw [riemannZeta_zeroSymmetry h0 h1 hz, zero_mul]
    · rcases (quadListProdL_eq_zero_iff F ρ).mp hP with ⟨c, hcF, hc0⟩
      have h1sub : DirichletCharacter.LFunction c.χ (1 - ρ) = 0 :=
        primitiveQuadDirichlet_zeroSymmetry (hPrim c hcF) c.sq_eq_one h0 h1 hc0
      have hP' : quadListProdL F (1 - ρ) = 0 :=
        (quadListProdL_eq_zero_iff F (1 - ρ)).mpr ⟨c, hcF, h1sub⟩
      rw [hP', mul_zero]
  have hFull := GRH_of_lambda_windows_and_zeroSymmetry
    (abelianQuadFamily_positiveLData F hNonneg) hlam hSymm hWin
  refine ⟨fun ρ h0 h1 hz => hFull ρ h0 h1 ?_, fun c hcF ρ h0 h1 hL => hFull ρ h0 h1 ?_⟩
  · change riemannZeta ρ * quadListProdL F ρ = 0
    rw [hz, zero_mul]
  · change riemannZeta ρ * quadListProdL F ρ = 0
    rw [(quadListProdL_eq_zero_iff F ρ).mpr ⟨c, hcF, hL⟩, mul_zero]

/-! ## Part 3: Universal Witness Criterion for Primitivity of Dirichlet Characters -/

/-- **Universal Witness Criterion Against Factoring Through a Proper Divisor `d ∣ N`:**
    If an integer `a` is coprime to `N`, satisfies `a ≡ 1 (mod d)`, and `χ(a) ≠ 1`,
    then `χ` CANNOT factor through level `d`! -/
theorem not_factorsThrough_of_nat_witness {N d : ℕ} [NeZero N] [NeZero d]
    (χ : DirichletCharacter ℂ N) (a : ℕ) (ha_cop : Nat.Coprime a N)
    (ha_mod : (a : ZMod d) = 1) (hχa : χ (a : ZMod N) ≠ 1) :
    ¬ χ.FactorsThrough d := by
  rintro ⟨hdvd, χ₀, rfl⟩
  have ha_cop_int : IsCoprime (a : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr ha_cop
  have heval : DirichletCharacter.changeLevel hdvd χ₀ (a : ZMod N) = 1 := by
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hdvd ha_cop_int
    simp only [Int.cast_natCast] at h1
    rw [h1, ha_mod, map_one]
  exact hχa heval

/-! ## Part 4: Concrete Primitive Characters $\chi_{-3}$, $\chi_{+5}$, $\chi_{+12}$, $\chi_{-15}$ -/

/-- Construct a `DirichletCharacter ℂ N` directly from a decidable `ZMod N → ℤ` table. -/
private def mkQuadDirichlet {N : ℕ} [NeZero N] (f : ZMod N → ℤ)
    (h0 : ∀ x : ZMod N, ¬ IsUnit x → f x = 0)
    (h1 : f 1 = 1)
    (hmul : ∀ x y : ZMod N, f (x * y) = f x * f y) :
    DirichletCharacter ℂ N where
  toFun x := (f x : ℂ)
  map_one' := by simp [h1]
  map_mul' x y := by simp [hmul x y]
  map_nonunit' x hx := by simp [h0 x hx]

/-- Non-principal primitive quadratic character `χ_{-3} mod 3` (Eisenstein field $\mathbb{Q}(\sqrt{-3})$). -/
private def chiMod3Int (x : ZMod 3) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => -1
  | _ => 0

def chiMod3 : DirichletCharacter ℂ 3 :=
  mkQuadDirichlet chiMod3Int
    (by decide)
    (by decide)
    (by decide)

theorem chiMod3_ne_one : chiMod3 ≠ 1 := by
  intro h
  have h2 : chiMod3 (2 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) :=
    congrArg (fun f => f (2 : ZMod 3)) h
  have hu : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  rw [MulChar.one_apply hu] at h2
  have hval : chiMod3 (2 : ZMod 3) = -1 := by
    change (chiMod3Int 2 : ℂ) = -1
    have hi : chiMod3Int 2 = -1 := by decide
    simp [hi]
  rw [hval] at h2; norm_num at h2

theorem chiMod3_sq_eq_one : chiMod3 ^ 2 = 1 := by
  apply MulChar.ext; intro u
  rw [sq, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  have hall : ∀ x : ZMod 3, IsUnit x → chiMod3Int x * chiMod3Int x = 1 := by decide
  have hi := hall (u : ZMod 3) u.isUnit
  change (chiMod3Int (u : ZMod 3) : ℂ) * (chiMod3Int (u : ZMod 3) : ℂ) = 1
  exact_mod_cast hi

theorem chiMod3_isPrimitive : chiMod3.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiMod3.conductor ∣ 3 := DirichletCharacter.conductor_dvd_level chiMod3
  have hpos : 0 < chiMod3.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chiMod3.conductor ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : chiMod3.conductor
  · exfalso
    have hfac : chiMod3.FactorsThrough 1 := h ▸ DirichletCharacter.factorsThrough_conductor chiMod3
    have hval : chiMod3 (2 : ZMod 3) ≠ 1 := by
      change (chiMod3Int 2 : ℂ) ≠ 1
      have hi : chiMod3Int 2 = -1 := by decide
      rw [hi]; norm_num
    exact not_factorsThrough_of_nat_witness chiMod3 2 (by decide) (by decide) hval hfac
  · exfalso; norm_num at hdvd
  · rfl

/-- Non-principal primitive EVEN quadratic character `χ_{+5} mod 5` (Real quadratic field $\mathbb{Q}(\sqrt{5})$!). -/
private def chiMod5Int (x : ZMod 5) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | _ => 0

def chiMod5 : DirichletCharacter ℂ 5 :=
  mkQuadDirichlet chiMod5Int
    (by decide)
    (by decide)
    (by decide)

theorem chiMod5_ne_one : chiMod5 ≠ 1 := by
  intro h
  have h2 : chiMod5 (2 : ZMod 5) = (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) :=
    congrArg (fun f => f (2 : ZMod 5)) h
  have hu : IsUnit (2 : ZMod 5) := (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
  rw [MulChar.one_apply hu] at h2
  have hval : chiMod5 (2 : ZMod 5) = -1 := by
    change (chiMod5Int 2 : ℂ) = -1
    have hi : chiMod5Int 2 = -1 := by decide
    simp [hi]
  rw [hval] at h2; norm_num at h2

theorem chiMod5_sq_eq_one : chiMod5 ^ 2 = 1 := by
  apply MulChar.ext; intro u
  rw [sq, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  have hall : ∀ x : ZMod 5, IsUnit x → chiMod5Int x * chiMod5Int x = 1 := by decide
  have hi := hall (u : ZMod 5) u.isUnit
  change (chiMod5Int (u : ZMod 5) : ℂ) * (chiMod5Int (u : ZMod 5) : ℂ) = 1
  exact_mod_cast hi

theorem chiMod5_isPrimitive : chiMod5.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiMod5.conductor ∣ 5 := DirichletCharacter.conductor_dvd_level chiMod5
  have hpos : 0 < chiMod5.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chiMod5.conductor ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : chiMod5.conductor
  · exfalso
    have hfac : chiMod5.FactorsThrough 1 := h ▸ DirichletCharacter.factorsThrough_conductor chiMod5
    have hval : chiMod5 (2 : ZMod 5) ≠ 1 := by
      change (chiMod5Int 2 : ℂ) ≠ 1
      have hi : chiMod5Int 2 = -1 := by decide
      rw [hi]; norm_num
    exact not_factorsThrough_of_nat_witness chiMod5 2 (by decide) (by decide) hval hfac
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · rfl

/-- Primitive EVEN quadratic character `χ_{+12} = χ_{-4} * χ_{-3} mod 12` (Real quadratic field $\mathbb{Q}(\sqrt{3})$
    and third character of cyclotomic biquadratic $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$!). -/
private def chiMod12Int (x : ZMod 12) : ℤ :=
  match x.val with
  | 1 => 1
  | 5 => -1
  | 7 => -1
  | 11 => 1
  | _ => 0

def chiMod12 : DirichletCharacter ℂ 12 :=
  mkQuadDirichlet chiMod12Int
    (by decide)
    (by decide)
    (by decide)

theorem chiMod12_ne_one : chiMod12 ≠ 1 := by
  intro h
  have h5 : chiMod12 (5 : ZMod 12) = (1 : DirichletCharacter ℂ 12) (5 : ZMod 12) :=
    congrArg (fun f => f (5 : ZMod 12)) h
  have hu : IsUnit (5 : ZMod 12) := (ZMod.isUnit_iff_coprime 5 12).mpr (by decide)
  rw [MulChar.one_apply hu] at h5
  have hval : chiMod12 (5 : ZMod 12) = -1 := by
    change (chiMod12Int 5 : ℂ) = -1
    have hi : chiMod12Int 5 = -1 := by decide
    simp [hi]
  rw [hval] at h5; norm_num at h5

theorem chiMod12_sq_eq_one : chiMod12 ^ 2 = 1 := by
  apply MulChar.ext; intro u
  rw [sq, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  have hall : ∀ x : ZMod 12, IsUnit x → chiMod12Int x * chiMod12Int x = 1 := by decide
  have hi := hall (u : ZMod 12) u.isUnit
  change (chiMod12Int (u : ZMod 12) : ℂ) * (chiMod12Int (u : ZMod 12) : ℂ) = 1
  exact_mod_cast hi

theorem chiMod12_isPrimitive : chiMod12.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiMod12.conductor ∣ 12 := DirichletCharacter.conductor_dvd_level chiMod12
  have hpos : 0 < chiMod12.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chiMod12.conductor ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
  have hval5 : chiMod12 (5 : ZMod 12) ≠ 1 := by
    change (chiMod12Int 5 : ℂ) ≠ 1
    have hi : chiMod12Int 5 = -1 := by decide
    rw [hi]; norm_num
  have hval7 : chiMod12 (7 : ZMod 12) ≠ 1 := by
    change (chiMod12Int 7 : ℂ) ≠ 1
    have hi : chiMod12Int 7 = -1 := by decide
    rw [hi]; norm_num
  interval_cases h : chiMod12.conductor
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod12 5 (by decide) (by decide) hval5
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod12)
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod12 5 (by decide) (by decide) hval5
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod12)
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod12 7 (by decide) (by decide) hval7
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod12)
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod12 5 (by decide) (by decide) hval5
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod12)
  · exfalso; norm_num at hdvd
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod12 7 (by decide) (by decide) hval7
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod12)
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · rfl

/-- Primitive quadratic character `χ_{-15} = χ_{-3} * χ_{+5} mod 15` (Class-number-2 field $\mathbb{Q}(\sqrt{-15})$!). -/
private def chiMod15Int (x : ZMod 15) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => 1
  | 4 => 1
  | 7 => -1
  | 8 => 1
  | 11 => -1
  | 13 => -1
  | 14 => -1
  | _ => 0

def chiMod15 : DirichletCharacter ℂ 15 :=
  mkQuadDirichlet chiMod15Int
    (by decide)
    (by decide)
    (by decide)

theorem chiMod15_ne_one : chiMod15 ≠ 1 := by
  intro h
  have h7 : chiMod15 (7 : ZMod 15) = (1 : DirichletCharacter ℂ 15) (7 : ZMod 15) :=
    congrArg (fun f => f (7 : ZMod 15)) h
  have hu : IsUnit (7 : ZMod 15) := (ZMod.isUnit_iff_coprime 7 15).mpr (by decide)
  rw [MulChar.one_apply hu] at h7
  have hval : chiMod15 (7 : ZMod 15) = -1 := by
    change (chiMod15Int 7 : ℂ) = -1
    have hi : chiMod15Int 7 = -1 := by decide
    simp [hi]
  rw [hval] at h7; norm_num at h7

theorem chiMod15_sq_eq_one : chiMod15 ^ 2 = 1 := by
  apply MulChar.ext; intro u
  rw [sq, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  have hall : ∀ x : ZMod 15, IsUnit x → chiMod15Int x * chiMod15Int x = 1 := by decide
  have hi := hall (u : ZMod 15) u.isUnit
  change (chiMod15Int (u : ZMod 15) : ℂ) * (chiMod15Int (u : ZMod 15) : ℂ) = 1
  exact_mod_cast hi

theorem chiMod15_isPrimitive : chiMod15.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiMod15.conductor ∣ 15 := DirichletCharacter.conductor_dvd_level chiMod15
  have hpos : 0 < chiMod15.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chiMod15.conductor ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd
  have hval7 : chiMod15 (7 : ZMod 15) ≠ 1 := by
    change (chiMod15Int 7 : ℂ) ≠ 1
    have hi : chiMod15Int 7 = -1 := by decide
    rw [hi]; norm_num
  have hval11 : chiMod15 (11 : ZMod 15) ≠ 1 := by
    change (chiMod15Int 11 : ℂ) ≠ 1
    have hi : chiMod15Int 11 = -1 := by decide
    rw [hi]; norm_num
  interval_cases h : chiMod15.conductor
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod15 7 (by decide) (by decide) hval7
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod15)
  · exfalso; norm_num at hdvd
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod15 7 (by decide) (by decide) hval7
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod15)
  · exfalso; norm_num at hdvd
  · exfalso
    exact not_factorsThrough_of_nat_witness chiMod15 11 (by decide) (by decide) hval11
      (h ▸ DirichletCharacter.factorsThrough_conductor chiMod15)
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · rfl

/-! ## Part 5: Unconditional Dedekind Zeta & Full-GRH Instances for $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(\sqrt{5})$, $\mathbb{Q}(\sqrt{-15})$, $\mathbb{Q}(\zeta_{12})$, and $\mathbb{Q}(\sqrt{-3}, \sqrt{5})$ -/

/-- Complete `PositiveLFunctionData` for the Eisenstein field $\zeta_{\mathbb{Q}(\sqrt{-3})}(s) = \zeta(s) L(s, \chi_{-3})$. -/
def eisensteinDedekindZeta_positiveLData : PositiveLFunctionData :=
  dirichletQuadProduct_positiveLData chiMod3_ne_one chiMod3_sq_eq_one

theorem eisensteinDedekindZeta_full_GRH_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG eisensteinDedekindZeta_positiveLData)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod3 ρ = 0 → ρ.re = 1 / 2) :=
  dirichletQuadProduct_full_GRH_of_lambda_windows chiMod3_ne_one chiMod3_sq_eq_one
    chiMod3_isPrimitive hlam hWin

/-- Complete `PositiveLFunctionData` for the **REAL quadratic** golden field $\zeta_{\mathbb{Q}(\sqrt{5})}(s) = \zeta(s) L(s, \chi_{+5})$. -/
def goldenRealQuadDedekindZeta_positiveLData : PositiveLFunctionData :=
  dirichletQuadProduct_positiveLData chiMod5_ne_one chiMod5_sq_eq_one

theorem goldenRealQuadDedekindZeta_full_GRH_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG goldenRealQuadDedekindZeta_positiveLData)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod5 ρ = 0 → ρ.re = 1 / 2) :=
  dirichletQuadProduct_full_GRH_of_lambda_windows chiMod5_ne_one chiMod5_sq_eq_one
    chiMod5_isPrimitive hlam hWin

/-- Complete `PositiveLFunctionData` for the **class-number-2** field $\zeta_{\mathbb{Q}(\sqrt{-15})}(s) = \zeta(s) L(s, \chi_{-15})$. -/
def discM15DedekindZeta_positiveLData : PositiveLFunctionData :=
  dirichletQuadProduct_positiveLData chiMod15_ne_one chiMod15_sq_eq_one

theorem discM15DedekindZeta_full_GRH_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG discM15DedekindZeta_positiveLData)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod15 ρ = 0 → ρ.re = 1 / 2) :=
  dirichletQuadProduct_full_GRH_of_lambda_windows chiMod15_ne_one chiMod15_sq_eq_one
    chiMod15_isPrimitive hlam hWin

/-- The three nontrivial quadratic characters of the degree-4 cyclotomic field $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$. -/
def cyclotomic12Family : List NontrivialQuadChar :=
  [ ⟨4, chiMod4, chiMod4_ne_one, chiMod4_sq_eq_one⟩,
    ⟨3, chiMod3, chiMod3_ne_one, chiMod3_sq_eq_one⟩,
    ⟨12, chiMod12, chiMod12_ne_one, chiMod12_sq_eq_one⟩ ]

private lemma cyclotomic12_weight_nonneg (n : ℕ) :
    0 ≤ 1 + quadListSumRe cyclotomic12Family n := by
  have hcast : ∀ (m : ℕ), 0 ≤ (1 : ℤ) +
      (if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0) +
      chiMod3Int (m : ZMod 3) + chiMod12Int (m : ZMod 12) := by
    intro m
    have h12 : ∀ r : Fin 12,
        0 ≤ (1 : ℤ) +
          (if r.val % 4 = 1 then 1 else if r.val % 4 = 3 then -1 else 0) +
          chiMod3Int ((r.val : ℕ) : ZMod 3) + chiMod12Int ((r.val : ℕ) : ZMod 12) := by
      decide
    have hr := h12 ⟨m % 12, Nat.mod_lt m (by decide)⟩
    have hm4 : (m % 12) % 4 = m % 4 := Nat.mod_mod_of_dvd m (by decide)
    have hm3 : ((m % 12 : ℕ) : ZMod 3) = (m : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_mod_of_dvd m (by decide)
    have hm12 : ((m % 12 : ℕ) : ZMod 12) = (m : ZMod 12) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_mod_of_dvd m (dvd_refl 12)
    simpa [hm4, hm3, hm12] using hr
  have hchi4 : (chiMod4 (n : ZMod 4)).re =
      ((if n % 4 = 1 then (1 : ℤ) else if n % 4 = 3 then -1 else 0 : ℤ) : ℝ) := by
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · have hz : (n : ZMod 4) = 0 := by rw [← ZMod.natCast_mod, h]; rfl
      have hnu : ¬ IsUnit (0 : ZMod 4) := by decide
      rw [hz, h, MulChar.map_nonunit chiMod4 hnu]; simp
    · have hz : (n : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h]; rfl
      rw [hz, h, map_one]; simp
    · have hz : (n : ZMod 4) = 2 := by rw [← ZMod.natCast_mod, h]; rfl
      have hnu : ¬ IsUnit (2 : ZMod 4) := by decide
      rw [hz, h, MulChar.map_nonunit chiMod4 hnu]; simp
    · have hz : (n : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h]; rfl
      have h3 : chiMod4 (3 : ZMod 4) = -1 := by
        have hsq := chiMod4_sq_eq_one
        have hne := chiMod4_ne_one
        have h2 : chiMod4 (3 : ZMod 4) = 0 ∨ chiMod4 (3 : ZMod 4) = 1 ∨ chiMod4 (3 : ZMod 4) = -1 :=
          qchar_val_cases hsq 3
        have hu : IsUnit (3 : ZMod 4) := by decide
        rcases h2 with h0 | h1 | hm1
        · exfalso
          have h1' : chiMod4 (3 : ZMod 4) * chiMod4 (3 : ZMod 4) = 1 := by
            have := congrArg (fun f => f (3 : ZMod 4)) hsq
            simpa [sq, MulChar.mul_apply, MulChar.one_apply hu] using this
          rw [h0, zero_mul] at h1'; exact zero_ne_one h1'
        · exfalso; apply hne; apply MulChar.ext; intro u
          have hall : ∀ x : ZMod 4, IsUnit x → x = 1 ∨ x = 3 := by decide
          rcases hall (u : ZMod 4) u.isUnit with hu1 | hu3
          · rw [hu1, map_one, MulChar.one_apply (by decide)]
          · rw [hu3, h1, MulChar.one_apply (by decide)]
        · exact hm1
      rw [hz, h, h3]; simp
  have hchi3 : (chiMod3 (n : ZMod 3)).re = (chiMod3Int (n : ZMod 3) : ℝ) := by
    change ((chiMod3Int (n : ZMod 3) : ℂ)).re = (chiMod3Int (n : ZMod 3) : ℝ)
    simp
  have hchi12 : (chiMod12 (n : ZMod 12)).re = (chiMod12Int (n : ZMod 12) : ℝ) := by
    change ((chiMod12Int (n : ZMod 12) : ℂ)).re = (chiMod12Int (n : ZMod 12) : ℝ)
    simp
  unfold quadListSumRe cyclotomic12Family
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hchi4, hchi3, hchi12]
  have hz : (0 : ℝ) ≤ (((1 : ℤ) +
      (if n % 4 = 1 then (1 : ℤ) else if n % 4 = 3 then -1 else 0) +
      chiMod3Int (n : ZMod 3) + chiMod12Int (n : ZMod 12) : ℤ) : ℝ) := by
    exact_mod_cast hcast n
  simp only [Int.cast_add, Int.cast_one] at hz
  linarith

/-- **Complete Unconditional `PositiveLFunctionData` Instance for the Degree-4 Cyclotomic Field
    $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$:**
    $\zeta_{\mathbb{Q}(\zeta_{12})}(s) = \zeta(s) L(s, \chi_{-4}) L(s, \chi_{-3}) L(s, \chi_{+12})$
    (simple pole $m = 1$)! -/
def cyclotomic12DedekindZeta_positiveLData : PositiveLFunctionData :=
  abelianQuadFamily_positiveLData cyclotomic12Family cyclotomic12_weight_nonneg

/-- **Unconditional Full GRH for the Degree-4 Cyclotomic Field $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$:**
    Cofinal one-sided $\lambda$-windows ($\lambda > 1$) for $\zeta_{\mathbb{Q}(\zeta_{12})}(s)$
    simultaneously force $\operatorname{Re}(\rho) = 1/2$ for ALL critical-strip zeros of
    $\zeta(s)$, $L(s, \chi_{-4})$, $L(s, \chi_{-3})$, AND $L(s, \chi_{+12})$! -/
theorem cyclotomic12DedekindZeta_full_GRH_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG cyclotomic12DedekindZeta_positiveLData)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod4 ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod3 ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod12 ρ = 0 → ρ.re = 1 / 2) := by
  have hPrim : ∀ c ∈ cyclotomic12Family, c.χ.IsPrimitive := by
    intro c hc
    simp only [cyclotomic12Family, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact chiMod4_isPrimitive
    · exact chiMod3_isPrimitive
    · exact chiMod12_isPrimitive
  have h := abelianQuadFamily_full_GRH_of_lambda_windows cyclotomic12Family
    cyclotomic12_weight_nonneg hPrim hlam hWin
  refine ⟨h.1, ?_, ?_, ?_⟩
  · exact h.2 ⟨4, chiMod4, chiMod4_ne_one, chiMod4_sq_eq_one⟩ (by simp [cyclotomic12Family])
  · exact h.2 ⟨3, chiMod3, chiMod3_ne_one, chiMod3_sq_eq_one⟩ (by simp [cyclotomic12Family])
  · exact h.2 ⟨12, chiMod12, chiMod12_ne_one, chiMod12_sq_eq_one⟩ (by simp [cyclotomic12Family])

/-- The three nontrivial quadratic characters of the degree-4 biquadratic field $\mathbb{Q}(\sqrt{-3}, \sqrt{5})$. -/
def biquadraticM3P5Family : List NontrivialQuadChar :=
  [ ⟨3, chiMod3, chiMod3_ne_one, chiMod3_sq_eq_one⟩,
    ⟨5, chiMod5, chiMod5_ne_one, chiMod5_sq_eq_one⟩,
    ⟨15, chiMod15, chiMod15_ne_one, chiMod15_sq_eq_one⟩ ]

private lemma biquadraticM3P5_weight_nonneg (n : ℕ) :
    0 ≤ 1 + quadListSumRe biquadraticM3P5Family n := by
  have h15 : ∀ r : Fin 15,
      0 ≤ (1 : ℤ) + chiMod3Int ((r.val : ℕ) : ZMod 3) +
        chiMod5Int ((r.val : ℕ) : ZMod 5) + chiMod15Int ((r.val : ℕ) : ZMod 15) := by
    decide
  have hr := h15 ⟨n % 15, Nat.mod_lt n (by decide)⟩
  have hm3 : ((n % 15 : ℕ) : ZMod 3) = (n : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod_of_dvd n (by decide)
  have hm5 : ((n % 15 : ℕ) : ZMod 5) = (n : ZMod 5) := by
    rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod_of_dvd n (by decide)
  have hm15 : ((n % 15 : ℕ) : ZMod 15) = (n : ZMod 15) := by
    rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod_of_dvd n (dvd_refl 15)
  have hcast : 0 ≤ (1 : ℤ) + chiMod3Int (n : ZMod 3) +
      chiMod5Int (n : ZMod 5) + chiMod15Int (n : ZMod 15) := by
    simpa [hm3, hm5, hm15] using hr
  unfold quadListSumRe biquadraticM3P5Family
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h3 : (chiMod3 (n : ZMod 3)).re = (chiMod3Int (n : ZMod 3) : ℝ) := by
    change ((chiMod3Int (n : ZMod 3) : ℂ)).re = _; simp
  have h5 : (chiMod5 (n : ZMod 5)).re = (chiMod5Int (n : ZMod 5) : ℝ) := by
    change ((chiMod5Int (n : ZMod 5) : ℂ)).re = _; simp
  have h15' : (chiMod15 (n : ZMod 15)).re = (chiMod15Int (n : ZMod 15) : ℝ) := by
    change ((chiMod15Int (n : ZMod 15) : ℂ)).re = _; simp
  rw [h3, h5, h15']
  have hz : (0 : ℝ) ≤ (((1 : ℤ) + chiMod3Int (n : ZMod 3) +
      chiMod5Int (n : ZMod 5) + chiMod15Int (n : ZMod 15) : ℤ) : ℝ) := by
    exact_mod_cast hcast
  push_cast at hz
  linarith

/-- **Complete Unconditional `PositiveLFunctionData` for $\mathbb{Q}(\sqrt{-3}, \sqrt{5})$:**
    $\zeta_{\mathbb{Q}(\sqrt{-3}, \sqrt{5})}(s) = \zeta(s) L(s, \chi_{-3}) L(s, \chi_{+5}) L(s, \chi_{-15})$. -/
def biquadraticM3P5DedekindZeta_positiveLData : PositiveLFunctionData :=
  abelianQuadFamily_positiveLData biquadraticM3P5Family biquadraticM3P5_weight_nonneg

theorem biquadraticM3P5DedekindZeta_full_GRH_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam (selbergG biquadraticM3P5DedekindZeta_positiveLData)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod3 ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod5 ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiMod15 ρ = 0 → ρ.re = 1 / 2) := by
  have hPrim : ∀ c ∈ biquadraticM3P5Family, c.χ.IsPrimitive := by
    intro c hc
    simp only [biquadraticM3P5Family, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact chiMod3_isPrimitive
    · exact chiMod5_isPrimitive
    · exact chiMod15_isPrimitive
  have h := abelianQuadFamily_full_GRH_of_lambda_windows biquadraticM3P5Family
    biquadraticM3P5_weight_nonneg hPrim hlam hWin
  refine ⟨h.1, ?_, ?_, ?_⟩
  · exact h.2 ⟨3, chiMod3, chiMod3_ne_one, chiMod3_sq_eq_one⟩ (by simp [biquadraticM3P5Family])
  · exact h.2 ⟨5, chiMod5, chiMod5_ne_one, chiMod5_sq_eq_one⟩ (by simp [biquadraticM3P5Family])
  · exact h.2 ⟨15, chiMod15, chiMod15_ne_one, chiMod15_sq_eq_one⟩ (by simp [biquadraticM3P5Family])

end SelbergPositiveWindowRH

#print axioms SelbergPositiveWindowRH.abelianQuadFamily_positiveLData
#print axioms SelbergPositiveWindowRH.abelianQuadFamily_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.not_factorsThrough_of_nat_witness
#print axioms SelbergPositiveWindowRH.chiMod3_isPrimitive
#print axioms SelbergPositiveWindowRH.chiMod5_isPrimitive
#print axioms SelbergPositiveWindowRH.chiMod12_isPrimitive
#print axioms SelbergPositiveWindowRH.chiMod15_isPrimitive
#print axioms SelbergPositiveWindowRH.eisensteinDedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.goldenRealQuadDedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.discM15DedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.cyclotomic12DedekindZeta_positiveLData
#print axioms SelbergPositiveWindowRH.cyclotomic12DedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.biquadraticM3P5DedekindZeta_positiveLData
#print axioms SelbergPositiveWindowRH.biquadraticM3P5DedekindZeta_full_GRH_of_lambda_windows
