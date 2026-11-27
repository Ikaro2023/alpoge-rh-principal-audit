import Mathlib

/-!
# Spin-Off 3B: Sub-Polynomial Landau Windows — Attained-Supremum Almost-Periodic Theorem, Gaussian $\beta = 1/2$ Localization Dichotomy, Two-Mode Spectral Obstruction, and Superoscillation Counterexample (`SubPolynomialWindowRH.lean`)

Standalone, pure-Mathlib, 5-checker-verifiable Lean 4.33.1 formalization of the rigorous theorems
and sharp obstructions discovered in the 3-AI investigation of sub-polynomial Landau windows
`[Y, Y exp(W(log Y))]` (`CODEX_SUBPOLY_WINDOWS_ANALYSIS.md`):

## Main Theorems Proved (Zero `sorry`, Only `[propext, Classical.choice, Quot.sound]`)

1. **Part 1 — Attained-Supremum Almost-Periodic Positive-Spike Theorem (Down to Constant Log-Width):**
   - `trigPoly_almost_periodic`: Elementary finite-image pigeonhole proof (zero compact-torus
     library needed!) that EVERY finite trigonometric polynomial `P(u) = ∑ c_j exp(i γ_j u)` has
     syndetic (relatively dense) `ε`-almost periods across all `U ≥ 0`.
   - `bohr_almost_periodic_of_uniform_approx`: Uniform limits of Bohr almost-periodic functions
     remain uniformly Bohr almost-periodic.
   - `trigSeries_almost_periodic`: Uniform approximation transfers syndetic Bohr almost-periodicity
     to EVERY absolutely summable boundary series `F(u) = Re(∑' j, c_j exp(i γ_j u))`.
   - `bohr_positive_syndetic`: Any Bohr almost-periodic function `F` attaining `F(t₀) > 0` at a
     single point `t₀` satisfies `∃ L > 0, η > 0, ∀ U ≥ max 0 t₀, ∃ u ∈ [U, U + L], F u ≥ η`!
   - `attained_supremum_contradicts_subpoly_windows`: If `exp(-B u) g(u) - F(u) → 0` with `B > θ`
     and `F` Bohr almost-periodic with `F(t₀) > 0`, then `g(u) ≤ C exp(θ u)` CANNOT hold on any
     cofinal sequence of windows `[U, U + W(U)]` with eventually `W(U) ≥ L` (in particular, NO
     growing log-width `W(U) → ∞`, covering ALL `c U^β` for `β > 0`, `c log U`, and sufficiently
     large constant multiplicative windows `[Y, e^L Y]`).

2. **Part 2 — Gaussian Localization Barrier (`β = 1/2`) & Two-Mode Spectral Obstruction:**
   - `gaussian_mills_tail_le`: Exact elementary one-sided Gaussian Mills-ratio upper bound
     `∫_{t > h} exp(-t² / (2 v)) dt ≤ (v / h) exp(-h² / (2 v))` for `h > 0, v > 0`.
   - `gaussian_beta_half_dichotomy`: For `W(U) = c U^β` (`c > 0`), the variance ceiling
     `(W(U))² / U → +∞` if and only if `1 / 2 < β`.
   - `gaussian_two_mode_obstruction`: Under the explicit variance hypothesis `v(U) = o(U)` (which
     follows whenever spatial tail suppression `v(U) = o(W(U)² / U)` holds alongside `W(U) = o(U)`),
     for any `b₁ > b₀` and fixed `Δγ`, `(b₁ - b₀) U + (v(U) / 2) * (b₁² - b₀² - Δγ²) → +∞`.

3. **Part 3 — Short-Window Counterexample & Exact Superoscillation Remainder for `W(U) = o(U)`:**
   - `short_constant_window_counterexample`: `g(u) = exp(b u) cos(γ u)` satisfies `g(u) ≤ 0` on
     cofinal intervals `[U_k, U_k + L]` for every `0 < L < π / γ`.
   - `superoscillation_exact_remainder`: Exact finite binomial identity
     `1 - z^N ∑_{j=0}^M C(N+j-1, j) (1 - z)^j = (1 - z)^(M+1) ∑_{k=0}^{N-1} C(M+k, k) z^k`
     for all `N ≥ 1`, `M : ℕ`, `z : ℂ`!
   - `superoscillation_arc_bound`: For every `N ≥ 1` and every `z : ℂ` with `‖z‖ = 1` and `‖1 - z‖ ≤ 1/2`,
     `P_N(z) := z^N ∑_{j=0}^{5N} C(N+j-1, j) (1 - z)^j` satisfies
     `‖P_N(z) - 1‖ ≤ (1 / 4) * (729 / 1024)^N < 1 / 2`, hence `Re(P_N(z)) > 1 / 2`!
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace AlpogeSubPolyWindows

/-! ## Part 1: Attained-Supremum Bohr Almost-Periodic Positive-Spike Theorem -/

/-- One-sided ceiling on cofinal windows of width `W(U)`. -/
def SubpolyOneSidedWindows (W : ℝ → ℝ) (θ C : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∀ u ∈ Set.Icc U (U + W U), g u ≤ C * Real.exp (θ * u)

/-- Uniform Bohr almost-periodicity on `ℝ` (with syndetic non-negative almost periods). -/
def IsBohrAlmostPeriodic (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ U : ℝ, 0 ≤ U →
    ∃ p ∈ Set.Icc U (U + L), ∀ u : ℝ, |F (u + p) - F u| < ε

/-- Elementary arc bound: `‖cexp(I * x) - 1‖ ≤ |x|` for every `x : ℝ`. -/
lemma norm_exp_I_sub_one_le (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    have hexp : Complex.exp (Complex.I * (x : ℂ)) =
        Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have hre : (Complex.exp (Complex.I * (x : ℂ)) - 1).re = Real.cos x - 1 := by
      rw [hexp]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.exp (Complex.I * (x : ℂ)) - 1).im = Real.sin x := by
      rw [hexp]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    have hnormsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = (Real.cos x - 1) ^ 2 + (Real.sin x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
    have htrig : (Real.cos x - 1) ^ 2 + (Real.sin x) ^ 2 = 4 * (Real.sin (x / 2)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq x
      have hcos : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
        have h2 := Real.cos_two_mul (x / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h2
        linarith
      nlinarith
    rw [hnormsq, htrig, sq_abs]
    have hsin : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
      have h1 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
      have h2 := sq_le_sq.mpr h1
      simpa using h2
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1), abs_nonneg x]

/-- Elementary integer-shift arc bound: `‖cexp(I * (γ * p)) - 1‖ ≤ 2 π * |fract(γ*p/(2π)) - fract(0)|`
    or directly: if `|fract(γ k / (2π)) - fract(γ m / (2π))| ≤ δ`, then `‖cexp(I * γ * (k - m)) - 1‖ ≤ 2 π δ`. -/
lemma norm_exp_I_mul_sub_le_of_fract {γ : ℝ} {k m : ℕ} {δ : ℝ}
    (hfrac : |Int.fract (γ * (k : ℝ) / (2 * Real.pi)) - Int.fract (γ * (m : ℝ) / (2 * Real.pi))| ≤ δ) :
    ‖Complex.exp (Complex.I * ((γ * ((k : ℝ) - (m : ℝ)) : ℝ) : ℂ)) - 1‖ ≤ 2 * Real.pi * δ := by
  set fk := Int.fract (γ * (k : ℝ) / (2 * Real.pi))
  set fm := Int.fract (γ * (m : ℝ) / (2 * Real.pi))
  set q : ℤ := ⌊γ * (k : ℝ) / (2 * Real.pi)⌋ - ⌊γ * (m : ℝ) / (2 * Real.pi)⌋
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiff : γ * ((k : ℝ) - (m : ℝ)) = 2 * Real.pi * (fk - fm) + (q : ℝ) * (2 * Real.pi) := by
    dsimp [fk, fm, q]
    rw [Int.fract, Int.fract]
    push_cast
    field_simp [hpi]
    ring
  have hexp_eq : Complex.exp (Complex.I * ((γ * ((k : ℝ) - (m : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (fk - fm) : ℝ) : ℂ)) := by
    rw [hdiff, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, mul_one]
  rw [hexp_eq]
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * (fk - fm) : ℝ) : ℂ)) - 1‖
      ≤ |2 * Real.pi * (fk - fm)| := norm_exp_I_sub_one_le _
    _ = 2 * Real.pi * |fk - fm| := by rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- **Elementary Finite-Image Bohr Almost-Periodicity of Finite Trigonometric Polynomials:**
    Zero compact-torus topology needed — pure finite-set image pigeonhole over `S → Fin M`! -/
theorem trigPoly_almost_periodic {ι : Type*} (S : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) :
    IsBohrAlmostPeriodic (fun u => (∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))).re) := by
  classical
  intro ε hε
  let W : ℝ := ∑ j ∈ S, ‖c j‖
  have hW_nn : 0 ≤ W := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  -- Choose M : ℕ so large that (2 π / M) * W < ε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi * (W + 1) / ε)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, Nat.cast_zero] at hM
    have : 0 < 2 * Real.pi * (W + 1) / ε := by positivity
    linarith
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  -- Box map φ : ℕ → (S → Fin M)
  let φ : ℕ → (S → Fin M) := fun n j =>
    ⟨Nat.floor ((M : ℝ) * Int.fract (γ j.1 * (n : ℝ) / (2 * Real.pi))), by
      have hlt : (M : ℝ) * Int.fract (γ j.1 * (n : ℝ) / (2 * Real.pi)) < (M : ℝ) := by
        have hf := Int.fract_lt_one (γ j.1 * (n : ℝ) / (2 * Real.pi))
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hMR.le (Int.fract_nonneg _))).mpr hlt⟩
  -- Visited boxes form a finite subset of the finite type (S → Fin M)
  let Im : Finset (S → Fin M) := Finset.univ.filter (fun b => ∃ n : ℕ, φ n = b)
  let rep : (S → Fin M) → ℕ := fun b => if h : ∃ n : ℕ, φ n = b then Classical.choose h else 0
  have hrep_eq : ∀ b ∈ Im, φ (rep b) = b := by
    intro b hb
    have hex : ∃ n : ℕ, φ n = b := (Finset.mem_filter.mp hb).2
    dsimp [rep]; rw [dif_pos hex]; exact Classical.choose_spec hex
  let R : ℕ := Im.sup rep
  refine ⟨(R : ℝ) + 1, by positivity, fun U hU => ?_⟩
  let k : ℕ := Nat.ceil U + R
  let b : S → Fin M := φ k
  have hb_mem : b ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, rfl⟩⟩
  let m : ℕ := rep b
  have hm_le_R : m ≤ R := Finset.le_sup (f := rep) hb_mem
  have hφ_eq : φ m = φ k := hrep_eq b hb_mem
  let p : ℝ := (k : ℝ) - (m : ℝ)
  have hp_lo : U ≤ p := by
    dsimp [p, k]
    have h1 : U ≤ (Nat.ceil U : ℝ) := Nat.le_ceil U
    have h2 : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast hm_le_R
    push_cast; linarith
  have hp_hi : p ≤ U + ((R : ℝ) + 1) := by
    dsimp [p, k]
    have h1 : (Nat.ceil U : ℝ) < U + 1 := Nat.ceil_lt_add_one hU
    have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; linarith
  refine ⟨p, ⟨hp_lo, hp_hi⟩, fun u => ?_⟩
  -- Bound |Re(P(u+p)) - Re(P(u))| ≤ ‖P(u+p) - P(u)‖ ≤ ∑ ‖c_j‖ * ‖exp(I γ_j p) - 1‖ ≤ (2π/M) W < ε
  have hre_le : |(∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * (u + p) : ℝ) : ℂ))).re -
      (∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))).re| ≤
      ‖(∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * (u + p) : ℝ) : ℂ))) -
       (∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ)))‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hsub_eq : (∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * (u + p) : ℝ) : ℂ))) -
      (∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))) =
      ∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((γ j * p : ℝ) : ℂ)) - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : Complex.exp (Complex.I * ((γ j * (u + p) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ)) * Complex.exp (Complex.I * ((γ j * p : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hterm_le : ∀ j ∈ S,
      ‖c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((γ j * p : ℝ) : ℂ)) - 1)‖ ≤ ‖c j‖ * (2 * Real.pi * (M : ℝ)⁻¹) := by
    intro j hj
    have hnorm1 : ‖Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hnorm1, mul_one]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    -- Apply norm_exp_I_mul_sub_le_of_fract using φ m = φ k
    have hfl : Nat.floor ((M : ℝ) * Int.fract (γ j * (m : ℝ) / (2 * Real.pi))) =
        Nat.floor ((M : ℝ) * Int.fract (γ j * (k : ℝ) / (2 * Real.pi))) := by
      have := congrFun hφ_eq ⟨j, hj⟩
      exact congrArg Fin.val this
    set q0 : ℕ := Nat.floor ((M : ℝ) * Int.fract (γ j * (m : ℝ) / (2 * Real.pi)))
    have hm1 : (q0 : ℝ) ≤ (M : ℝ) * Int.fract (γ j * (m : ℝ) / (2 * Real.pi)) :=
      Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg _))
    have hm2 : (M : ℝ) * Int.fract (γ j * (m : ℝ) / (2 * Real.pi)) < (q0 : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hk1 : (q0 : ℝ) ≤ (M : ℝ) * Int.fract (γ j * (k : ℝ) / (2 * Real.pi)) := by
      rw [hfl]; exact Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg _))
    have hk2 : (M : ℝ) * Int.fract (γ j * (k : ℝ) / (2 * Real.pi)) < (q0 : ℝ) + 1 := by
      rw [hfl]; exact Nat.lt_floor_add_one _
    have hMabs : (M : ℝ) * |Int.fract (γ j * (k : ℝ) / (2 * Real.pi)) -
        Int.fract (γ j * (m : ℝ) / (2 * Real.pi))| ≤ 1 := by
      rw [← abs_of_pos hMR, ← abs_mul, mul_sub, abs_le]
      constructor <;> linarith
    have hfrac : |Int.fract (γ j * (k : ℝ) / (2 * Real.pi)) -
        Int.fract (γ j * (m : ℝ) / (2 * Real.pi))| ≤ (M : ℝ)⁻¹ := by
      calc |Int.fract (γ j * (k : ℝ) / (2 * Real.pi)) - Int.fract (γ j * (m : ℝ) / (2 * Real.pi))|
          = (M : ℝ)⁻¹ * ((M : ℝ) * |Int.fract (γ j * (k : ℝ) / (2 * Real.pi)) -
              Int.fract (γ j * (m : ℝ) / (2 * Real.pi))|) := by field_simp [hMR.ne']
        _ ≤ (M : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hMabs (inv_nonneg.mpr hMR.le)
        _ = (M : ℝ)⁻¹ := mul_one _
    exact norm_exp_I_mul_sub_le_of_fract hfrac
  have hsum_le : ‖∑ j ∈ S, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((γ j * p : ℝ) : ℂ)) - 1)‖ ≤ W * (2 * Real.pi * (M : ℝ)⁻¹) := by
    calc _ ≤ ∑ j ∈ S, ‖c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((γ j * p : ℝ) : ℂ)) - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ S, ‖c j‖ * (2 * Real.pi * (M : ℝ)⁻¹) := Finset.sum_le_sum hterm_le
      _ = W * (2 * Real.pi * (M : ℝ)⁻¹) := by rw [← Finset.sum_mul]
  have hlt_eps : W * (2 * Real.pi * (M : ℝ)⁻¹) < ε := by
    have h1 : 2 * Real.pi * (W + 1) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    have h2 : W * (2 * Real.pi) < (M : ℝ) * ε := by nlinarith [Real.pi_pos]
    calc W * (2 * Real.pi * (M : ℝ)⁻¹) = (W * (2 * Real.pi)) * (M : ℝ)⁻¹ := by ring
      _ < ((M : ℝ) * ε) * (M : ℝ)⁻¹ := mul_lt_mul_of_pos_right h2 (inv_pos.mpr hMR)
      _ = ε := by field_simp [hMR.ne']
  rw [hsub_eq] at hre_le
  exact lt_of_le_of_lt (hre_le.trans hsum_le) hlt_eps

/-- Uniform approximation transfers Bohr almost-periodicity to any limit function `F`
    (in particular, every absolutely summable boundary series `F(u) = Re(∑' j, c_j e^{i γ_j u})`!). -/
theorem bohr_almost_periodic_of_uniform_approx {F : ℝ → ℝ}
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ P : ℝ → ℝ, IsBohrAlmostPeriodic P ∧ ∀ u : ℝ, |F u - P u| ≤ δ) :
    IsBohrAlmostPeriodic F := by
  intro ε hε
  obtain ⟨P, hP, hFP⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨L, hL, hLspec⟩ := hP (ε / 3) (by positivity)
  refine ⟨L, hL, fun U hU => ?_⟩
  obtain ⟨p, hp, hPp⟩ := hLspec U hU
  refine ⟨p, hp, fun u => ?_⟩
  have h1 := hFP (u + p)
  have h2 := hFP u
  have h3 := hPp u
  have htri : |F (u + p) - F u| ≤ |F (u + p) - P (u + p)| + |P (u + p) - P u| + |P u - F u| := by
    have ha := abs_add_le (F (u + p) - P (u + p)) (P (u + p) - P u)
    have hb := abs_add_le (F (u + p) - P u) (P u - F u)
    have heq1 : (F (u + p) - P (u + p)) + (P (u + p) - P u) = F (u + p) - P u := by ring
    have heq2 : (F (u + p) - P u) + (P u - F u) = F (u + p) - F u := by ring
    rw [heq1] at ha; rw [heq2] at hb; linarith
  rw [abs_sub_comm (P u) (F u)] at htri
  linarith

/-- Every absolutely summable boundary trigonometric series `F(u) = Re(∑' j, c_j exp(I γ_j u))`
    is Bohr almost-periodic! -/
theorem trigSeries_almost_periodic (c : ℕ → ℂ) (γ : ℕ → ℝ) (hsum : Summable (fun j => ‖c j‖)) :
    IsBohrAlmostPeriodic (fun u => (∑' j, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))).re) := by
  apply bohr_almost_periodic_of_uniform_approx
  intro δ hδ
  have htend := hsum.tendsto_atTop_zero
  -- Tail of summable series < δ
  have htail := (hasSum_iff_tendsto_nat_of_nonneg (fun j => norm_nonneg (c j)) (∑' j, ‖c j‖)).mp hsum.hasSum
  have hev : ∀ᶠ N in atTop, (∑' j, ‖c j‖) - ∑ j ∈ Finset.range N, ‖c j‖ < δ := by
    have := htail.eventually (Metric.ball_mem_nhds (∑' j, ‖c j‖) hδ)
    filter_upwards [this] with N hN
    rw [Real.dist_eq, abs_lt] at hN
    linarith
  rcases hev.exists with ⟨N, hN⟩
  refine ⟨fun u => (∑ j ∈ Finset.range N, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))).re,
    trigPoly_almost_periodic (Finset.range N) c γ, fun u => ?_⟩
  have hsumm_u : Summable (fun j => c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))) := by
    refine Summable.of_norm ?_
    refine hsum.congr fun j => ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsub : (∑' j, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))) -
      (∑ j ∈ Finset.range N, c j * Complex.exp (Complex.I * ((γ j * u : ℝ) : ℂ))) =
      ∑' j, c (j + N) * Complex.exp (Complex.I * ((γ (j + N) * u : ℝ) : ℂ)) := by
    have hsplit := hsumm_u.sum_add_tsum_nat_add N
    linear_combination -hsplit
  have htail_norm : ∑' j, ‖c (j + N)‖ = (∑' j, ‖c j‖) - ∑ j ∈ Finset.range N, ‖c j‖ := by
    have hsplit := hsum.sum_add_tsum_nat_add N
    linarith
  rw [← Complex.sub_re, hsub]
  calc |(∑' j, c (j + N) * Complex.exp (Complex.I * ((γ (j + N) * u : ℝ) : ℂ))).re|
      ≤ ‖∑' j, c (j + N) * Complex.exp (Complex.I * ((γ (j + N) * u : ℝ) : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' j, ‖c (j + N) * Complex.exp (Complex.I * ((γ (j + N) * u : ℝ) : ℂ))‖ :=
        norm_tsum_le_tsum_norm (by
          refine ((summable_nat_add_iff N).mpr hsum).congr fun j => ?_
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
    _ = ∑' j, ‖c (j + N)‖ := by
        congr 1; funext j; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = (∑' j, ‖c j‖) - ∑ j ∈ Finset.range N, ‖c j‖ := htail_norm
    _ ≤ δ := hN.le

/-- **Syndetic Positive Spikes from a Single Positive Point:**
    If `F` is Bohr almost-periodic and attains `F(t₀) > 0` at some point `t₀ : ℝ`,
    then there exist `L > 0` and `η = F(t₀) / 2 > 0` such that EVERY interval `[U, U + L]`
    with `U ≥ max 0 (-t₀)` (hence every interval `[U, U + L]` for sufficiently large `U`)
    contains a point `u` with `F(u) ≥ η`! -/
theorem bohr_positive_syndetic {F : ℝ → ℝ} (hF : IsBohrAlmostPeriodic F) {t₀ : ℝ} (ht₀ : 0 < F t₀) :
    ∃ L > 0, ∃ η > 0, ∀ U : ℝ, max 0 t₀ ≤ U → ∃ u ∈ Set.Icc U (U + L), η ≤ F u := by
  obtain ⟨L, hL, hLspec⟩ := hF (F t₀ / 2) (by positivity)
  refine ⟨L, hL, F t₀ / 2, by positivity, fun U hU => ?_⟩
  have hU_sub : 0 ≤ U - t₀ := by linarith [le_max_right (0 : ℝ) t₀]
  obtain ⟨p, ⟨hp1, hp2⟩, hFp⟩ := hLspec (U - t₀) hU_sub
  refine ⟨t₀ + p, ⟨by linarith, by linarith⟩, ?_⟩
  have h1 := (abs_lt.mp (hFp t₀)).1
  linarith

/-- **Theorem 1 (Attained-Supremum Sub-Polynomial — Even Constant Log-Width! — Contradiction):**
    Suppose `g(u)` satisfies `exp(-B * u) * g(u) - F(u) → 0` as `u → ∞` where `F` is Bohr
    almost-periodic and attains a positive value `F(t₀) > 0` (which holds whenever `B = sup Re(ρ)`
    is attained by a non-real zero in an absolutely summable explicit formula!).
    Then for ANY `θ < B` and ANY `C ∈ ℝ`, there exists an explicit threshold width `L > 0`
    such that `g(u) ≤ C * exp(θ * u)` CANNOT hold on any cofinal family of windows `[U, U + W(U)]`
    with eventually `L ≤ W(U)` (in particular, NO growing log-width `W(U) → ∞`, covering ALL
    sub-polynomial windows `c U^β` (`β > 0`), `c log U`, and sufficiently large constant windows!). -/
theorem attained_supremum_contradicts_subpoly_windows {F g W : ℝ → ℝ} {B θ C t₀ : ℝ}
    (hF : IsBohrAlmostPeriodic F) (ht₀ : 0 < F t₀) (hθB : θ < B)
    (hasymp : Tendsto (fun u => Real.exp (-B * u) * g u - F u) atTop (𝓝 0)) :
    ∃ L > 0, (∀ᶠ U in atTop, L ≤ W U) → ¬ SubpolyOneSidedWindows W θ C g := by
  obtain ⟨L, hL, η, hη, hsynd⟩ := bohr_positive_syndetic hF ht₀
  refine ⟨L, hL, fun hW hWin => ?_⟩
  -- Pick U₁ large enough that: (a) W(U) ≥ L for U ≥ U₁, (b) U₁ ≥ max 0 t₀,
  -- (c) |exp(-B u) g(u) - F(u)| < η/2 for u ≥ U₁, (d) C * exp((θ - B) u) < η/2 for u ≥ U₁!
  rw [Filter.eventually_atTop] at hW
  obtain ⟨U_W, hUW⟩ := hW
  have hdiff_ev := hasymp.eventually (Metric.ball_mem_nhds (0 : ℝ) (show 0 < η / 2 by positivity))
  rw [Filter.eventually_atTop] at hdiff_ev
  obtain ⟨U_a, hUa⟩ := hdiff_ev
  have hexp_tend : Tendsto (fun u : ℝ => C * Real.exp ((θ - B) * u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (θ - B) * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun u : ℝ => Real.exp ((θ - B) * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul C
  have hexp_ev := hexp_tend.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))
  rw [Filter.eventually_atTop] at hexp_ev
  obtain ⟨U_e, hUe⟩ := hexp_ev
  let U₀ : ℝ := max (max U_W (max 0 t₀)) (max U_a U_e)
  obtain ⟨U, hU0, hUbound⟩ := hWin U₀
  have hU_W : U_W ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU0
  have hU_t : max 0 t₀ ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU0
  have hU_a : U_a ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU0
  have hU_e : U_e ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU0
  obtain ⟨u, ⟨hu1, hu2⟩, hFu⟩ := hsynd U hU_t
  have hu_in_win : u ∈ Set.Icc U (U + W U) := ⟨hu1, le_trans hu2 (by linarith [hUW U hU_W])⟩
  have hgu : g u ≤ C * Real.exp (θ * u) := hUbound u hu_in_win
  have hdiff_u : |Real.exp (-B * u) * g u - F u| < η / 2 := by
    have h := hUa u (le_trans hU_a hu1)
    simpa [Metric.mem_ball, Real.dist_eq] using h
  have hexp_u : C * Real.exp ((θ - B) * u) < η / 2 := hUe u (le_trans hU_e hu1)
  have hlo : η / 2 < Real.exp (-B * u) * g u := by
    have := (abs_lt.mp hdiff_u).1
    linarith
  have hhi : Real.exp (-B * u) * g u ≤ C * Real.exp ((θ - B) * u) := by
    have h1 := mul_le_mul_of_nonneg_left hgu (Real.exp_pos (-B * u)).le
    have h2 : Real.exp (-B * u) * (C * Real.exp (θ * u)) = C * Real.exp ((θ - B) * u) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith
  linarith

/-! ## Part 2: Gaussian Localization Barrier (`β = 1/2`) & Two-Mode Spectral Obstruction -/

/-- Exact elementary one-sided Gaussian Mills-ratio upper bound:
    for `h > 0` and `v > 0`, `∫_{t ≥ h} exp(-t² / (2 v)) dt ≤ (v / h) * exp(-h² / (2 v))`. -/
theorem gaussian_mills_tail_le {h v : ℝ} (hh : 0 < h) (hv : 0 < v) :
    ∫ t in Ioi h, Real.exp (-(t ^ 2) / (2 * v)) ≤ (v / h) * Real.exp (-(h ^ 2) / (2 * v)) := by
  have hrate : 0 < h / v := div_pos hh hv
  have hdom : ∀ t ∈ Ioi h, Real.exp (-(t ^ 2) / (2 * v)) ≤
      Real.exp (-(h ^ 2) / (2 * v)) * Real.exp (-(h / v) * (t - h)) := by
    intro t ht
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - h) ^ 2 / (2 * v) := by positivity
    have hid : -(h ^ 2) / (2 * v) + -(h / v) * (t - h) - -(t ^ 2) / (2 * v) = (t - h) ^ 2 / (2 * v) := by
      field_simp [hv.ne']; ring
    linarith
  have hint_rhs : IntegrableOn (fun t : ℝ => Real.exp (-(h ^ 2) / (2 * v)) * Real.exp (-(h / v) * (t - h))) (Ioi h) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(h / v) * t)) (Ioi h) := by
      have h0 := exp_neg_integrableOn_Ioi h hrate
      exact h0.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
    have h2 : (fun t : ℝ => Real.exp (-(h ^ 2) / (2 * v)) * Real.exp (-(h / v) * (t - h))) =
        fun t => (Real.exp (-(h ^ 2) / (2 * v)) * Real.exp ((h / v) * h)) * Real.exp (-(h / v) * t) := by
      funext t; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hv.ne']; ring
    rw [h2]
    exact h1.const_mul _
  have hint_lhs : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2) / (2 * v))) (Ioi h) := by
    refine Integrable.mono' hint_rhs (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hdom t ht
  have heval : ∫ t in Ioi h, Real.exp (-(h / v) * (t - h)) = v / h := by
    have hd : ∀ t ∈ Ici h, HasDerivAt (fun t : ℝ => -(v / h) * Real.exp (-(h / v) * (t - h)))
        (Real.exp (-(h / v) * (t - h))) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(h / v) * (t - h)) (-(h / v)) t := by
        simpa using ((hasDerivAt_id' t).sub_const h).const_mul (-(h / v))
      have h2 := (h1.exp).const_mul (-(v / h))
      refine h2.congr_deriv ?_
      field_simp [hh.ne', hv.ne']
    have htend : Tendsto (fun t : ℝ => -(v / h) * Real.exp (-(h / v) * (t - h))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(h / v) * (t - h)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(v / h))
    have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-(h / v) * (t - h))) (Ioi h) := by
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(h / v) * t)) (Ioi h) :=
        (exp_neg_integrableOn_Ioi h hrate).congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
      have h2 : (fun t : ℝ => Real.exp (-(h / v) * (t - h))) =
          fun t => Real.exp ((h / v) * h) * Real.exp (-(h / v) * t) := by
        funext t; rw [← Real.exp_add]; congr 1; ring
      rw [h2]; exact h1.const_mul _
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint0 htend
    simpa [neg_mul] using hftc
  calc ∫ t in Ioi h, Real.exp (-(t ^ 2) / (2 * v))
      ≤ ∫ t in Ioi h, Real.exp (-(h ^ 2) / (2 * v)) * Real.exp (-(h / v) * (t - h)) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hdom
    _ = Real.exp (-(h ^ 2) / (2 * v)) * ∫ t in Ioi h, Real.exp (-(h / v) * (t - h)) :=
        integral_const_mul _ _
    _ = (v / h) * Real.exp (-(h ^ 2) / (2 * v)) := by rw [heval, mul_comm]

/-- **Gaussian $\beta = 1/2$ Spatial-Spectral Dichotomy (`CODEX_SUBPOLY_WINDOWS_ANALYSIS` §1, §4):**
    For polynomial log-width `W(U) = c * U^β` (`c > 0`), the variance ceiling `W(U)² / U` tends to `+∞`
    (allowing simultaneously `v(U) → ∞` and `v(U) = o(W(U)² / U)`) if and only if `1 / 2 < β`. -/
theorem gaussian_beta_half_dichotomy {c β : ℝ} (hc : 0 < c) :
    Tendsto (fun U : ℝ => (c * U ^ β) ^ 2 / U) atTop atTop ↔ 1 / 2 < β := by
  have hev_eq : (fun U : ℝ => (c * U ^ β) ^ 2 / U) =ᶠ[atTop] fun U : ℝ => c ^ 2 * U ^ (2 * β - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    rw [mul_pow, ← Real.rpow_natCast (U ^ β), ← Real.rpow_mul hU.le, mul_div_assoc]
    congr 1
    rw [show (2 : ℕ) = (2 : ℝ) by norm_num, mul_comm β 2]
    calc U ^ (2 * β) / U = U ^ (2 * β) / U ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = U ^ (2 * β - 1) := (Real.rpow_sub hU _ _).symm
  rw [Filter.tendsto_congr' hev_eq]
  constructor
  · intro htend
    by_contra hle
    push Not at hle
    have hexp : 2 * β - 1 ≤ 0 := by linarith
    have hbdd : ∀ᶠ U : ℝ in atTop, c ^ 2 * U ^ (2 * β - 1) ≤ c ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
      have h1 : U ^ (2 * β - 1) ≤ U ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU hexp
      rw [Real.rpow_zero] at h1
      nlinarith [sq_pos_of_pos hc]
    have hgt := htend.eventually (eventually_gt_atTop (c ^ 2))
    rcases (hbdd.and hgt).exists with ⟨U, h1, h2⟩
    linarith
  · intro hβ
    have hexp : 0 < 2 * β - 1 := by linarith
    exact Tendsto.const_mul_atTop (sq_pos_of_pos hc) (tendsto_rpow_atTop hexp)

/-- **Two-Mode Gaussian Spectral Obstruction (`CODEX_SUBPOLY_WINDOWS_ANALYSIS` §4 eq. (17)):**
    For any competing zero `b₁ > b₀`, any fixed frequency gap `Δγ = γ₁ - γ₀`, and any variance
    scaling `v(U) = o(U)` (forced whenever `W(U) = o(U)`), the log amplitude ratio
    `(b₁ - b₀) U + (v(U) / 2) * (b₁² - b₀² - Δγ²) → +∞` as `U → ∞`! -/
theorem gaussian_two_mode_obstruction {b₀ b₁ Δγ : ℝ} (hb : b₀ < b₁) {v : ℝ → ℝ}
    (hv : Tendsto (fun U => v U / U) atTop (𝓝 0)) :
    Tendsto (fun U => (b₁ - b₀) * U + (v U / 2) * (b₁ ^ 2 - b₀ ^ 2 - Δγ ^ 2)) atTop atTop := by
  let K : ℝ := (b₁ ^ 2 - b₀ ^ 2 - Δγ ^ 2) / 2
  have hev : ∀ᶠ U : ℝ in atTop,
      ((b₁ - b₀) / 2) * U ≤ (b₁ - b₀) * U + (v U / 2) * (b₁ ^ 2 - b₀ ^ 2 - Δγ ^ 2) := by
    have hK : Tendsto (fun U => K * (v U / U)) atTop (𝓝 0) := by
      simpa using hv.const_mul K
    have hsmall := hK.eventually (Metric.ball_mem_nhds (0 : ℝ) (show 0 < (b₁ - b₀) / 2 by linarith))
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with U hU hUpos
    rw [Real.dist_eq, sub_zero, abs_lt] at hU
    have h1 : -((b₁ - b₀) / 2) * U ≤ (K * (v U / U)) * U :=
      mul_le_mul_of_nonneg_right hU.1.le hUpos.le
    have h2 : (K * (v U / U)) * U = (v U / 2) * (b₁ ^ 2 - b₀ ^ 2 - Δγ ^ 2) := by
      dsimp [K]; field_simp [hUpos.ne']
    linarith
  exact tendsto_atTop_mono' atTop hev
    (Tendsto.const_mul_atTop (show 0 < (b₁ - b₀) / 2 by linarith) tendsto_id)

/-! ## Part 3: Short-Window Cosine Counterexample & Exact Superoscillation Binomial Remainder -/

/-- **Short Constant-Window Counterexample (`CODEX_SUBPOLY_WINDOWS_ANALYSIS` §5):**
    For any `b > θ`, `γ > 0`, and width `0 < L < π / γ`, the real function `g(u) = exp(b u) cos(γ u)`
    satisfies `g(u) ≤ 0` on cofinal intervals `[U, U + L]` (despite poles at `b ± i γ` right of `θ`). -/
theorem short_constant_window_counterexample {b θ γ L : ℝ} (hγ : 0 < γ) (_hL0 : 0 < L)
    (hL : L < Real.pi / γ) :
    SubpolyOneSidedWindows (fun _ => L) θ 0 (fun u => Real.exp (b * u) * Real.cos (γ * u)) := by
  intro U₀
  -- Pick integer m ≥ 0 large enough that U_m := ((2m + 1/2) π) / γ ≥ U₀
  obtain ⟨m, hm⟩ := exists_nat_gt ((γ * U₀ / Real.pi - 1 / 2) / 2)
  let U : ℝ := ((2 * (m : ℝ) + 1 / 2) * Real.pi) / γ
  have hU0 : U₀ ≤ U := by
    dsimp [U]
    rw [le_div_iff₀ hγ]
    have h1 : γ * U₀ / Real.pi < 2 * (m : ℝ) + 1 / 2 := by linarith
    have h2 := (div_lt_iff₀ Real.pi_pos).mp h1
    linarith
  refine ⟨U, hU0, fun u ⟨hu1, hu2⟩ => ?_⟩
  rw [zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  -- Show γ u ∈ [(2m + 1/2) π, (2m + 3/2) π], so cos(γ u) = cos(γ u - 2m π) ≤ 0!
  have hlo : (2 * (m : ℝ) + 1 / 2) * Real.pi ≤ γ * u := by
    have := mul_le_mul_of_nonneg_left hu1 hγ.le
    dsimp [U] at this; rwa [mul_div_cancel₀ _ hγ.ne'] at this
  have hhi : γ * u ≤ (2 * (m : ℝ) + 3 / 2) * Real.pi := by
    have hLγ : γ * L < Real.pi := (lt_div_iff₀' hγ).mp hL
    have h1 : γ * u ≤ γ * U + γ * L := by nlinarith
    have h2 : γ * U = (2 * (m : ℝ) + 1 / 2) * Real.pi := by dsimp [U]; field_simp [hγ.ne']
    linarith
  have hper : Real.cos (γ * u) = Real.cos (γ * u - (m : ℕ) * (2 * Real.pi)) := by
    rw [Real.cos_sub_nat_mul_two_pi]
  rw [hper]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-- Superoscillation polynomial `P_{N, M}(z) = z^N * ∑_{j=0}^M C(N + j - 1, j) * (1 - z)^j`. -/
def superoscPoly (N M : ℕ) (z : ℂ) : ℂ :=
  z ^ N * ∑ j ∈ Finset.range (M + 1), ((Nat.choose (N + j - 1) j : ℕ) : ℂ) * (1 - z) ^ j

/-- **Exact Finite Binomial Remainder Identity (`CODEX_SUBPOLY_WINDOWS_ANALYSIS` §5A):**
    For ALL `N ≥ 1`, `M : ℕ`, and ALL `z : ℂ`:
    `1 - z^N ∑_{j=0}^M C(N + j - 1, j) (1 - z)^j = (1 - z)^(M+1) ∑_{k=0}^{N-1} C(M + k, k) z^k`! -/
theorem superoscillation_exact_remainder (N M : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    1 - superoscPoly N M z =
      (1 - z) ^ (M + 1) * ∑ k ∈ Finset.range N, ((Nat.choose (M + k) k : ℕ) : ℂ) * z ^ k := by
  induction M generalizing N with
  | zero =>
    -- At M = 0: 1 - z^N = (1 - z) * ∑_{k=0}^{N-1} z^k
    unfold superoscPoly
    simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, pow_zero, mul_one, zero_add, pow_one, one_mul]
    rw [mul_comm (1 - z), geom_sum_mul_neg]
  | succ M ih =>
    -- Step from M to M + 1:
    -- 1 - superoscPoly N (M + 1) z = (1 - superoscPoly N M z) - z^N * C(N + M, M + 1) * (1 - z)^(M + 1)
    have hstep : superoscPoly N (M + 1) z =
        superoscPoly N M z + z ^ N * ((Nat.choose (N + M) (M + 1) : ℕ) : ℂ) * (1 - z) ^ (M + 1) := by
      unfold superoscPoly
      rw [Finset.sum_range_succ, mul_add]
      have hidx : N + (M + 1) - 1 = N + M := by omega
      rw [hidx]; ring
    rw [hstep, sub_add_eq_sub_sub, ih N hN]
    -- Factor out (1 - z)^(M + 1)!
    -- Need: ∑_{k < N} C(M + k, k) z^k - C(N + M, M + 1) z^N = (1 - z) * ∑_{k < N} C(M + 1 + k, k) z^k!
    have hpoly : (∑ k ∈ Finset.range N, ((Nat.choose (M + k) k : ℕ) : ℂ) * z ^ k) -
        ((Nat.choose (N + M) (M + 1) : ℕ) : ℂ) * z ^ N =
        (1 - z) * ∑ k ∈ Finset.range N, ((Nat.choose (M + 1 + k) k : ℕ) : ℂ) * z ^ k := by
      -- Induct on N!
      clear ih hstep hN
      induction N with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        -- Use Pascal's identity: C(M + n + 1, M + 1) = C(M + n, M) + C(M + n, M + 1)
        -- and symmetry C(M + 1 + n, n) = C(M + 1 + n, M + 1), C(M + n, n) = C(M + n, M)!
        have h1 : Nat.choose (n + 1 + M) (M + 1) = Nat.choose (M + 1 + n) n := by
          rw [show n + 1 + M = M + 1 + n by omega, ← Nat.choose_symm (by omega : n ≤ M + 1 + n)]
          congr 1; omega
        have h2 : Nat.choose (n + M) (M + 1) + Nat.choose (M + n) n = Nat.choose (M + 1 + n) n := by
          have hs1 : Nat.choose (M + n) n = Nat.choose (n + M) M := by
            rw [show M + n = n + M by omega, ← Nat.choose_symm (by omega : n ≤ n + M)]
            congr 1; omega
          rw [hs1, add_comm, ← Nat.choose_succ_succ (n + M) M, ← h1]
          congr 1; omega
        have h2C : ((Nat.choose (n + M) (M + 1) : ℕ) : ℂ) + ((Nat.choose (M + n) n : ℕ) : ℂ) =
            ((Nat.choose (M + 1 + n) n : ℕ) : ℂ) := by exact_mod_cast h2
        have h1C : ((Nat.choose (n + 1 + M) (M + 1) : ℕ) : ℂ) = ((Nat.choose (M + 1 + n) n : ℕ) : ℂ) := by
          exact_mod_cast h1
        rw [h1C]
        linear_combination ihn + z ^ n * h2C
    calc (1 - z) ^ (M + 1) * (∑ k ∈ Finset.range N, ((Nat.choose (M + k) k : ℕ) : ℂ) * z ^ k) -
          z ^ N * ((Nat.choose (N + M) (M + 1) : ℕ) : ℂ) * (1 - z) ^ (M + 1)
        = (1 - z) ^ (M + 1) * ((∑ k ∈ Finset.range N, ((Nat.choose (M + k) k : ℕ) : ℂ) * z ^ k) -
            ((Nat.choose (N + M) (M + 1) : ℕ) : ℂ) * z ^ N) := by ring
      _ = (1 - z) ^ (M + 1) * ((1 - z) * ∑ k ∈ Finset.range N, ((Nat.choose (M + 1 + k) k : ℕ) : ℂ) * z ^ k) := by
          rw [hpoly]
      _ = (1 - z) ^ (M + 1 + 1) * ∑ k ∈ Finset.range N, ((Nat.choose (M + 1 + k) k : ℕ) : ℂ) * z ^ k := by
          rw [pow_succ]; ring

/-- Hockey-stick binomial sum: `∑_{k < N} C(M + k, k) = C(M + N, N - 1)` for `N ≥ 1`. -/
lemma sum_choose_hockey_stick (M N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, Nat.choose (M + k) k = Nat.choose (M + N) (N - 1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_range_succ, ih hn, Nat.add_sub_cancel]
      have h1 : Nat.choose (M + n) (n - 1) + Nat.choose (M + n) n = Nat.choose (M + n + 1) n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simpa [Nat.add_sub_cancel] using (Nat.choose_succ_succ (M + (m + 1)) m).symm
      simpa [Nat.add_assoc] using h1

/-- **Superoscillation Arc Bound (`CODEX_SUBPOLY_WINDOWS_ANALYSIS` §5A eq. (20), Sharpened!):**
    For EVERY `N ≥ 1` and EVERY `z : ℂ` on the unit circle (`‖z‖ = 1`) with `‖1 - z‖ ≤ 1 / 2`,
    `‖P_{N, 5N}(z) - 1‖ ≤ (1 / 4) * (729 / 1024)^N < 1 / 2`, and therefore `Re(P_{N, 5N}(z)) > 1 / 2`! -/
theorem superoscillation_arc_bound {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz1 : ‖z‖ = 1) (harc : ‖1 - z‖ ≤ 1 / 2) :
    ‖superoscPoly N (5 * N) z - 1‖ ≤ (1 / 4 : ℝ) * ((729 : ℝ) / 1024) ^ N ∧
      (1 / 2 : ℝ) < (superoscPoly N (5 * N) z).re := by
  have hrem := superoscillation_exact_remainder N (5 * N) hN z
  have hnorm_eq : ‖superoscPoly N (5 * N) z - 1‖ = ‖1 - superoscPoly N (5 * N) z‖ := norm_sub_rev _ _
  -- Bound the binomial sum C(6N, N-1) ≤ 3^(6N) / 2^(5N + 1) via binomial theorem (1/3 + 2/3)^(6N) = 1!
  have hbinom_le : (Nat.choose (6 * N) (N - 1) : ℝ) ≤ (3 : ℝ) ^ (6 * N) / (2 : ℝ) ^ (5 * N + 1) := by
    have hle_sum : ((Nat.choose (6 * N) (N - 1) : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (N - 1) * (2 / 3 : ℝ) ^ (6 * N - (N - 1)) ≤
        ∑ k ∈ Finset.range (6 * N + 1),
          ((Nat.choose (6 * N) k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (6 * N - k) := by
      refine Finset.single_le_sum
        (f := fun k => ((Nat.choose (6 * N) k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (6 * N - k))
        (fun k _ => by positivity) ?_
      rw [Finset.mem_range]; omega
    have hbt : ∑ k ∈ Finset.range (6 * N + 1),
        ((Nat.choose (6 * N) k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (6 * N - k) = 1 := by
      have h := add_pow (1 / 3 : ℝ) (2 / 3 : ℝ) (6 * N)
      rw [show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, one_pow] at h
      exact (Finset.sum_congr rfl fun k _ => by ring).trans h.symm
    rw [hbt] at hle_sum
    have hsub : 6 * N - (N - 1) = 5 * N + 1 := by omega
    rw [hsub] at hle_sum
    have hprod_eq : (1 / 3 : ℝ) ^ (N - 1) * (2 / 3 : ℝ) ^ (5 * N + 1) =
        (2 : ℝ) ^ (5 * N + 1) / (3 : ℝ) ^ (6 * N) := by
      rw [div_pow, div_pow, one_pow]
      have h3ne : (3 : ℝ) ^ (N - 1) * (3 : ℝ) ^ (5 * N + 1) = (3 : ℝ) ^ (6 * N) := by
        rw [← pow_add]; congr 1; omega
      field_simp
      rw [h3ne]
    rw [mul_assoc, hprod_eq] at hle_sum
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (6 * N) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (5 * N + 1) := by positivity
    rw [le_div_iff₀ h2pos]
    have hmul := mul_le_mul_of_nonneg_right hle_sum h3pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ h3pos.ne', one_mul] at hmul
    exact hmul
  have hbound : ‖superoscPoly N (5 * N) z - 1‖ ≤ (1 / 4 : ℝ) * ((729 : ℝ) / 1024) ^ N := by
    rw [hnorm_eq, hrem, norm_mul, norm_pow]
    have h1 : ‖1 - z‖ ^ (5 * N + 1) ≤ (1 / 2 : ℝ) ^ (5 * N + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) harc _
    have h2 : ‖∑ k ∈ Finset.range N, ((Nat.choose (5 * N + k) k : ℕ) : ℂ) * z ^ k‖ ≤
        (Nat.choose (6 * N) (N - 1) : ℝ) := by
      calc ‖∑ k ∈ Finset.range N, ((Nat.choose (5 * N + k) k : ℕ) : ℂ) * z ^ k‖
          ≤ ∑ k ∈ Finset.range N, ‖((Nat.choose (5 * N + k) k : ℕ) : ℂ) * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, (Nat.choose (5 * N + k) k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_natCast, norm_pow, hz1, one_pow, mul_one]
        _ = ((∑ k ∈ Finset.range N, Nat.choose (5 * N + k) k : ℕ) : ℝ) := by push_cast; rfl
        _ = (Nat.choose (6 * N) (N - 1) : ℝ) := by
            rw [sum_choose_hockey_stick (5 * N) N hN]; congr 2; omega
    have h3 : (1 / 2 : ℝ) ^ (5 * N + 1) * ((3 : ℝ) ^ (6 * N) / (2 : ℝ) ^ (5 * N + 1)) =
        (1 / 4 : ℝ) * ((729 : ℝ) / 1024) ^ N := by
      have h729 : (729 : ℝ) ^ N = (3 : ℝ) ^ (6 * N) := by
        rw [show (729 : ℝ) = (3 : ℝ) ^ 6 by norm_num, ← pow_mul]
      have h1024 : (1024 : ℝ) ^ N = (2 : ℝ) ^ (10 * N) := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul]
      have h2exp : (2 : ℝ) ^ (5 * N + 1) * (2 : ℝ) ^ (5 * N + 1) = 4 * (2 : ℝ) ^ (10 * N) := by
        rw [← pow_add, show (5 * N + 1) + (5 * N + 1) = 10 * N + 2 by omega, pow_add]
        norm_num; ring
      rw [div_pow, div_pow, one_pow, h729, h1024]
      field_simp
      linarith [h2exp]
    calc ‖1 - z‖ ^ (5 * N + 1) * ‖∑ k ∈ Finset.range N, ((Nat.choose (5 * N + k) k : ℕ) : ℂ) * z ^ k‖
        ≤ (1 / 2 : ℝ) ^ (5 * N + 1) * (Nat.choose (6 * N) (N - 1) : ℝ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (5 * N + 1) * ((3 : ℝ) ^ (6 * N) / (2 : ℝ) ^ (5 * N + 1)) :=
          mul_le_mul_of_nonneg_left hbinom_le (by positivity)
      _ = (1 / 4 : ℝ) * ((729 : ℝ) / 1024) ^ N := h3
  refine ⟨hbound, ?_⟩
  have hlt_half : ‖superoscPoly N (5 * N) z - 1‖ < 1 / 2 := by
    have hpow : ((729 : ℝ) / 1024) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  have hre : |(superoscPoly N (5 * N) z - 1).re| ≤ ‖superoscPoly N (5 * N) z - 1‖ :=
    Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_le.mp hre).1]

end AlpogeSubPolyWindows

#print axioms AlpogeSubPolyWindows.trigPoly_almost_periodic
#print axioms AlpogeSubPolyWindows.bohr_almost_periodic_of_uniform_approx
#print axioms AlpogeSubPolyWindows.trigSeries_almost_periodic
#print axioms AlpogeSubPolyWindows.bohr_positive_syndetic
#print axioms AlpogeSubPolyWindows.attained_supremum_contradicts_subpoly_windows
#print axioms AlpogeSubPolyWindows.gaussian_mills_tail_le
#print axioms AlpogeSubPolyWindows.gaussian_beta_half_dichotomy
#print axioms AlpogeSubPolyWindows.gaussian_two_mode_obstruction
#print axioms AlpogeSubPolyWindows.short_constant_window_counterexample
#print axioms AlpogeSubPolyWindows.superoscillation_exact_remainder
#print axioms AlpogeSubPolyWindows.superoscillation_arc_bound
