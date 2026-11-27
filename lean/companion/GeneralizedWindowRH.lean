import AlpogeSimplified.ZetaAnalyticEngine
import AlpogePrimeCountingBridge
import RHPrimeCounting

/-!
# Generalized $\lambda$-Window RH Criterion, Glued-Chain Cost-Exponent Trade-Off, and Fixed-Rate Erlang Kernel Obstruction on Multiplicative Windows

This standalone Lean 4 module (Goal C2, hardened after adversarial opponent audit by Codex `ULTRA`)
generalizes our $\zeta$-direct `AlpogeSimplified` `[Y, Y^{3/2}]` engine (matching the arbitrary
$\lambda > 1$ scope noted in Alpöge's archive expositions) and proves three sharp, modular theorems,
all machine-verified with zero `sorry` and strictly `[propext, Classical.choice, Quot.sound]`:

1. **Generalized $\lambda$-Window Quasi-RH & RH Equivalence (ALL $\lambda > 1$):**
   - `zeta_zeroFree_of_lambda_windows`: For ANY $\lambda > 1$, ANY $\theta > 0$, and ANY $C_w \in \mathbb{R}$,
     cofinal one-sided bounds `Gz y ≤ Cw * y ^ θ` on `[Y, Y ^ λ]` force $\zeta(s) \neq 0$ for all
     $\operatorname{Re}(s) > \theta$ (with $s \neq 1$).
   - `RH_iff_oneSidedWindowsLambda`: For EVERY fixed $\lambda > 1$, `RiemannHypothesis ↔ OneSidedWindowsLambda λ Gz`.
   - `oneSidedWindowsLambda_equiv`: Automatic width bootstrapping for `Gz` — for ALL $\lambda_1, \lambda_2 > 1$,
     `OneSidedWindowsLambda λ₁ Gz ↔ OneSidedWindowsLambda λ₂ Gz`.
   - `primeCounting_suite_of_lambda_windows`: Derives the complete sharp prime-counting suite
     (`|Gz y|`, `|ψ(x) - x|`, `|θ(x) - x|`, `|π(x) - li(x)|` $\le C x^{1/2 + \varepsilon}$,
     PNT for `ψ, θ, π`, and short-interval primes in `(x, x + x^{1/2 + ε}]`) from ANY $\lambda > 1$.

2. **Glued-Chain Cost-Exponent Trade-Off $\alpha^*(\gamma) = \gamma / (1 + \gamma)$ & Quasi-RH Transfer:**
   - `glued_chain_gamma_optimal`, `glued_chain_gamma_lower_bound`, & `glued_chain_gamma_unique`:
     For ANY $\gamma > 0$ and $x > 0$, balancing splitting error $x/m$ against conductor/Arakelov
     cost $m^\gamma$ attains its **unique** positive-real minimax optimum at $m^* = x^{1/(1+\gamma)}$
     with exact exponent $\alpha^*(\gamma) = \gamma/(1+\gamma)$.
   - `glued_chain_sqrt_barrier`: For this two-term model, $\gamma \ge 1 \implies \alpha^*(\gamma) \ge 1/2$,
     with equality iff $\gamma = 1$.
   - `quasiRH_zeroFree_of_gamma_chain` & `RH_of_gamma_one_chain`: Any cofinal $\lambda$-window ($\lambda > 1$)
     chain family with exponent $\gamma > 0$ and constant $K \in \mathbb{R}$ transfers directly to
     $\zeta(s) \neq 0$ for $\operatorname{Re}(s) > \gamma/(1+\gamma)$ ($s \neq 1$), yielding full
     `RiemannHypothesis` at $\gamma = 1$ (independent of $K$ and $\lambda > 1$).

3. **Fixed-Rate Erlang Kernel Obstruction on Sub-$\sqrt{k}$ / Fixed Multiplicative Windows `[Y, c Y]`:**
   - `erlang_density_integral_one`: On `(0, ∞)`, `erlangDensity k σ u = σ (σ u)^k e^{-σ u} / k!` has mass `1`.
   - `poisson_peak_le` & `erlang_density_le_peak`: Elementary bound $k^k e^{-k} / k! \le 2 / \sqrt{k}$ ($k \ge 1$),
     hence pointwise density ceiling $p_{k,\sigma}(u) \le 2 \sigma / \sqrt{k}$ on $u \ge 0$.
   - `multiplicative_window_kernel_mass_le`, `multiplicative_window_kernel_mass_vanishes`, &
     `sub_sqrt_window_kernel_mass_vanishes`: For fixed rate $\sigma > 0$, the unweighted Erlang($k+1,\sigma$)
     mass inside `[U(k), U(k) + L(k)]` vanishes whenever $L(k) / \sqrt{k} \to 0$ (in particular, for ANY
     fixed multiplicative window `[Y, c Y]` with $L = \log c$). This rigorously obstructs localization of
     the fixed-rate Erlang kernel below log-width $\sqrt{k}$, while explicitly distinguishing unweighted
     rate-$\sigma$ concentration from the tilted rate-$(\sigma-2)$ weighted tail estimate in `landau_tails_general`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open AlpogeSimplified.ZetaEngine
open RHPrimeCounting
open AlpogePrimeCountingBridge

noncomputable section

namespace AlpogeGeneralizedWindows

/-! ==========================================================================
## Part 1. Generalized $\lambda$-Window Localized Landau Engine (ALL $\lambda > 1$)
========================================================================== -/

/-- One-sided power ceiling on cofinal polynomial windows `[Y, Y ^ λ]` for arbitrary `λ > 1`. -/
def OneSidedWindowsLambda (lam : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∃ C : ℝ,
    ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ lam), g y ≤ C * y ^ θ

/-- Normalized Erlang/Gamma probability density `p_{k,σ}(u) = σ * (σ u)^k * exp(-σ u) / k!`. -/
def erlangDensity (k : ℕ) (σ u : ℝ) : ℝ :=
  σ * ((σ * u) ^ k * Real.exp (-σ * u) / (k.factorial : ℝ))

private lemma kernel_integral_gen (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-a * u) / (k.factorial : ℝ) = (a ^ (k + 1))⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk ha
  have eEq : ∀ u : ℝ, u ^ k * Real.exp (-a * u) = u ^ (((k : ℝ) + 1) - 1) * Real.exp (-(a * u)) :=
    fun u => by rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [MeasureTheory.integral_div]; simp_rw [eEq]
  rw [key, Real.Gamma_nat_eq_factorial, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, one_div, inv_pow, mul_div_assoc, div_self (by positivity : (k.factorial : ℝ) ≠ 0), mul_one]

/-- The Erlang density has exact total probability mass `1` on `(0, ∞)`. -/
theorem erlang_density_integral_one (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), erlangDensity k σ u = 1 := by
  have heq : (fun u : ℝ => erlangDensity k σ u) =
      fun u => σ ^ (k + 1) * (u ^ k * Real.exp (-σ * u) / (k.factorial : ℝ)) := by
    funext u; dsimp [erlangDensity]; rw [mul_pow, pow_succ']; ring
  rw [heq, integral_const_mul, kernel_integral_gen k σ hσ]
  exact mul_inv_cancel₀ (pow_pos hσ (k + 1)).ne'

private lemma kernel_max_gen (k : ℕ) {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) / (k.factorial : ℝ) ≤ 1 / a ^ k := by
  have h := Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu) k
  rw [le_div_iff₀ (pow_pos ha k)]
  calc u ^ k * Real.exp (-a * u) / (k.factorial : ℝ) * a ^ k
      = (a * u) ^ k / (k.factorial : ℝ) * Real.exp (-(a * u)) := by rw [mul_pow, neg_mul]; ring
    _ ≤ Real.exp (a * u) * Real.exp (-(a * u)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Explicit Chernoff tail localization for arbitrary polynomial window width `δ = λ - 1 > 0`. -/
theorem landau_tails_general {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ, 2 < σ ∧ ∃ C : ℝ, ∀ U : ℝ, 1 ≤ U → ∃ k : ℕ, U ≤ k ∧
      ∫ u in Ioi (0 : ℝ) \ Icc U ((1 + δ) * U), u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ) ≤ C / σ ^ k := by
  set l : ℝ := 2 + 6 / δ
  have hl2 : 2 < l := by
    have h6 : 0 < 6 / δ := by positivity
    dsimp [l]; linarith
  have hl : l * δ = 6 + 2 * δ := by dsimp [l]; field_simp; ring
  set M : ℝ := l * (1 + δ)
  set σ : ℝ := M * (2 + l)
  have hMl : l < M := by dsimp [M]; nlinarith
  have hσ1 : l * (2 + l) < σ := by dsimp [σ]; gcongr
  have hs : l < σ - 2 := by nlinarith
  have ha : 0 < σ - 2 - l := by linarith
  have hb : 0 < σ - 2 + l := by linarith
  have hσ0 : 0 < σ := by linarith
  have hint_ker : ∀ (a : ℝ), 0 < a → ∀ (k : ℕ),
      IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-a * u) / (k.factorial : ℝ)) (Ioi 0) :=
    fun a ha' k => by
      by_contra h
      have h1 := kernel_integral_gen k a ha'
      rw [integral_undef h] at h1
      linarith [show 0 < (a ^ (k + 1))⁻¹ by positivity]
  refine ⟨σ, by linarith, Real.exp 1 / (σ - 2 - l) + Real.exp 0 / (σ - 2 + l), fun U hU => ?_⟩
  have hx : 0 ≤ (1 + δ / 2) * σ * U := by positivity
  set k := ⌈(1 + δ / 2) * σ * U⌉₊
  have hk1 := Nat.le_ceil ((1 + δ / 2) * σ * U)
  have hk2 := (Nat.ceil_lt_add_one hx).le
  refine ⟨k, by nlinarith [mul_nonneg hδ.le (show 0 ≤ σ * U by positivity)], ?_⟩
  rw [show (2 - σ) = -(σ - 2) by ring, add_div]
  have i1 := (hint_ker (σ - 2 - l) ha k).const_mul (Real.exp (-(l * ((1 + δ) * U))))
  have i2 := (hint_ker (σ - 2 + l) hb k).const_mul (Real.exp (l * U))
  have i12 : IntegrableOn (fun u : ℝ =>
      Real.exp (-(l * ((1 + δ) * U))) * (u ^ k * Real.exp (-(σ - 2 - l) * u) / (k.factorial : ℝ)) +
      Real.exp (l * U) * (u ^ k * Real.exp (-(σ - 2 + l) * u) / (k.factorial : ℝ))) (Ioi 0) := i1.add i2
  have i0 := hint_ker (σ - 2) (by linarith) k
  have hchern : ∫ u in Ioi (0 : ℝ) \ Icc U ((1 + δ) * U), u ^ k * Real.exp (-(σ - 2) * u) / (k.factorial : ℝ) ≤
      Real.exp (-(l * ((1 + δ) * U))) * ((σ - 2 - l) ^ (k + 1))⁻¹ +
      Real.exp (l * U) * ((σ - 2 + l) ^ (k + 1))⁻¹ := by
    rw [← kernel_integral_gen k _ ha, ← kernel_integral_gen k _ hb, ← integral_const_mul, ← integral_const_mul,
      ← integral_add i1 i2]
    refine le_trans (setIntegral_mono_on (i0.mono_set sdiff_subset) (i12.mono_set sdiff_subset)
      (measurableSet_Ioi.diff measurableSet_Icc) fun u hu => ?_)
      (setIntegral_mono_set i12 ?_ sdiff_subset.eventuallyLE)
    · have hp : 0 ≤ u ^ k / (k.factorial : ℝ) := by have : 0 < u := hu.1; positivity
      have hn := hu.2; rw [mem_Icc, not_and_or, not_le, not_le] at hn
      have key : Real.exp (-(σ - 2) * u) ≤
          Real.exp (-(l * ((1 + δ) * U))) * Real.exp (-(σ - 2 - l) * u) +
          Real.exp (l * U) * Real.exp (-(σ - 2 + l) * u) := by
        rw [← Real.exp_add, ← Real.exp_add,
          show -(l * ((1 + δ) * U)) + -(σ - 2 - l) * u = -(σ - 2) * u + l * (u - (1 + δ) * U) by ring,
          show l * U + -(σ - 2 + l) * u = -(σ - 2) * u + l * (U - u) by ring]
        rcases hn with h | h
        · linarith [Real.exp_le_exp.mpr (by nlinarith : -(σ - 2) * u ≤ -(σ - 2) * u + l * (U - u)),
            Real.exp_pos (-(σ - 2) * u + l * (u - (1 + δ) * U))]
        · linarith [Real.exp_le_exp.mpr (by nlinarith : -(σ - 2) * u ≤ -(σ - 2) * u + l * (u - (1 + δ) * U)),
            Real.exp_pos (-(σ - 2) * u + l * (U - u))]
      calc u ^ k * Real.exp (-(σ - 2) * u) / (k.factorial : ℝ) = (u ^ k / k.factorial) * Real.exp (-(σ - 2) * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hp
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have : 0 < u := hu; simp only [Pi.zero_apply]; positivity
  have hpow : ∀ {a x c : ℝ}, 0 < a → x + k * ((σ - a) / a) ≤ c →
      Real.exp x * (a ^ (k + 1))⁻¹ ≤ Real.exp c / a / σ ^ k := fun {a x c} ha' hxc => by
    have h1 : σ / a ≤ Real.exp ((σ - a) / a) := by
      linarith [Real.add_one_le_exp ((σ - a) / a), show (σ - a) / a + 1 = σ / a by field_simp; ring]
    have h3 : Real.exp x * (σ / a) ^ k ≤ Real.exp c := by
      calc Real.exp x * (σ / a) ^ k ≤ Real.exp x * Real.exp (k * ((σ - a) / a)) := by
            rw [Real.exp_nat_mul]; gcongr
        _ = Real.exp (x + k * ((σ - a) / a)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp c := Real.exp_le_exp.mpr hxc
    calc Real.exp x * (a ^ (k + 1))⁻¹ = Real.exp x * (σ / a) ^ k / a / σ ^ k := by
          rw [div_pow, pow_succ]; field_simp
      _ ≤ Real.exp c / a / σ ^ k := by gcongr
  refine hchern.trans (add_le_add (hpow ha ?_) (hpow hb ?_))
  · have e1 : (σ - (σ - 2 - l)) / (σ - 2 - l) = 1 / (M - 1) := by
      have : 0 < M - 1 := by linarith
      rw [div_eq_div_iff ha.ne' this.ne']; dsimp [σ]; ring
    have e2 : (1 + δ / 2) * σ = M * (M - 1) := by
      have : (1 + δ / 2) * (2 + l) = M - 1 := by dsimp [M]; nlinarith
      dsimp [σ]; rw [← this]; ring
    have e3 : (k : ℝ) * (1 / (M - 1)) ≤ M * U + 1 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith [e2, hk2]
    rw [e1, show l * ((1 + δ) * U) = M * U by dsimp [M]; ring]; linarith
  · have e1 : (k : ℝ) * ((σ - (σ - 2 + l)) / (σ - 2 + l)) = -((k : ℝ) * (l - 2) / (σ - 2 + l)) := by
      have : σ - (σ - 2 + l) = -(l - 2) := by ring
      rw [this]; ring
    have e2 : l * U ≤ (k : ℝ) * (l - 2) / (σ - 2 + l) := by
      rw [le_div_iff₀ hb]
      have hstep : l * (σ - 2 + l) ≤ (1 + δ / 2) * σ * (l - 2) := by
        have hA : (l - 2) * δ = 6 := by nlinarith [hl]
        dsimp [σ, M]
        nlinarith [sq_nonneg l, mul_nonneg (by linarith : 0 ≤ l) hδ.le]
      nlinarith [hk1, mul_le_mul_of_nonneg_right hstep (by linarith : 0 ≤ U)]
    linarith

/-! ### Self-contained Mellin/Pole & Cauchy-Landau helpers for arbitrary `λ > 1` -/

private lemma mellin_ramp_gen (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : 1 < s.re) :
    ∫ y in Ioi (1 : ℝ), ((max (y / n - 1) 0 : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := fun h => by rw [show s = 1 by linear_combination h] at hs; simp at hs
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioi (n : ℝ)) measurableSet_Ioi
    (Ioi_subset_Ioi hn1) (fun y hy => by
      have : y / n - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hn0]; exact not_lt.mp hy.2
      simp [max_eq_right this])]
  have hpt : ∀ y ∈ Ioi (n : ℝ), ((max (y / n - 1) 0 : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1) =
      (n : ℂ)⁻¹ * (y : ℂ) ^ (-s) - (y : ℂ) ^ (-s - 1) := fun y hy => by
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast (hn0.trans hy).ne'
    have hm : 0 ≤ y / n - 1 := by rw [sub_nonneg, le_div_iff₀ hn0]; linarith [show (n : ℝ) < y from hy]
    rw [max_eq_left hm, cpow_sub _ _ hyC, cpow_one]; push_cast; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have ha1 : (-s).re < -1 := by simp; linarith
  have ha2 : (-s - 1).re < -1 := by simp; linarith
  rw [integral_sub ((integrableOn_Ioi_cpow_of_lt ha1 hn0).const_mul _)
    (integrableOn_Ioi_cpow_of_lt ha2 hn0), integral_const_mul,
    integral_Ioi_cpow_of_lt ha1 hn0, integral_Ioi_cpow_of_lt ha2 hn0]
  have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
  rw [hcast, cpow_add _ _ hnC, cpow_one, sub_add_cancel]
  have h1s : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  field_simp; ring

private lemma mellin_log_gen (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => ((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) (Ioi 1) ∧
    ∫ y in Ioi (1 : ℝ), ((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s) = 1 / (s - 1) ^ 2 := by
  have ha : (-s).re < -1 := by simp; linarith
  set e : ℝ := (s.re - 1) / 2
  have he0 : 0 < e := by dsimp [e]; linarith
  have key : ∀ (c : ℂ) (y : ℝ), 1 < y → ‖((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ c‖ ≤ y ^ (e + c.re) / e :=
    fun c y hy => by
      have hy0 : (0 : ℝ) < y := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hy.le),
        Complex.norm_cpow_eq_rpow_re_of_pos hy0, Real.rpow_add hy0]
      calc Real.log y * y ^ c.re ≤ y ^ e / e * y ^ c.re := by gcongr; exact Real.log_le_rpow_div hy0.le he0
        _ = _ := by ring
  have hint : IntegrableOn (fun y : ℝ => ((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) (Ioi 1) := by
    have hc : e + (-s).re < -1 := by simp [e]; linarith
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hc zero_lt_one).div_const e) ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => key _ y hy)
    exact AEStronglyMeasurable.mul (Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable
      (integrableOn_Ioi_cpow_of_lt ha zero_lt_one).1
  refine ⟨hint, ?_⟩
  have ht : Tendsto (fun y : ℝ => ((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s + 1)) atTop (𝓝 0) := by
    have hc : 0 < -(e + (-s + 1).re) := by simp [e]; linarith
    have h := (tendsto_rpow_neg_atTop hc).div_const e
    rw [neg_neg, zero_div] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_gt_atTop 1] with y hy using key _ y hy
  have hs1 : -s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hd : ∀ y ∈ Ici (1 : ℝ), HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s + 1))
      ((-s + 1) * (((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s)) + (y : ℂ) ^ (-s)) y := fun y hy => by
    have hy0 : y ≠ 0 := (zero_lt_one.trans_le hy).ne'
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    refine ((Real.hasDerivAt_log hy0).ofReal_comp.mul (hasDerivAt_ofReal_cpow_const hy0 hs1)).congr_deriv ?_
    rw [add_sub_cancel_right, cpow_add _ _ hyC, cpow_one]; push_cast; field_simp; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((hint.const_mul _).add (integrableOn_Ioi_cpow_of_lt ha zero_lt_one)) ht
  rw [integral_add (hint.const_mul _) (integrableOn_Ioi_cpow_of_lt ha zero_lt_one),
    integral_const_mul, integral_Ioi_cpow_of_lt ha zero_lt_one] at h
  simp only [ofReal_one, one_cpow, Real.log_one, ofReal_zero, zero_mul, sub_zero] at h
  rw [show (s - 1) ^ 2 = (-s + 1) ^ 2 by ring]
  field_simp at h ⊢; linear_combination h

private lemma mellin_Gz_gen (s : ℂ) (hs : 1 < s.re) :
    ∫ u in Ioi (0 : ℝ), (Gz (Real.exp u) : ℂ) * cexp (-s * u) =
      -(deriv riemannZeta s / riemannZeta s + 1 / (s - 1) + 1 -
        (1 + Real.eulerMascheroniConstant) * s) / (s * (s - 1)) := by
  have himg : Real.exp '' Ioi 0 = Ioi 1 := by
    ext y; exact ⟨by rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr hu,
      fun hy => ⟨Real.log y, Real.log_pos hy, Real.exp_log (zero_lt_one.trans hy)⟩⟩
  have hchg : ∫ u in Ioi (0 : ℝ), (Gz (Real.exp u) : ℂ) * cexp (-s * u) =
      ∫ y in Ioi (1 : ℝ), (Gz y : ℂ) * (y : ℂ) ^ (-s - 1) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp,
      mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  rw [hchg]
  have ha : (-s).re < -1 := by simp; linarith
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  let T : ℕ → ℝ → ℂ := fun n y => ((Λ n : ℝ) : ℂ) * (((max (y / n - 1) 0 : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1))
  let E : ℝ → ℂ := fun y => (1 + Real.eulerMascheroniConstant) * (y : ℂ) ^ (-s) -
    ((Real.log y : ℝ) : ℂ) * (y : ℂ) ^ (-s)
  have hz : ∀ y : ℝ, ∀ n ∉ Finset.range (⌊y⌋₊ + 1), T n y = 0 := fun y n hn => by
    have hn' : ⌊y⌋₊ + 1 ≤ n := by simpa using hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlt : y < n := by
      have h2 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
      push_cast at h2; linarith [Nat.lt_floor_add_one y]
    have hm0 : max (y / n - 1) 0 = 0 := max_eq_right (by linarith [(div_lt_one hpos).mpr hlt])
    simp [T, hm0]
  have hc : EqOn (fun y : ℝ => (Gz y : ℂ) * (y : ℂ) ^ (-s - 1)) (fun y => E y + ∑' n, T n y) (Ioi 1) :=
    fun y hy => by
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hy).ne'
      have h3 : (y : ℂ) ^ (-s) = y * (y : ℂ) ^ (-s - 1) := by rw [cpow_sub _ _ hyC, cpow_one]; field_simp
      dsimp only
      rw [Gz_eq_DeductionG, tsum_eq_sum (hz y)]
      dsimp only [DeductionG, E, T]
      rw [h3]; push_cast
      have hsum_eq : ∑ n ∈ Finset.range (⌊y⌋₊ + 1),
          ((Λ n : ℝ) : ℂ) * (((max (y / n - 1) 0 : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)) =
          (∑ n ∈ Finset.range (⌊y⌋₊ + 1), ((Λ n : ℝ) : ℂ) * ((max (y / n - 1) 0 : ℝ) : ℂ)) *
            (y : ℂ) ^ (-s - 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]; ring
  have hTint : ∀ n, IntegrableOn (T n) (Ioi 1) := fun n => by
    refine Integrable.const_mul ?_ _
    have hb : (-s - 1).re < -1 := by simp; linarith
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt ha zero_lt_one)
      (AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
        (integrableOn_Ioi_cpow_of_lt hb zero_lt_one).1) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have h1 : y / n ≤ y := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hy0.le
      · exact div_le_self hy0.le (by exact_mod_cast hn)
    rw [norm_mul, cpow_sub _ _ hyC, cpow_one, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg hy0.le]
    calc max (y / n - 1) 0 * (‖(y : ℂ) ^ (-s)‖ / y) ≤ y * (‖(y : ℂ) ^ (-s)‖ / y) := by
          gcongr; exact max_le (by linarith) hy0.le
      _ = _ := by field_simp
  have hTterm : ∀ n (w : ℂ), 1 < w.re → ∫ y in Ioi (1 : ℝ), ((Λ n : ℝ) : ℂ) *
      (((max (y / n - 1) 0 : ℝ) : ℂ) * (y : ℂ) ^ (-w - 1)) =
      LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) w n / (w * (w - 1)) := fun n w hw => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [integral_const_mul, mellin_ramp_gen n hn w hw, LSeries.term_of_ne_zero hn.ne', cpow_neg]; ring
  obtain ⟨hlog_i, hlog_v⟩ := mellin_log_gen s hs
  have hi2 := integrableOn_Ioi_cpow_of_lt ha zero_lt_one
  have hEint : IntegrableOn E (Ioi 1) := (hi2.const_mul _).sub hlog_i
  have hsum : Summable fun n => ∫ y in Ioi (1 : ℝ), ‖T n y‖ := by
    have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
    rw [← Complex.summable_ofReal]
    refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt hσ).div_const
      ((s.re : ℂ) * (s.re - 1))).congr fun n => ?_
    rw [← hTterm n _ hσ, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy
    simp only [T]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.norm_of_nonneg (le_max_right _ _), Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      show (y : ℂ) ^ (-(s.re : ℂ) - 1) = ((y ^ (-s - 1).re : ℝ) : ℂ) by rw [ofReal_cpow hy0.le]; simp]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hc]
  let Fseq : ℕ → ℝ → ℂ := fun n => Nat.casesOn n E T
  have hFint : ∀ n, IntegrableOn (Fseq n) (Ioi 1) := fun n => by cases n <;> [exact hEint; exact hTint _]
  have hFsum := hasSum_integral_of_summable_integral_norm hFint ((summable_nat_add_iff 1).mp hsum)
  have hFpt : ∀ y, ∑' n, Fseq n y = E y + ∑' n, T n y := fun y =>
    ((summable_nat_add_iff (f := fun n => Fseq n y) 1).mp (summable_of_ne_finset_zero (hz y))).tsum_eq_zero_add
  have hF0 : Fseq 0 = E := rfl
  have hFS : ∀ n, Fseq (n + 1) = T n := fun _ => rfl
  simp_rw [← hFpt]
  rw [← hFsum.tsum_eq, hFsum.summable.tsum_eq_zero_add, hF0]
  simp_rw [hFS]
  dsimp only [E, T]
  simp_rw [hTterm _ s hs]
  rw [tsum_div_const, integral_sub (hi2.const_mul _) hlog_i, integral_const_mul,
    integral_Ioi_cpow_of_lt ha zero_lt_one, hlog_v]
  have h4 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [LSeries] at h4
  rw [h4, neg_div (riemannZeta s), show -s + 1 = -(s - 1) by ring]
  generalize deriv riemannZeta s / riemannZeta s = D
  simp only [ofReal_one, one_cpow]; field_simp; ring

private lemma logDeriv_local_gen {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hne : ¬ ∀ᶠ s in 𝓝 ρ, f s = 0) :
    ∃ m : ℕ, (m = 0 ↔ f ρ ≠ 0) ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, deriv f s / f s = (m : ℂ) / (s - ρ) + h s := by
  have htop : analyticOrderAt f ρ ≠ ⊤ := fun h => hne (analyticOrderAt_eq_top.mp h)
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp htop
  set m := analyticOrderNatAt f ρ
  refine ⟨m, ?_, fun s => deriv g s / g s, hg.deriv.div hg hg0, ?_⟩
  · rw [← hf.analyticOrderAt_eq_zero, ← Nat.cast_analyticOrderNatAt htop]; exact Nat.cast_eq_zero.symm
  · have hev : ∀ᶠ s in 𝓝 ρ, (∀ᶠ z in 𝓝 s, f z = (z - ρ) ^ m • g z) ∧ g s ≠ 0 ∧ AnalyticAt ℂ g s :=
      (Filter.Eventually.eventually_nhds hfg).and ((hg.continuousAt.eventually_ne hg0).and hg.eventually_analyticAt)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s ⟨hs1, hs2, hs3⟩ hsne
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr hsne
    have hd : HasDerivAt (fun z => (z - ρ) ^ m * g z)
        (↑m * (s - ρ) ^ (m - 1) * 1 * g s + (s - ρ) ^ m * deriv g s) s :=
      (((hasDerivAt_id' s).sub_const ρ).pow m).mul hs3.differentiableAt.hasDerivAt
    have e1 : deriv f s = deriv (fun z => (z - ρ) ^ m * g z) s := by
      apply Filter.EventuallyEq.deriv_eq; filter_upwards [hs1] with z hz; rw [hz, smul_eq_mul]
    have e2 : f s = (s - ρ) ^ m * g s := by simpa only [smul_eq_mul] using hs1.self_of_nhds
    rw [e1, hd.deriv, e2]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]; field_simp

private lemma zeta_poleData_gen : ∃ Φ : ℂ → ℂ, ZetaPoleData Φ := by
  set g : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hg_ne : ∀ w : ℂ, w ≠ 1 → g w = (w - 1) * riemannZeta w := fun w hw => by simp [g, hw]
  have hg1 : g 1 = 1 := by simp [g]
  have hg : Differentiable ℂ g := by
    rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
    refine ⟨fun z hz => ?_, by simpa only [g, continuousAt_update_same] using riemannZeta_residue_one⟩
    have hz1 : z ≠ 1 := by simpa using hz
    apply DifferentiableAt.differentiableWithinAt
    refine ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with w hw using hg_ne w hw
  have hderiv1 : deriv g 1 = Real.eulerMascheroniConstant := by
    have hd : HasDerivAt g (deriv g 1) 1 := (hg 1).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd
    refine tendsto_nhds_unique hd (tendsto_riemannZeta_sub_one_div.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [slope_def_field, hg_ne s hs, hg1]; field_simp
  have hderiv : ∀ s : ℂ, s ≠ 1 → deriv g s = riemannZeta s + (s - 1) * deriv riemannZeta s := fun s hs1 => by
    have hev : g =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw using hg_ne w hw
    have hd : HasDerivAt (fun w => (w - 1) * riemannZeta w)
        ((1 : ℂ) * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    rw [hev.deriv_eq, hd.deriv]; ring
  have hgz : ∀ w : ℂ, g w ≠ 0 ↔ riemannZeta w ≠ 0 := fun w => by
    by_cases hw : w = 1
    · subst hw; rw [hg1]; exact ⟨fun _ => riemannZeta_one_ne_zero, fun _ => one_ne_zero⟩
    · rw [hg_ne w hw]; exact ⟨fun h hz => h (by rw [hz, mul_zero]), mul_ne_zero (sub_ne_zero.mpr hw)⟩
  have hA : ∀ z, AnalyticAt ℂ g z := fun z => hg.analyticAt z
  have hnz : ∀ z, ¬ ∀ᶠ w in 𝓝 z, g w = 0 := fun z hz => by
    have hon : AnalyticOnNhd ℂ g Set.univ := fun w _ => hA w
    exact one_ne_zero (hg1 ▸ hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hz (Set.mem_univ 1))
  set c1 : ℂ := deriv g 1 / g 1
  set N : ℂ → ℂ := fun s => deriv g s / g s - s * c1 + (1 - s)
  have hN1 : N 1 = 0 := by simp [N, c1]
  have hUo : IsOpen {s | g s ≠ 0} := isOpen_ne_fun hg.continuous continuous_const
  have hNd : DifferentiableOn ℂ N {s | g s ≠ 0} := fun s hs =>
    ((((hA s).deriv.differentiableAt.div (hA s).differentiableAt hs).sub
      (differentiableAt_id.mul (differentiableAt_const c1))).add
      ((differentiableAt_const 1).sub differentiableAt_id)).differentiableWithinAt
  have hDd : DifferentiableOn ℂ (dslope N 1) {s | g s ≠ 0} :=
    (differentiableOn_dslope (hUo.mem_nhds (by change g 1 ≠ 0; rw [hg1]; exact one_ne_zero))).mpr hNd
  set Φ : ℂ → ℂ := fun s => -(dslope N 1 s) / s
  have hPhi : ∀ s, s ≠ 1 → Φ s = -(deriv g s / g s - s * c1 + (1 - s)) / (s * (s - 1)) := fun s hs => by
    dsimp [Φ]; rw [dslope_of_ne _ hs, slope_def_field, hN1]; dsimp [N]
    simp only [div_eq_mul_inv, mul_inv]; ring
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    rw [mellin_Gz_gen s (by linarith), hPhi s hs1, hderiv s hs1, hg_ne s hs1]
    dsimp [c1]; rw [hderiv1, hg1, div_one]; congr 1; field_simp; ring
  · intro s ⟨hspos, hnotZ⟩
    have hs0 : s ≠ 0 := fun h => by rw [h] at hspos; simp at hspos
    have hgs : g s ≠ 0 := (hgz s).mpr fun hz => hnotZ ⟨hspos, hz⟩
    exact ((hDd.analyticAt (hUo.mem_nhds hgs)).neg.div analyticAt_id hs0).differentiableAt.differentiableWithinAt
  · intro z _
    rcases (hA z).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (hnz z)
    · filter_upwards [h] with w hw hzZ using (hgz w).mp hw hzZ.2
  · intro ρ ⟨hρpos, hρ0⟩
    have hρne0 : ρ ≠ 0 := fun h => by rw [h] at hρpos; simp at hρpos
    have hgρ : g ρ = 0 := by by_contra hne; exact (hgz ρ).mp hne hρ0
    have hρne1 : ρ ≠ 1 := fun h => one_ne_zero (hg1 ▸ h ▸ hgρ)
    obtain ⟨m, hm0, h0, hh0, hev⟩ := logDeriv_local_gen (hA ρ) (hnz ρ)
    have hm_ne : m ≠ 0 := fun hm => (hm0.mp hm) hgρ
    have hr : AnalyticAt ℂ (fun s : ℂ => 1 / (s * (s - 1))) ρ :=
      analyticAt_const.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
        (mul_ne_zero hρne0 (sub_ne_zero.mpr hρne1))
    have ⟨pr, hpr⟩ := hr
    have hq : AnalyticAt ℂ (dslope (fun s : ℂ => 1 / (s * (s - 1))) ρ) ρ := ⟨_, hpr.has_fpower_series_dslope_fslope⟩
    set c : ℂ := (m : ℂ) * (-1 / (ρ * (ρ - 1)))
    have hc_ne : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm_ne)
      (div_ne_zero (by norm_num) (mul_ne_zero hρne0 (sub_ne_zero.mpr hρne1)))
    refine ⟨c, hc_ne, fun him => ?_, fun s => -((m : ℂ) * dslope (fun s : ℂ => 1 / (s * (s - 1))) ρ s) -
      (h0 s - s * c1 + (1 - s)) * (1 / (s * (s - 1))), ?_, ?_⟩
    · have hρlt1 : ρ.re < 1 := by
        by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ0
      set x := ρ.re
      have hx1 : 0 < 1 - x := sub_pos.mpr hρlt1
      have hρeq : ρ = (x : ℂ) := Complex.ext rfl him
      have hx0C : (x : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
      have hx1C : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast hx1.ne'
      have hx1C' : ((x : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hρlt1.ne)
      have hc_eq : c = (((m : ℝ) / (x * (1 - x)) : ℝ) : ℂ) := by
        dsimp [c]; rw [hρeq]; push_cast; field_simp; ring
      rw [hc_eq, Complex.ofReal_re, Complex.ofReal_im]
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
      exact ⟨div_pos hmpos (mul_pos hρpos hx1), rfl⟩
    · exact ((analyticAt_const.mul hq).neg).sub
        (((hh0.sub (analyticAt_id.mul analyticAt_const)).add
          (analyticAt_const.sub analyticAt_id)).mul hr)
    · filter_upwards [hev, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρne0),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρne1), self_mem_nhdsWithin] with s hs hs0 hs1 hsρ
      rw [hPhi s hs1, hs, dslope_of_ne _ hsρ, slope_def_field]
      dsimp [c]; simp only [div_eq_mul_inv, mul_inv]; ring

private lemma iteratedDeriv_laplace_gen (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hgC : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)) (k : ℕ) (s : ℂ) (hs : 2 < s.re) :
    iteratedDeriv k (fun z : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u)) s =
      ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-s * u) := by
  have hint_b : ∀ (n : ℕ) (b : ℝ), 0 < b → IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-b * u)) (Ioi 0) :=
    fun n b hb => (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := b)
      (by linarith [n.cast_nonneg (α := ℝ)]) one_pos hb).congr_fun
      (fun u _ => by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
  have hbnd : ∀ (n : ℕ) (b : ℝ) (z : ℂ), 2 + b ≤ z.re → ∀ u : ℝ, 0 < u →
      ‖(g u : ℂ) * ((-u : ℝ) : ℂ) ^ n * cexp (-z * u)‖ ≤ C * (u ^ n * Real.exp (-b * u)) :=
    fun n b z hz u hu => by
      have h1 : ‖(g u : ℂ)‖ ≤ C * Real.exp (2 * u) := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hgC u hu.le
      have h2 : ‖((-u : ℝ) : ℂ) ^ n‖ = u ^ n := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hu]
      have h3 : ‖cexp (-z * u)‖ ≤ Real.exp (-(2 + b) * u) := by
        rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, mul_zero, sub_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [norm_mul, norm_mul, h2]
      calc ‖(g u : ℂ)‖ * u ^ n * ‖cexp (-z * u)‖
          ≤ C * Real.exp (2 * u) * u ^ n * Real.exp (-(2 + b) * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _)
              (mul_nonneg ((norm_nonneg _).trans h1) (by positivity))
        _ = C * (u ^ n * Real.exp (-b * u)) := by
            calc _ = C * (u ^ n * (Real.exp (2 * u) * Real.exp (-(2 + b) * u))) := by ring
              _ = _ := by rw [← Real.exp_add]; ring_nf
  have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ j : ℕ, ∀ z : ℂ, 2 < z.re →
      iteratedDeriv j (fun z : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u)) z =
        ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ j * cexp (-z * u) := by
    intro j; induction j with
    | zero => intro z _; simp
    | succ j ih =>
      intro z hz; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun w : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-w * u))
          =ᶠ[𝓝 z] fun w : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ j * cexp (-w * u) :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => ih w hw
      rw [hev.deriv_eq]
      set δ := (z.re - 2) / 2
      have hδpos : 0 < δ := by dsimp [δ]; linarith
      have hre : ∀ w ∈ Metric.ball z δ, 2 + δ ≤ w.re := fun w hw => by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have h1 := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at h1
        have h2 := (abs_le.mp (h1.trans hw.le)).1
        dsimp [δ] at h2 ⊢; linarith
      have hmeas : ∀ (n : ℕ) (w : ℂ), AEStronglyMeasurable
          (fun u : ℝ => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ n * cexp (-w * u)) (volume.restrict (Ioi 0)) :=
        fun n w => Measurable.aestronglyMeasurable (by fun_prop)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun w u => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ j * cexp (-w * u))
        (F' := fun w u => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ (j + 1) * cexp (-w * u))
        (Metric.ball_mem_nhds z hδpos) (Eventually.of_forall fun w => hmeas j w)
        (Integrable.mono' ((hint_b j δ hδpos).const_mul C) (hmeas j z)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu =>
            hbnd j δ z (hre z (Metric.mem_ball_self hδpos)) u hu)))
        (hmeas (j + 1) z)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu w hw => hbnd (j + 1) δ w (hre w hw) u hu))
        ((hint_b (j + 1) δ hδpos).const_mul C)
        (Eventually.of_forall fun u w _ => by
          have h1 : HasDerivAt (fun ξ : ℂ => -ξ * (u : ℂ)) (-(u : ℂ)) w := by
            simpa using (hasDerivAt_id' w).neg.mul_const (u : ℂ)
          exact (h1.cexp.const_mul ((g u : ℂ) * ((-u : ℝ) : ℂ) ^ j)).congr_deriv (by push_cast; ring))).2.deriv
  exact key k s hs

private lemma landau_cauchy_gen {Φ : ℂ → ℂ} {z : ℂ} {r r' : ℝ} (hd : DifferentiableOn ℂ Φ (Metric.ball z r))
    (h0 : 0 < r') (h1 : r' < r) :
    ∃ M : ℝ, ∀ k : ℕ, ‖iteratedDeriv k Φ z / (k.factorial : ℂ)‖ ≤ M / r' ^ k := by
  set R : NNReal := ⟨r', h0.le⟩
  refine ⟨(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Φ (circleMap z r' θ)‖, fun k => ?_⟩
  have hRpos : (0 : NNReal) < R := h0
  have hp := (hd.mono (Metric.closedBall_subset_ball h1)).hasFPowerSeriesOnBall hRpos
  have hderiv : iteratedDeriv k Φ z / (k.factorial : ℂ) = cauchyPowerSeries Φ z (R : ℝ) k (fun _ => 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul (1 : ℂ) k, nsmul_eq_mul]
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  rw [hderiv]
  calc ‖cauchyPowerSeries Φ z (R : ℝ) k (fun _ => 1)‖
      ≤ ‖cauchyPowerSeries Φ z (R : ℝ) k‖ * ∏ _i : Fin k, ‖(1 : ℂ)‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖cauchyPowerSeries Φ z (R : ℝ) k‖ := by simp
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Φ (circleMap z (R : ℝ) θ)‖) * |(R : ℝ)|⁻¹ ^ k :=
        norm_cauchyPowerSeries_le _ _ _ _
    _ = _ := by
        have hR : (R : ℝ) = r' := rfl
        rw [hR, abs_of_pos h0, inv_pow, div_eq_mul_inv]

private lemma landau_pole_asym_gen {Φ : ℂ → ℂ} {z ρ c : ℂ} {r r' : ℝ} (hρ : ρ ∈ Metric.ball z r) (hne : ρ ≠ z)
    (hd : DifferentiableOn ℂ Φ (Metric.ball z r \ {ρ}))
    (hp : ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, Φ s = c / (s - ρ) + h s)
    (h0 : 0 < r') (h1 : r' < r) :
    ∃ M : ℝ, ∀ k : ℕ, ‖(-1) ^ k * iteratedDeriv k Φ z / (k.factorial : ℂ) - c / (z - ρ) ^ (k + 1)‖ ≤ M / r' ^ k := by
  obtain ⟨hfun, han, hev⟩ := hp
  have hopen : IsOpen (Metric.ball z r \ {ρ}) := Metric.isOpen_ball.sdiff isClosed_singleton
  set G : ℂ → ℂ := fun s => if s = ρ then hfun ρ else Φ s - c / (s - ρ)
  have hGeq : G =ᶠ[𝓝 ρ] hfun := by
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with s hs
    by_cases hsρ : s = ρ
    · subst hsρ; simp [G]
    · simp only [G, if_neg hsρ]; rw [hs (Set.mem_compl_singleton_iff.mpr hsρ)]; ring
  have hGd : DifferentiableOn ℂ G (Metric.ball z r) := fun s hs => by
    by_cases hsρ : s = ρ
    · subst hsρ; exact ((hGeq.differentiableAt_iff).mpr han.differentiableAt).differentiableWithinAt
    · have hmem : s ∈ Metric.ball z r \ {ρ} := ⟨hs, hsρ⟩
      have hloc : G =ᶠ[𝓝 s] fun t => Φ t - c / (t - ρ) := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        have htne : t ≠ ρ := ht.2
        simp [G, htne]
      exact ((hloc.differentiableAt_iff).mpr (((hd s hmem).differentiableAt (hopen.mem_nhds hmem)).sub
        ((differentiableAt_const c).div (differentiableAt_id.sub (differentiableAt_const ρ))
          (sub_ne_zero.mpr hsρ)))).differentiableWithinAt
  obtain ⟨M, hM⟩ := landau_cauchy_gen hGd h0 h1
  refine ⟨M, fun k => ?_⟩
  have hzρ : z ≠ ρ := hne.symm
  have hr : 0 < r := h0.trans h1
  have hloc : Φ =ᶠ[𝓝 z] G + fun s => c * (s - ρ)⁻¹ := by
    filter_upwards [hopen.mem_nhds ⟨Metric.mem_ball_self hr, hzρ⟩] with t ht
    have htne : t ≠ ρ := ht.2
    simp only [Pi.add_apply, G, if_neg htne, div_eq_mul_inv]; ring
  have hGc : ContDiffAt ℂ k G z :=
    (hGd.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hPc : ContDiffAt ℂ k (fun s => c * (s - ρ)⁻¹) z :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hzρ))
  have hder_inv : iteratedDeriv k (fun s : ℂ => c * (s - ρ)⁻¹) z =
      c * ((-1) ^ k * (k.factorial : ℂ) * ((z - ρ) ^ (k + 1))⁻¹) := by
    rw [iteratedDeriv_const_mul_field]; congr 1
    rw [congrFun (iteratedDeriv_comp_sub_const k (fun t : ℂ => t⁻¹) ρ) z, iteratedDeriv_eq_iterate,
      show (fun t : ℂ => t⁻¹) = Inv.inv from rfl, iter_deriv_inv,
      show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hloc.iteratedDeriv_eq, iteratedDeriv_add hGc hPc, hder_inv]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpow : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have eEq : (-1) ^ k * (iteratedDeriv k G z + c * ((-1) ^ k * (k.factorial : ℂ) * ((z - ρ) ^ (k + 1))⁻¹)) /
      (k.factorial : ℂ) - c / (z - ρ) ^ (k + 1) = (-1) ^ k * (iteratedDeriv k G z / k.factorial) := by
    calc _ = (-1) ^ k * (iteratedDeriv k G z / k.factorial) + ((-1) ^ k * (-1) ^ k) * c *
          ((k.factorial : ℂ) / k.factorial) * ((z - ρ) ^ (k + 1))⁻¹ - c / (z - ρ) ^ (k + 1) := by ring
      _ = _ := by rw [hpow, div_self hfac, div_eq_mul_inv c]; ring
  rw [eEq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hM k

private lemma landau_finite_gen {Z : Set ℂ} (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z) {z : ℂ} {r : ℝ}
    (hr : r < z.re) : (Z ∩ Metric.closedBall z r).Finite := by
  have hpos : ∀ w ∈ Metric.closedBall z r, 0 < w.re := fun w hw => by
    have h1 : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw
    have h2 := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at h2
    linarith [(abs_le.mp (h2.trans h1)).1]
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall z r).elim_nhds_subcover
    (fun w => {v | v ∈ ({w}ᶜ : Set ℂ) → v ∉ Z})
    (fun w hw => eventually_nhdsWithin_iff.mp (hiso w (hpos w hw)))
  refine t.finite_toSet.subset ?_
  rintro v ⟨hvZ, hvK⟩
  obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp (ht hvK)
  by_cases h : v = w
  · subst h; exact hw
  · exact absurd hvZ (hvw h)

private lemma landau_dichotomy_gen {Z : Set ℂ} (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z) {σ θ : ℝ}
    (_hle : ∀ ρ ∈ Z, ρ.re < σ) (hθ : 0 < θ) (_hθσ : θ < σ) {ρ₀ : ℂ} (h₀ : ρ₀ ∈ Z) (hρ₀ : θ < ρ₀.re) :
    (∃ D : ℝ, D ≤ σ - θ ∧ (∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) D) ∧ ∃ ρ₁ ∈ Z, σ - ρ₁.re < D) ∨
    (∃ β : ℝ, (β : ℂ) ∈ Z ∧ θ < β ∧ ∃ r : ℝ, σ - β < r ∧ r ≤ σ - θ ∧
      ∀ w ∈ Z, w ∈ Metric.ball (σ : ℂ) r → w = β) := by
  have hfin : (Z ∩ Metric.closedBall (σ : ℂ) (σ - θ)).Finite :=
    landau_finite_gen hiso (by rw [Complex.ofReal_re]; linarith)
  set F := Z ∩ Metric.closedBall (σ : ℂ) (σ - θ)
  rcases F.eq_empty_or_nonempty with hF | hF
  · left
    refine ⟨σ - θ, le_rfl, fun w hw hb => ?_, ρ₀, h₀, by linarith⟩
    have hwF : w ∈ F := ⟨hw, Metric.ball_subset_closedBall hb⟩
    rw [hF] at hwF; exact hwF
  · obtain ⟨ρs, hρsF, hmin⟩ := Set.exists_min_image F (fun w => dist w (σ : ℂ)) hfin hF
    have hdle : dist ρs (σ : ℂ) ≤ σ - θ := Metric.mem_closedBall.mp hρsF.2
    have hball : ∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) (dist ρs (σ : ℂ)) := fun w hw hb => by
      rw [Metric.mem_ball] at hb
      linarith [hmin w ⟨hw, Metric.mem_closedBall.mpr (by linarith)⟩]
    by_cases hex : ∃ ρ₁ ∈ Z, σ - ρ₁.re < dist ρs (σ : ℂ)
    · exact Or.inl ⟨dist ρs (σ : ℂ), hdle, hball, hex⟩
    · right; push Not at hex
      set d := dist ρs (σ : ℂ)
      have hreal : ∀ w ∈ F, dist w (σ : ℂ) = d → w = ((σ - d : ℝ) : ℂ) := fun w hw he => by
        have h1 : dist w (σ : ℂ) ≤ d := he.le
        have h2 : d ≤ σ - w.re := hex w hw.1
        have hD0 : 0 ≤ d := dist_nonneg.trans h1
        rw [Complex.dist_eq_re_im, Complex.ofReal_re, Complex.ofReal_im] at h1
        have hq : (w.re - σ) ^ 2 + (w.im - 0) ^ 2 ≤ d ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (w.re - σ) ^ 2 + (w.im - 0) ^ 2),
            Real.sqrt_nonneg ((w.re - σ) ^ 2 + (w.im - 0) ^ 2)]
        exact Complex.ext (by rw [Complex.ofReal_re]; nlinarith [sq_nonneg w.im])
          (by rw [Complex.ofReal_im]; nlinarith [sq_nonneg w.im])
      have hρs := hreal ρs hρsF rfl
      have hdlt : d < σ - θ := (lt_or_eq_of_le hdle).resolve_right fun h => by linarith [hex ρ₀ h₀]
      have hT : ∀ t ∈ F \ {((σ - d : ℝ) : ℂ)}, d < dist t (σ : ℂ) := fun t ht =>
        (lt_or_eq_of_le (hmin t ht.1)).resolve_right fun h => ht.2 (hreal t ht.1 h.symm)
      obtain ⟨r, hr, hrT⟩ : ∃ r, d < r ∧ ∀ t ∈ F \ {((σ - d : ℝ) : ℂ)}, r ≤ dist t (σ : ℂ) := by
        rcases (F \ {((σ - d : ℝ) : ℂ)}).eq_empty_or_nonempty with hTe | hTne
        · exact ⟨d + 1, by linarith, fun t ht => by rw [hTe] at ht; exact absurd ht (Set.notMem_empty t)⟩
        · obtain ⟨t₀, ht₀, htmin⟩ := Set.exists_min_image _ (fun w => dist w (σ : ℂ)) (hfin.subset Set.sdiff_subset) hTne
          exact ⟨dist t₀ (σ : ℂ), hT t₀ ht₀, htmin⟩
      refine ⟨σ - d, hρs ▸ hρsF.1, by linarith, min r (σ - θ), by rw [sub_sub_cancel]; exact lt_min hr hdlt,
        min_le_right _ _, fun w hw hb => ?_⟩
      rw [Metric.mem_ball] at hb
      by_contra hne
      linarith [hrT w ⟨⟨hw, Metric.mem_closedBall.mpr (hb.le.trans (min_le_right _ _))⟩, hne⟩, min_le_left r (σ - θ)]

private lemma landau_nearest_gen {Z : Set ℂ} (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z) {σ D : ℝ}
    (hle : ∀ ρ ∈ Z, ρ.re < σ) (hD : D < σ) {ρ₁ : ℂ} (h₁ : ρ₁ ∈ Z) (hρ₁ : σ - ρ₁.re < D) :
    ∃ γ : ℝ, ∃ ρ ∈ Z, ∃ r : ℝ, ‖(σ : ℂ) + γ * I - ρ‖ < r ∧ r ≤ D ∧
      ∀ w ∈ Z, w ∈ Metric.ball ((σ : ℂ) + γ * I) r → w = ρ := by
  set ε : ℝ := min (D - (σ - ρ₁.re)) (σ - D) / 2
  have hε0 : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) zero_lt_two
  have hε1 : ε ≤ (D - (σ - ρ₁.re)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hε2 : ε ≤ (σ - D) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  set c₀ : ℂ := (σ : ℂ) + ρ₁.im * I
  have hF : (Z ∩ Metric.closedBall c₀ (D + ε)).Finite :=
    landau_finite_gen hiso (by simp [c₀]; linarith)
  set F := Z ∩ Metric.closedBall c₀ (D + ε)
  set B : Set ℝ := (fun p : ℂ × ℂ =>
      ((σ - p.1.re) ^ 2 + p.1.im ^ 2 - (σ - p.2.re) ^ 2 - p.2.im ^ 2) / (2 * (p.1.im - p.2.im))) '' (F ×ˢ F)
  have hBfin : B.Finite := (hF.prod hF).image _
  obtain ⟨γ, hγI, hγB⟩ := ((Set.Ioo_infinite (show ρ₁.im - ε < ρ₁.im + ε by linarith)).sdiff hBfin).nonempty
  set c : ℂ := (σ : ℂ) + γ * I
  have hγε : |γ - ρ₁.im| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hγI.2], by linarith [hγI.1]⟩
  have hcc₀ : ‖c - c₀‖ = |γ - ρ₁.im| := by
    rw [show c - c₀ = ((γ - ρ₁.im : ℝ) : ℂ) * I by dsimp [c, c₀]; push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hc₀ρ₁ : ‖c₀ - ρ₁‖ = σ - ρ₁.re := by
    rw [show c₀ - ρ₁ = ((σ - ρ₁.re : ℝ) : ℂ) by apply Complex.ext <;> simp [c₀],
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hle ρ₁ h₁))]
  have hρ₁F : ρ₁ ∈ F := ⟨h₁, by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hc₀ρ₁]; linarith⟩
  obtain ⟨ρ, hρF, hmin⟩ := Set.exists_min_image F (fun w => ‖c - w‖) hF ⟨ρ₁, hρ₁F⟩
  have hρ₁c : ‖c - ρ₁‖ < D := by
    have := norm_add_le (c - c₀) (c₀ - ρ₁)
    rw [sub_add_sub_cancel, hcc₀, hc₀ρ₁] at this; linarith
  have hm : ‖c - ρ‖ ≤ ‖c - ρ₁‖ := hmin ρ₁ hρ₁F
  have hT : ∀ w ∈ F \ {ρ}, ‖c - ρ‖ < ‖c - w‖ := fun w hw =>
    (lt_or_eq_of_le (hmin w hw.1)).resolve_right fun h => hw.2 (by
      have ha := hle w hw.1.1; have hb := hle ρ hρF.1
      have h2 : ‖c - w‖ ^ 2 = ‖c - ρ‖ ^ 2 := by rw [h]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
      simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im] at h2
      have him : w.im = ρ.im := by
        by_contra hne
        refine hγB ⟨(w, ρ), ⟨hw.1, hρF⟩, ?_⟩
        have hne' : 2 * (w.im - ρ.im) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
        dsimp only; rw [div_eq_iff hne']; linear_combination h2
      rw [him] at h2
      have hsq : (ρ.re - w.re) * ((σ - w.re) + (σ - ρ.re)) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hsq with h3 | h3
      · exact Complex.ext (by linarith) him
      · exfalso; linarith)
  obtain ⟨r, hr, hrT⟩ : ∃ r, ‖c - ρ‖ < r ∧ ∀ t ∈ F \ {ρ}, r ≤ ‖c - t‖ := by
    rcases (F \ {ρ}).eq_empty_or_nonempty with hTe | hTne
    · exact ⟨‖c - ρ‖ + 1, by linarith, fun t ht => by rw [hTe] at ht; exact absurd ht (Set.notMem_empty t)⟩
    · obtain ⟨t₀, ht₀, htmin⟩ := Set.exists_min_image _ (fun w => ‖c - w‖) (hF.subset Set.sdiff_subset) hTne
      exact ⟨‖c - t₀‖, hT t₀ ht₀, htmin⟩
  refine ⟨γ, ρ, hρF.1, min r D, lt_min hr (by linarith), min_le_right _ _, fun w hw hb => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hb
  have hwF : w ∈ F := ⟨hw, by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_add_le (w - c) (c - c₀)
    rw [sub_add_sub_cancel, norm_sub_rev w c, hcc₀] at this
    linarith [min_le_right r D]⟩
  by_contra hne
  linarith [hrT w ⟨hwF, hne⟩, min_le_left r D]

private lemma landau_contra_gen {c d e E M C : ℝ} (hc : 0 < c) (hd : 0 < d) (hde : d < e) (heE : e ≤ E)
    (H : ∀ η : ℝ, 0 < η → ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∃ k : ℕ, U ≤ k ∧
      c / d ^ k ≤ M / e ^ k + C * Real.exp (η * U) / E ^ k) : False := by
  have he : 0 < e := hd.trans hde
  set L := Real.log (e / d)
  have hL : 0 < L := Real.log_pos ((one_lt_div hd).mpr hde)
  set K := |M| + |C|
  obtain ⟨U, hU, k, hk, hle⟩ := H (L / 2) (by positivity) (max (2 * K / (c * L)) 0)
  have hU0 : 0 ≤ U := (le_max_right _ _).trans hU
  have hU1 : 2 * K ≤ U * (c * L) := (div_le_iff₀ (mul_pos hc hL)).mp ((le_max_left _ _).trans hU)
  have hek : 0 < e ^ k := pow_pos he k
  have hdk : 0 < d ^ k := pow_pos hd k
  have hexp : 1 ≤ Real.exp (L / 2 * U) := Real.one_le_exp (by positivity)
  have hupper : M / e ^ k + C * Real.exp (L / 2 * U) / E ^ k ≤ K * Real.exp (L / 2 * U) / e ^ k := by
    have h2 : M / e ^ k ≤ |M| * Real.exp (L / 2 * U) / e ^ k :=
      div_le_div_of_nonneg_right ((le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) hexp)) hek.le
    have h3 : C * Real.exp (L / 2 * U) / E ^ k ≤ |C| * Real.exp (L / 2 * U) / e ^ k :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
        hek (pow_le_pow_left₀ he.le heE k)
    dsimp [K]; linarith [show (|M| + |C|) * Real.exp (L / 2 * U) / e ^ k =
      |M| * Real.exp (L / 2 * U) / e ^ k + |C| * Real.exp (L / 2 * U) / e ^ k by ring]
  have hstrict : K * Real.exp (L / 2 * U) / e ^ k < c / d ^ k := by
    have hpow : e ^ k = d ^ k * Real.exp (k * L) := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos he hd), div_pow, mul_div_cancel₀ _ hdk.ne']
    rw [div_lt_div_iff₀ hek hdk, hpow]
    set X := Real.exp (L / 2 * U)
    have hX1 : L / 2 * U + 1 ≤ X := Real.add_one_le_exp _
    have hKX : K < c * X := by nlinarith [mul_le_mul_of_nonneg_left hX1 hc.le]
    have hXX : X * X ≤ Real.exp (k * L) := by
      dsimp [X]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hk hL.le])
    have hK0 : 0 ≤ K := by dsimp [K]; positivity
    have hXp : 0 < X := Real.exp_pos _
    calc K * X * d ^ k < c * (X * X) * d ^ k := mul_lt_mul_of_pos_right (by nlinarith) hdk
      _ ≤ c * Real.exp (k * L) * d ^ k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXX hc.le) hdk.le
      _ = c * (d ^ k * Real.exp (k * L)) := by ring
  linarith

/-- **Theorem 1A (Generalized $\lambda$-Window Quasi-RH Zero-Free Half-Plane):**
For EVERY $\lambda > 1$, EVERY $\theta \in (0, 1)$, and EVERY $C_w \in \mathbb{R}$, cofinal one-sided
bounds `Gz y ≤ Cw * y ^ θ` on polynomial windows `[Y, Y ^ λ]` force $\zeta(s) \neq 0$ for ALL
$s \in \mathbb{C}$ with $\operatorname{Re}(s) > \theta$. -/
theorem zeta_zeroFree_of_lambda_windows {lam θ Cw : ℝ} (hlam : 1 < lam) (hθ : 0 < θ) (_hθ1 : θ < 1)
    (hWin : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ lam), Gz y ≤ Cw * y ^ θ) :
    ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s₀ hs₀ hs₀1 hz₀
  by_cases hge1 : 1 ≤ s₀.re
  · exact riemannZeta_ne_zero_of_one_le_re hge1 hz₀
  set δ : ℝ := lam - 1
  have hδ : 0 < δ := sub_pos.mpr hlam
  obtain ⟨Φ, hP⟩ := zeta_poleData_gen
  obtain ⟨C₀, hC₀pos, hC₀⟩ := Gz_growth
  obtain ⟨σ, hσ, Ct, hCt⟩ := landau_tails_general hδ
  have hle : ∀ ρ ∈ zetaZeros, ρ.re < σ := fun ρ hρ => by
    have hlt1 : ρ.re < 1 := by
      by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ.2
    linarith
  have hkey : ∀ η : ℝ, 0 < η → ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∃ k : ℕ, U ≤ k ∧ ∀ γ : ℝ,
      ‖(-1) ^ k * iteratedDeriv k Φ ((σ : ℂ) + γ * I) / (k.factorial : ℂ)‖ +
        ((-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)).re ≤
        (2 + 2 * C₀ * |Ct|) * Real.exp (η * U) / (σ - θ) ^ k := by
    intro η hη U₀
    have h2 : 0 < η / 2 := by positivity
    obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp
      (((tendsto_rpow_atTop h2).eventually_ge_atTop ((|Cw| * δ) / (η / 2))).and
        (eventually_ge_atTop (Real.exp (max U₀ 1))))
    obtain ⟨Y, hY, hbY⟩ := hWin Y₁
    obtain ⟨hpow_eta, hexpU⟩ := hY₁ Y hY
    have hYpos : 0 < Y := (Real.exp_pos _).trans_le hexpU
    set U := Real.log Y
    have hUmax : max U₀ 1 ≤ U := (Real.le_log_iff_exp_le hYpos).mpr hexpU
    have hU1 : 1 ≤ U := (le_max_right _ _).trans hUmax
    obtain ⟨k, hk, hk'⟩ := hCt U hU1
    refine ⟨U, (le_max_left _ _).trans hUmax, k, hk, fun γ => ?_⟩
    have hcoeff : ∀ z : ℂ, 2 < z.re → (-1) ^ k * iteratedDeriv k Φ z / (k.factorial : ℂ) =
        ∫ u in Ioi (0 : ℝ), (Gz (Real.exp u) : ℂ) * (u : ℂ) ^ k * cexp (-z * u) / (k.factorial : ℂ) :=
      fun z hz => by
        have hev : Φ =ᶠ[𝓝 z] (fun w => ∫ u in Ioi (0 : ℝ), (Gz (Real.exp u) : ℂ) * cexp (-w * u)) := by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw using hP.laplace w hw
        rw [hev.iteratedDeriv_eq k, iteratedDeriv_laplace_gen (fun u => Gz (Real.exp u))
          (measurable_Gz.comp Real.measurable_exp) C₀ hC₀ k z hz,
          ← integral_const_mul, ← integral_div]
        congr 1; funext u; push_cast
        have e : ((-1 : ℂ)) ^ k * (-(u : ℂ)) ^ k = (u : ℂ) ^ k := by rw [← mul_pow]; ring
        calc (-1 : ℂ) ^ k * ((Gz (Real.exp u) : ℂ) * (-(u : ℂ)) ^ k * cexp (-z * u)) / (k.factorial : ℂ)
            = (Gz (Real.exp u) : ℂ) * ((-1 : ℂ) ^ k * (-(u : ℂ)) ^ k) * cexp (-z * u) / (k.factorial : ℂ) := by ring
          _ = _ := by rw [e]
    rw [hcoeff _ (by simpa using hσ), hcoeff _ (by simpa using hσ)]
    set g : ℝ → ℝ := fun u => Gz (Real.exp u)
    set w : ℝ → ℝ := fun u => u ^ k * Real.exp (-σ * u) / (k.factorial : ℝ)
    set h : ℝ → ℝ := fun u => u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ)
    have hhi : IntegrableOn h (Ioi 0) := by
      have ha' : 0 < (σ - 2) / 2 := by linarith
      refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 ha').const_mul (1 / ((σ - 2) / 2) ^ k)) (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (by dsimp [h]; positivity)]
      have hspl : h u = (u ^ k * Real.exp (-((σ - 2) / 2) * u) / (k.factorial : ℝ)) * Real.exp (-((σ - 2) / 2) * u) := by
        dsimp [h]; rw [show (2 - σ) * u = -((σ - 2) / 2) * u + -((σ - 2) / 2) * u by ring, Real.exp_add]; ring
      rw [hspl]; exact mul_le_mul_of_nonneg_right (kernel_max_gen k ha' hu0) (Real.exp_pos _).le
    have hw0 : ∀ u, 0 ≤ u → 0 ≤ w u := fun u hu => by dsimp [w]; positivity
    have hb_gh : ∀ u, 0 ≤ u → |g u| * w u ≤ C₀ * h u := fun u hu => by
      have heq_h : C₀ * h u = C₀ * Real.exp (2 * u) * w u := by
        dsimp [w, h]; rw [show (2 - σ) * u = 2 * u + -σ * u by ring, Real.exp_add]; ring
      rw [heq_h]; exact mul_le_mul_of_nonneg_right (hC₀ u hu) (hw0 u hu)
    have hgm : Measurable g := measurable_Gz.comp Real.measurable_exp
    have hwm : Measurable w := by dsimp [w]; fun_prop
    have hI1 : IntegrableOn (fun u => |g u| * w u) (Ioi 0) :=
      Integrable.mono' (hhi.const_mul C₀) (hgm.abs.mul hwm).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hw0 u (le_of_lt hu)))]; exact hb_gh u (le_of_lt hu)))
    have hI2 : IntegrableOn (fun u => g u * w u) (Ioi 0) :=
      Integrable.mono' (hhi.const_mul C₀) (hgm.mul hwm).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
          rw [norm_mul, Real.norm_of_nonneg (hw0 u (le_of_lt hu)), Real.norm_eq_abs]; exact hb_gh u (le_of_lt hu)))
    have hLnorm : ‖∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-((σ : ℂ) + γ * I) * u) / (k.factorial : ℂ)‖ ≤
        ∫ u in Ioi (0 : ℝ), |g u| * w u := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_))
      have hu0 : 0 ≤ u := le_of_lt hu
      have hre : (-((σ : ℂ) + γ * I) * u).re = -σ * u := by simp
      simp only [w, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, hre,
        Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hu0]; ring
    have hMre : (∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-(σ : ℂ) * u) / (k.factorial : ℂ)).re =
        ∫ u in Ioi (0 : ℝ), g u * w u := by
      have : (fun u : ℝ => (g u : ℂ) * (u : ℂ) ^ k * cexp (-(σ : ℂ) * u) / (k.factorial : ℂ)) =
          fun u : ℝ => ((g u * w u : ℝ) : ℂ) := by funext u; dsimp [w]; push_cast; ring
      rw [this, integral_complex_ofReal, Complex.ofReal_re]
    set V := (1 + δ) * U
    have hsub : Icc U V ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le (by linarith) hu.1
    have hI3 : IntegrableOn (fun u => |g u| * w u + g u * w u) (Ioi 0) := hI1.add hI2
    have hsplit := integral_inter_add_sdiff (μ := volume) (s := Ioi (0 : ℝ)) (t := Icc U V) measurableSet_Icc hI3
    rw [inter_eq_right.mpr hsub, integral_add hI1 hI2] at hsplit
    have hst : 0 < σ - θ := by linarith
    have hstk : 0 < (σ - θ) ^ k := pow_pos hst k
    have hWinInt : ∫ u in Icc U V, (|g u| * w u + g u * w u) ≤
        2 * (1 / (σ - θ) ^ k) * Real.exp (η * U) := by
      have hconst_int : IntegrableOn (fun _ : ℝ => 2 * (1 / (σ - θ) ^ k) * |Cw|) (Icc U V) :=
        continuousOn_const.integrableOn_Icc
      have hmono : ∫ u in Icc U V, (|g u| * w u + g u * w u) ≤
          ∫ _u in Icc U V, 2 * (1 / (σ - θ) ^ k) * |Cw| := by
        refine setIntegral_mono_on (hI3.mono_set hsub) hconst_int measurableSet_Icc fun u hu => ?_
        have hu0 : 0 ≤ u := le_of_lt (hsub hu)
        have hexpu_mem : Real.exp u ∈ Set.Icc Y (Y ^ lam) := by
          refine ⟨?_, ?_⟩
          · rw [← Real.exp_log hYpos]; exact Real.exp_le_exp.mpr hu.1
          · rw [Real.rpow_def_of_pos hYpos, Real.exp_le_exp]
            dsimp [V, U, δ] at hu; linarith [hu.2]
        have hgu : g u ≤ |Cw| * Real.exp (θ * u) := by
          calc g u ≤ Cw * Real.exp u ^ θ := hbY (Real.exp u) hexpu_mem
            _ ≤ |Cw| * Real.exp u ^ θ := mul_le_mul_of_nonneg_right (le_abs_self Cw) (by positivity)
            _ = |Cw| * Real.exp (θ * u) := by rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm u θ]
        have h2gu : |g u| + g u ≤ 2 * (|Cw| * Real.exp (θ * u)) := by
          have hnn : 0 ≤ |Cw| * Real.exp (θ * u) := by positivity
          rcases abs_cases (g u) with hc | hc <;> linarith [hc.1]
        have hw_le : w u ≤ 1 / (σ - θ) ^ k * Real.exp (-θ * u) := by
          have h6 : w u = (u ^ k * Real.exp (-(σ - θ) * u) / (k.factorial : ℝ)) * Real.exp (-θ * u) := by
            dsimp [w]; rw [show -σ * u = -(σ - θ) * u + -θ * u by ring, Real.exp_add]; ring
          rw [h6]; exact mul_le_mul_of_nonneg_right (kernel_max_gen k hst hu0) (Real.exp_pos _).le
        calc |g u| * w u + g u * w u = (|g u| + g u) * w u := by ring
          _ ≤ (2 * (|Cw| * Real.exp (θ * u))) * (1 / (σ - θ) ^ k * Real.exp (-θ * u)) :=
              mul_le_mul h2gu hw_le (hw0 u hu0) (by positivity)
          _ = 2 * (1 / (σ - θ) ^ k) * |Cw| * (Real.exp (θ * u) * Real.exp (-θ * u)) := by ring
          _ = 2 * (1 / (σ - θ) ^ k) * |Cw| := by
              rw [← Real.exp_add, show θ * u + -θ * u = 0 by ring, Real.exp_zero, mul_one]
      refine hmono.trans ?_
      rw [MeasureTheory.setIntegral_const]
      simp only [MeasureTheory.Measure.real, Real.volume_Icc, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (by dsimp [V]; nlinarith)]
      have hv_sub : V - U = δ * U := by dsimp [V]; ring
      rw [hv_sub]
      have hU_eta : |Cw| * δ * U ≤ Real.exp (η * U) := by
        have hl := Real.log_le_rpow_div hYpos.le h2
        have hp : 0 ≤ Y ^ (η / 2) := by positivity
        calc |Cw| * δ * U ≤ |Cw| * δ * (Y ^ (η / 2) / (η / 2)) := mul_le_mul_of_nonneg_left hl (by positivity)
          _ = ((|Cw| * δ) / (η / 2)) * Y ^ (η / 2) := by ring
          _ ≤ Y ^ (η / 2) * Y ^ (η / 2) := mul_le_mul_of_nonneg_right hpow_eta hp
          _ = Y ^ η := by rw [← Real.rpow_add hYpos]; congr 1; ring
          _ = Real.exp (η * U) := by rw [Real.rpow_def_of_pos hYpos, mul_comm]
      calc (δ * U) * (2 * (1 / (σ - θ) ^ k) * |Cw|) = 2 * (1 / (σ - θ) ^ k) * (|Cw| * δ * U) := by ring
        _ ≤ 2 * (1 / (σ - θ) ^ k) * Real.exp (η * U) := mul_le_mul_of_nonneg_left hU_eta (by positivity)
    have hTailInt : ∫ u in Ioi (0 : ℝ) \ Icc U V, (|g u| * w u + g u * w u) ≤
        2 * C₀ * ∫ u in Ioi (0 : ℝ) \ Icc U V, h u := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hI3.mono_set sdiff_subset) ((hhi.mono_set sdiff_subset).const_mul _)
        (measurableSet_Ioi.diff measurableSet_Icc) fun u hu => ?_
      have hu0 : 0 ≤ u := le_of_lt hu.1
      linarith [hb_gh u hu0, mul_le_mul_of_nonneg_right (le_abs_self (g u)) (hw0 u hu0)]
    have hexp1 : 1 ≤ Real.exp (η * U) := Real.one_le_exp (by positivity)
    have h2 : Ct / σ ^ k ≤ |Ct| * Real.exp (η * U) / (σ - θ) ^ k :=
      div_le_div₀ (by positivity) ((le_abs_self Ct).trans (le_mul_of_one_le_right (abs_nonneg Ct) hexp1))
        hstk (pow_le_pow_left₀ hst.le (by linarith) k)
    have h3 := mul_le_mul_of_nonneg_left (hk'.trans h2) (by positivity : 0 ≤ 2 * C₀)
    have h4 : (2 + 2 * C₀ * |Ct|) * Real.exp (η * U) / (σ - θ) ^ k =
        2 * (1 / (σ - θ) ^ k) * Real.exp (η * U) + 2 * C₀ * (|Ct| * Real.exp (η * U) / (σ - θ) ^ k) := by ring
    rw [hMre]; linarith
  have hs₀Z : s₀ ∈ zetaZeros := ⟨hθ.trans hs₀, hz₀⟩
  have hre_pos : ∀ {z w : ℂ} {r : ℝ}, r ≤ z.re → w ∈ Metric.ball z r → 0 < w.re := fun {z w r} hr hw => by
    have h1 : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    have h2 := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at h2
    linarith [(abs_lt.mp (h2.trans_lt h1)).1]
  rcases landau_dichotomy_gen hP.iso hle hθ (by linarith) hs₀Z hs₀ with
    ⟨D, hD, hfree, ρ₁, h₁, hρ₁⟩ | ⟨β, hβZ, hβ, r, hr1, hr2, huniq⟩
  · obtain ⟨γ, ρ, hρ, r, hr1, hr2, huniq⟩ := landau_nearest_gen hP.iso hle (by linarith : D < σ) h₁ hρ₁
    obtain ⟨c, hc, -, hp⟩ := hP.pole ρ hρ
    set z : ℂ := (σ : ℂ) + γ * I
    have hzre : z.re = σ := by simp [z]
    have hne : ρ ≠ z := fun h => lt_irrefl σ (by have := hle ρ hρ; rwa [h, hzre] at this)
    set d := ‖z - ρ‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hball : ρ ∈ Metric.ball z r := by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hr1
    have hdiff : DifferentiableOn ℂ Φ (Metric.ball z r \ {ρ}) :=
      hP.diff.mono fun w ⟨hw, hw'⟩ => ⟨hre_pos (by rw [hzre]; linarith) hw, fun hZ => hw' (huniq w hZ hw)⟩
    have hdiff' : DifferentiableOn ℂ Φ (Metric.ball (σ : ℂ) D) :=
      hP.diff.mono fun w hw => ⟨hre_pos (by rw [Complex.ofReal_re]; linarith) hw, fun hZ => hfree w hZ hw⟩
    obtain ⟨M, hM⟩ := landau_pole_asym_gen (r' := (d + r) / 2) hball hne hdiff hp (by linarith) (by linarith)
    obtain ⟨M', hM'⟩ := landau_cauchy_gen (r' := (d + r) / 2) hdiff' (by linarith) (by linarith)
    refine landau_contra_gen (c := ‖c‖ / d) (d := d) (e := (d + r) / 2) (E := σ - θ) (M := M + M')
      (C := 2 + 2 * C₀ * |Ct|) (div_pos (norm_pos_iff.mpr hc) hd) hd (by linarith) (by linarith) fun η hη U₀ => ?_
    obtain ⟨U, hU, k, hk, hb⟩ := hkey η hη U₀
    refine ⟨U, hU, k, hk, ?_⟩
    have h1 := hb γ; have h2 := hM k; have h3 := hM' k
    have h4 : ‖c / (z - ρ) ^ (k + 1)‖ = ‖c‖ / d / d ^ k := by rw [norm_div, norm_pow, pow_succ', div_div]
    have h5 : ‖(-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)‖ =
        ‖iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)‖ := by
      rw [mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h6 := (abs_le.mp (Complex.abs_re_le_norm ((-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)))).1
    have h7 := norm_sub_norm_le (c / (z - ρ) ^ (k + 1)) ((-1) ^ k * iteratedDeriv k Φ z / (k.factorial : ℂ))
    rw [norm_sub_rev] at h7; rw [add_div]; linarith
  · obtain ⟨c, -, hc, hp⟩ := hP.pole β hβZ
    obtain ⟨hc1, _⟩ := hc (Complex.ofReal_im β)
    have hd : 0 < σ - β := by have := hle β hβZ; rw [Complex.ofReal_re] at this; linarith
    have hne : (β : ℂ) ≠ (σ : ℂ) := fun h => by
      have h' : β = σ := Complex.ofReal_injective h; linarith
    have hball : (β : ℂ) ∈ Metric.ball (σ : ℂ) r := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hd]; exact hr1
    have hdiff : DifferentiableOn ℂ Φ (Metric.ball (σ : ℂ) r \ {(β : ℂ)}) :=
      hP.diff.mono fun w ⟨hw, hw'⟩ => ⟨hre_pos (by rw [Complex.ofReal_re]; linarith) hw, fun hZ => hw' (huniq w hZ hw)⟩
    obtain ⟨M, hM⟩ := landau_pole_asym_gen (r' := (σ - β + r) / 2) hball hne hdiff hp (by linarith) (by linarith)
    refine landau_contra_gen (c := c.re / (σ - β)) (d := σ - β) (e := (σ - β + r) / 2) (E := σ - θ)
      (M := M) (C := 2 + 2 * C₀ * |Ct|) (div_pos hc1 hd) hd (by linarith) (by linarith) fun η hη U₀ => ?_
    obtain ⟨U, hU, k, hk, hb⟩ := hkey η hη U₀
    refine ⟨U, hU, k, hk, ?_⟩
    have h1 := hb 0; have h2 := hM k
    have h4 : (c / ((σ : ℂ) - β) ^ (k + 1)).re = c.re / (σ - β) / (σ - β) ^ k := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.div_ofReal_re, pow_succ', div_div]
    have h6 := (abs_le.mp (Complex.abs_re_le_norm
      ((-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ) - c / ((σ : ℂ) - β) ^ (k + 1)))).1
    rw [Complex.sub_re, h4] at h6
    have h7 := norm_nonneg ((-1) ^ k * iteratedDeriv k Φ ((σ : ℂ) + (0 : ℝ) * I) / (k.factorial : ℂ))
    linarith

/-- **Theorem 1B (Generalized $\lambda$-Window RH Equivalence for ALL $\lambda > 1$):** -/
theorem RH_iff_oneSidedWindowsLambda {lam : ℝ} (hlam : 1 < lam) :
    RiemannHypothesis ↔ OneSidedWindowsLambda lam Gz := by
  constructor
  · intro hRH θ hθhalf _
    obtain ⟨M, _, hM⟩ := RH_iff_Gz_rpow_bound.mp hRH (θ - 1 / 2) (by linarith)
    refine ⟨M, fun Y₀ => ⟨max Y₀ 1, le_max_left _ _, fun y hy => ?_⟩⟩
    have hy1 : 1 ≤ y := (le_max_right Y₀ 1).trans hy.1
    have h1 := (le_abs_self (Gz y)).trans (hM y hy1)
    rwa [show 1 / 2 + (θ - 1 / 2) = θ by ring] at h1
  · intro hWin
    apply rh_of_right
    intro s hs hs1
    obtain ⟨θ, hθhalf, hθmin⟩ := exists_between (lt_min hs (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨Cw, hCw⟩ := hWin θ hθhalf (hθmin.trans_le (min_le_right _ _))
    exact zeta_zeroFree_of_lambda_windows hlam (by linarith) (hθmin.trans_le (min_le_right _ _)) hCw
      s (hθmin.trans_le (min_le_left _ _)) hs1

/-- **Theorem 1C (Automatic Window Bootstrapping across ALL $\lambda_1, \lambda_2 > 1$):**
A one-sided ceiling on arbitrarily narrow polynomial windows `[Y, Y^{1+δ}]` automatically
bootstraps to any wider window `[Y, Y^{λ₂}]` (and to global two-sided `|Gz y| ≪ y^{1/2+ε}`)! -/
theorem oneSidedWindowsLambda_equiv {lam₁ lam₂ : ℝ} (h₁ : 1 < lam₁) (h₂ : 1 < lam₂) :
    OneSidedWindowsLambda lam₁ Gz ↔ OneSidedWindowsLambda lam₂ Gz :=
  (RH_iff_oneSidedWindowsLambda h₁).symm.trans (RH_iff_oneSidedWindowsLambda h₂)

/-- **Corollary 1D:** Any fixed $\lambda > 1$ one-sided window bound yields the COMPLETE sharp
prime-counting suite (`|Gz y|`, `|ψ(x)-x|`, `|θ(x)-x|`, `|π(x)-li(x)|`, PNT for `ψ, θ, π`,
and short-interval primes in `(x, x + x^(1/2 + ε)]`). -/
theorem primeCounting_suite_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam Gz) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |Gz y| ≤ M * y ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε)) ∧
    Tendsto (fun x : ℝ => chebyshevPsi x / x) atTop (nhds 1) ∧
    Tendsto (fun x : ℝ => chebyshevTheta x / x) atTop (nhds 1) ∧
    Tendsto (fun x : ℝ => primeCountingReal x / (x / Real.log x)) atTop (nhds 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε)) := by
  have hRH : RiemannHypothesis := (RH_iff_oneSidedWindowsLambda hlam).mpr hWin
  exact ⟨RH_iff_Gz_rpow_bound.mp hRH,
         RH_implies_chebyshevPsi_bound hRH,
         RH_implies_chebyshevTheta_bound hRH,
         RH_implies_primeCounting_sub_li_bound hRH,
         RH_implies_PNT_psi hRH,
         RH_implies_PNT_theta hRH,
         RH_implies_PNT_pi hRH,
         RH_implies_short_interval_prime hRH⟩

/-- Backward-compatible alias for the two primary prime-counting bounds. -/
theorem sharp_primeCounting_of_lambda_windows {lam : ℝ} (hlam : 1 < lam)
    (hWin : OneSidedWindowsLambda lam Gz) (ε : ℝ) (hε : 0 < ε) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε)) :=
  ⟨(primeCounting_suite_of_lambda_windows hlam hWin).2.1 ε hε,
   (primeCounting_suite_of_lambda_windows hlam hWin).2.2.2.1 ε hε⟩

/-! ==========================================================================
## Part 2. Glued-Chain Cost-Exponent Trade-Off $\alpha^*(\gamma) = \gamma/(1+\gamma)$ & Quasi-RH Transfer
========================================================================== -/

/-- **Theorem 2A (Exact Minimax Balance of a Glued Chain with Cost Exponent $\gamma > 0$):**
Choosing chain length $m^* = x^{1/(1+\gamma)}$ equalizes the splitting error $x / m^*$ and
conductor/Arakelov amplification $(m^*)^\gamma$ at the exact sharp value $x^{\gamma/(1+\gamma)}$. -/
theorem glued_chain_gamma_optimal {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    let m := x ^ (1 / (1 + γ))
    x / m = x ^ (γ / (1 + γ)) ∧ m ^ γ = x ^ (γ / (1 + γ)) := by
  intro m
  have h1γ : (1 + γ) ≠ 0 := by linarith
  constructor
  · have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    conv_lhs => rw [h1]
    rw [← Real.rpow_sub hx]
    congr 1; field_simp; ring
  · rw [← Real.rpow_mul hx.le]
    congr 1; field_simp

/-- **Theorem 2B (Minimax Lower Bound — No Chain Length Can Beat $x^{\gamma/(1+\gamma)}$):** -/
theorem glued_chain_gamma_lower_bound {γ x m : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hm : 0 < m) :
    x ^ (γ / (1 + γ)) ≤ max (x / m) (m ^ γ) := by
  by_cases hle : m ≤ x ^ (1 / (1 + γ))
  · refine le_trans ?_ (le_max_left _ _)
    have hopt := (glued_chain_gamma_optimal hγ hx).1
    rw [← hopt]
    exact div_le_div_of_nonneg_left hx.le hm hle
  · push Not at hle
    refine le_trans ?_ (le_max_right _ _)
    have hopt := (glued_chain_gamma_optimal hγ hx).2
    rw [← hopt]
    exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hx _).le hle.le hγ.le

/-- **Theorem 2B' (Uniqueness of the Minimax Optimizer `m* = x^(1/(1+γ))`):** -/
theorem glued_chain_gamma_unique {γ x m : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hm : 0 < m)
    (hmin : max (x / m) (m ^ γ) = x ^ (γ / (1 + γ))) :
    m = x ^ (1 / (1 + γ)) := by
  set mstar := x ^ (1 / (1 + γ))
  have hopt := glued_chain_gamma_optimal hγ hx
  have hle1 : x / m ≤ x / mstar := by rw [hopt.1, ← hmin]; exact le_max_left _ _
  have hle2 : m ^ γ ≤ mstar ^ γ := by rw [hopt.2, ← hmin]; exact le_max_right _ _
  have hmstar_pos : 0 < mstar := Real.rpow_pos_of_pos hx _
  have hm_ge : mstar ≤ m := by
    have h1 := (div_le_div_iff₀ hm hmstar_pos).mp hle1
    nlinarith
  have hm_le : m ≤ mstar := by
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hle2 (Real.rpow_lt_rpow hmstar_pos.le hgt hγ)
  exact le_antisymm hm_le hm_ge

/-- **Theorem 2C (Exact Square-Root Barrier for Linear-or-Worse Arakelov Cost $\gamma \ge 1$):** -/
theorem glued_chain_sqrt_barrier {γ : ℝ} (hγ : 1 ≤ γ) :
    (1 : ℝ) / 2 ≤ γ / (1 + γ) ∧ (γ / (1 + γ) = 1 / 2 ↔ γ = 1) := by
  have hpos : 0 < 1 + γ := by linarith
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
  · constructor
    · intro h; rw [div_eq_div_iff hpos.ne' (by norm_num)] at h; linarith
    · intro h; subst h; norm_num

/-- **Theorem 2D (Quasi-RH Transfer for ALL $\gamma > 0$ and Arbitrary Real $K$):**
Suppose a glued-chain family of cost exponent $\gamma > 0$ and arbitrary real constant $K$
supplies cofinal $\lambda$-windows ($\lambda > 1$) with
`Gz y ≤ K * max (y / m) (m ^ γ) * y ^ ε` at the minimax choice `m = y ^ (1 / (1 + γ))`.
Then $\zeta(s) \neq 0$ for all $\operatorname{Re}(s) > \gamma / (1 + \gamma)$ ($s \neq 1$). -/
theorem quasiRH_zeroFree_of_gamma_chain {lam γ K : ℝ} (hlam : 1 < lam) (hγ : 0 < γ)
    (hChain : ∀ ε : ℝ, 0 < ε → ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
      ∀ y ∈ Set.Icc Y (Y ^ lam), 1 ≤ y →
        let m := y ^ (1 / (1 + γ))
        Gz y ≤ K * max (y / m) (m ^ γ) * y ^ ε) :
    ∀ s : ℂ, γ / (1 + γ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1
  have hα_pos : 0 < γ / (1 + γ) := div_pos hγ (by linarith)
  have hα_lt1 : γ / (1 + γ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨θ, hαθ, hθmin⟩ := exists_between (lt_min hs hα_lt1)
  have hθ1 : θ < 1 := hθmin.trans_le (min_le_right _ _)
  have hθs : θ < s.re := hθmin.trans_le (min_le_left _ _)
  set ε : ℝ := θ - γ / (1 + γ)
  have hε : 0 < ε := sub_pos.mpr hαθ
  refine zeta_zeroFree_of_lambda_windows hlam (hα_pos.trans hαθ) hθ1 (Cw := K) ?_ s hθs hs1
  intro Y₀
  obtain ⟨Y, hY, hbd⟩ := hChain ε hε (max Y₀ 1)
  refine ⟨Y, (le_max_left Y₀ 1).trans hY, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := ((le_max_right Y₀ 1).trans hY).trans hy.1
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hopt := glued_chain_gamma_optimal hγ hy0
  have hstep := hbd y hy hy1
  dsimp only at hstep
  rw [hopt.1, hopt.2, max_self, mul_assoc, ← Real.rpow_add hy0] at hstep
  have hexp : γ / (1 + γ) + ε = θ := by dsimp [ε]; ring
  rwa [hexp] at hstep

/-- **Corollary 2E (`RiemannHypothesis` at $\gamma = 1$ for ANY $\lambda > 1$ and ANY constant $K$):** -/
theorem RH_of_gamma_one_chain {lam K : ℝ} (hlam : 1 < lam)
    (hChain : ∀ ε : ℝ, 0 < ε → ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
      ∀ y ∈ Set.Icc Y (Y ^ lam), 1 ≤ y →
        let m := y ^ (1 / (1 + (1 : ℝ)))
        Gz y ≤ K * max (y / m) (m ^ (1 : ℝ)) * y ^ ε) :
    RiemannHypothesis := by
  apply rh_of_right
  intro s hs hs1
  exact quasiRH_zeroFree_of_gamma_chain hlam one_pos hChain s (by norm_num; linarith) hs1

/-! ==========================================================================
## Part 3. Sharp Phase Transition at $\lambda = 1$ (Failure of Localization on $[Y, cY]$)
========================================================================== -/

private lemma prod_one_sub_div_ge (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, r ≤ k →
      1 - ((r * (r - 1) : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (k : ℝ)) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hrk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : 1 - ((r * (r - 1) : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (k : ℝ)) :=
      ih (Nat.le_of_succ_le hrk)
    have hfac_nn : 0 ≤ 1 - (r : ℝ) / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk0]; exact_mod_cast Nat.le_of_succ_le hrk
    rw [Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right h1 hfac_nn
    refine le_trans ?_ hmul
    have hnat : ((r + 1) * r : ℕ) = r * (r - 1) + 2 * r := by
      cases r with
      | zero => simp
      | succ t => simp; ring
    have hcast : (((r + 1) * r : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) + 2 * (r : ℝ) := by
      exact_mod_cast hnat
    simp only [Nat.add_sub_cancel]
    rw [hcast]
    have hterm_nn : 0 ≤ ((r * (r - 1) : ℕ) : ℝ) / (2 * (k : ℝ)) * ((r : ℝ) / (k : ℝ)) := by positivity
    have hid : (1 - ((r * (r - 1) : ℕ) : ℝ) / (2 * (k : ℝ))) * (1 - (r : ℝ) / (k : ℝ)) =
        1 - (((r * (r - 1) : ℕ) : ℝ) + 2 * (r : ℝ)) / (2 * (k : ℝ)) +
        ((r * (r - 1) : ℕ) : ℝ) / (2 * (k : ℝ)) * ((r : ℝ) / (k : ℝ)) := by
      field_simp; ring
    linarith

private lemma falling_factorial_prod (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, r ≤ k →
      (k.factorial : ℝ) / (((k - r).factorial : ℝ) * (k : ℝ) ^ r) =
        ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (k : ℝ)) := by
  intro r
  induction r with
  | zero => intro _; simp [Nat.factorial_ne_zero]
  | succ r ih =>
    intro hrk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hrk' : r ≤ k := Nat.le_of_succ_le hrk
    have hkr : k - r = (k - (r + 1)) + 1 := by omega
    rw [Finset.prod_range_succ, ← ih hrk']
    have hfac : ((k - r).factorial : ℝ) = ((k - r : ℕ) : ℝ) * ((k - (r + 1)).factorial : ℝ) := by
      have hkrR : ((k - (r + 1) : ℕ) : ℝ) + 1 = ((k - r : ℕ) : ℝ) := by exact_mod_cast hkr.symm
      conv_lhs => rw [hkr, Nat.factorial_succ]
      push_cast; rw [hkrR]
    have hsub_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk'
    have hfac_ne : ((k - (r + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hkr_ne : ((k - r : ℕ) : ℝ) ≠ 0 := by
      have : 0 < k - r := by omega
      exact_mod_cast this.ne'
    rw [hfac, pow_succ]
    have h1 : 1 - (r : ℝ) / (k : ℝ) = ((k - r : ℕ) : ℝ) / (k : ℝ) := by
      rw [hsub_cast]; field_simp
    rw [h1]
    field_simp

/-- **Elementary Poisson-Peak Bound:** For every `k ≥ 1`, `k^k * exp(-k) / k! ≤ 2 / √k`. -/
theorem poisson_peak_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ k * Real.exp (-(k : ℝ)) / (k.factorial : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set m := Nat.sqrt k
  have hm2 : m * m ≤ k := Nat.sqrt_le k
  have hm_lt : k < (m + 1) * (m + 1) := Nat.lt_succ_sqrt k
  have hm_le_k : m ≤ k := le_trans (Nat.le_mul_self m) hm2
  -- Each Poisson term at `k - r` (for `0 ≤ r ≤ m`) is at least half the peak term at `k`.
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (1 / 2 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ (k : ℝ) ^ (k - r) / ((k - r).factorial : ℝ) := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrk : r ≤ k := hrm.trans hm_le_k
    have hrr : r * (r - 1) ≤ k := by
      calc r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
        _ ≤ m * m := Nat.mul_le_mul hrm hrm
        _ ≤ k := hm2
    have hprod_ge : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (k : ℝ)) := by
      have h1 := prod_one_sub_div_ge k hk r hrk
      have h2 : ((r * (r - 1) : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hrr' : ((r * (r - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrr
        linarith
      linarith
    rw [← falling_factorial_prod k hk r hrk] at hprod_ge
    have hpow_split : (k : ℝ) ^ k = (k : ℝ) ^ (k - r) * (k : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrk]
    have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hfacr_pos : (0 : ℝ) < (k - r).factorial := by exact_mod_cast Nat.factorial_pos (k - r)
    have hkr_pos : (0 : ℝ) < (k : ℝ) ^ r := pow_pos hk0 r
    have hratio : (k : ℝ) ^ (k - r) / ((k - r).factorial : ℝ) =
        ((k.factorial : ℝ) / (((k - r).factorial : ℝ) * (k : ℝ) ^ r)) * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [hpow_split]; field_simp
    rw [hratio]
    exact mul_le_mul_of_nonneg_right hprod_ge (by positivity)
  -- Sum over `r ∈ range (m + 1)` and inject into `∑ j ∈ range (k + 1), k^j / j! ≤ exp k`.
  have hsum_half : ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ))) ≤
      ∑ r ∈ Finset.range (m + 1), (k : ℝ) ^ (k - r) / ((k - r).factorial : ℝ) := by
    calc ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ)))
        = ∑ _r ∈ Finset.range (m + 1), (1 / 2 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range (m + 1), (k : ℝ) ^ (k - r) / ((k - r).factorial : ℝ) :=
            Finset.sum_le_sum hterm
  have hsum_le_all : ∑ r ∈ Finset.range (m + 1), (k : ℝ) ^ (k - r) / ((k - r).factorial : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) := by
    have hinj : Set.InjOn (fun r => k - r) (Finset.range (m + 1) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : a ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans hm_le_k
      have hb' : b ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans hm_le_k
      omega
    have himg : (Finset.range (m + 1)).image (fun r => k - r) ⊆ Finset.range (k + 1) := by
      intro j hj
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k r))
    rw [← Finset.sum_image (f := fun j => (k : ℝ) ^ j / (j.factorial : ℝ)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
  have hsum_le_exp : ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg hk0.le (k + 1)
  have hsqrt_lt : Real.sqrt (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [sq]; exact_mod_cast hm_lt.le⟩
  have hmain : Real.sqrt (k : ℝ) * ((1 / 2 : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ))) ≤ Real.exp (k : ℝ) :=
    (mul_le_mul_of_nonneg_right hsqrt_lt (by positivity)).trans (hsum_half.trans (hsum_le_all.trans hsum_le_exp))
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hk0)]
  have hexp_inv : Real.exp (-(k : ℝ)) = (Real.exp (k : ℝ))⁻¹ := Real.exp_neg (k : ℝ)
  rw [hexp_inv]
  have h1 : (k : ℝ) ^ k * (Real.exp (k : ℝ))⁻¹ / (k.factorial : ℝ) * Real.sqrt (k : ℝ) =
      (Real.sqrt (k : ℝ) * ((k : ℝ) ^ k / (k.factorial : ℝ))) / Real.exp (k : ℝ) := by ring
  rw [h1, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Pointwise global ceiling on the Erlang($k+1, \sigma$) probability density: `p_{k,σ}(u) ≤ 2 σ / √k`. -/
theorem erlang_density_le_peak (k : ℕ) (hk : 1 ≤ k) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    erlangDensity k σ u ≤ 2 * σ / Real.sqrt (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set x := σ * u
  have hx0 : 0 ≤ x := mul_nonneg hσ.le hu
  -- Elementary mode inequality: `x^k * exp(-x) ≤ k^k * exp(-k)` from `x / k ≤ exp(x / k - 1)`.
  have hmode : x ^ k * Real.exp (-x) ≤ (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    have h1 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (x / (k : ℝ) - 1)]
    have h2 : (x / (k : ℝ)) ^ k ≤ Real.exp (x - (k : ℝ)) := by
      calc (x / (k : ℝ)) ^ k ≤ (Real.exp (x / (k : ℝ) - 1)) ^ k :=
            pow_le_pow_left₀ (div_nonneg hx0 hk0.le) h1 k
        _ = Real.exp ((k : ℝ) * (x / (k : ℝ) - 1)) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (x - (k : ℝ)) := by congr 1; field_simp
    rw [div_pow, div_le_iff₀ (pow_pos hk0 k)] at h2
    calc x ^ k * Real.exp (-x) ≤ (Real.exp (x - (k : ℝ)) * (k : ℝ) ^ k) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (k : ℝ) ^ k * (Real.exp (x - (k : ℝ)) * Real.exp (-x)) := by ring
      _ = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
  dsimp [erlangDensity]
  calc σ * (x ^ k * Real.exp (-σ * u) / (k.factorial : ℝ))
      = σ * (x ^ k * Real.exp (-x) / (k.factorial : ℝ)) := by
          rw [show -σ * u = -x by dsimp [x]; ring]
    _ ≤ σ * ((k : ℝ) ^ k * Real.exp (-(k : ℝ)) / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmode (by positivity)) hσ.le
    _ ≤ σ * (2 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left (poisson_peak_le k hk) hσ.le
    _ = 2 * σ / Real.sqrt (k : ℝ) := by ring

/-- **Theorem 3A (Quantitative Failure of Erlang Localization on Fixed Multiplicative Windows `[Y, c Y]`):**
On log-scale `u = log y`, a fixed multiplicative window `[Y, c Y]` has constant width `L = log c`.
The total probability mass captured inside `[U, U + L]` by the Erlang($k+1, \sigma$) Landau kernel
is at most `2 * L * σ / √k` for every `U ≥ 0`, `k ≥ 1`. -/
theorem multiplicative_window_kernel_mass_le (k : ℕ) (hk : 1 ≤ k) {σ U L : ℝ}
    (hσ : 0 < σ) (hU : 0 ≤ U) (hL : 0 ≤ L) :
    ∫ u in Icc U (U + L), erlangDensity k σ u ≤ 2 * L * σ / Real.sqrt (k : ℝ) := by
  have hint_er : IntegrableOn (erlangDensity k σ) (Icc U (U + L)) :=
    (Continuous.continuousOn (by unfold erlangDensity; fun_prop)).integrableOn_Icc
  have hint_c : IntegrableOn (fun _ : ℝ => 2 * σ / Real.sqrt (k : ℝ)) (Icc U (U + L)) :=
    continuousOn_const.integrableOn_Icc
  have hmono : ∫ u in Icc U (U + L), erlangDensity k σ u ≤
      ∫ _u in Icc U (U + L), (2 * σ / Real.sqrt (k : ℝ)) :=
    setIntegral_mono_on hint_er hint_c measurableSet_Icc fun u hu =>
      erlang_density_le_peak k hk hσ (hU.trans hu.1)
  refine hmono.trans ?_
  rw [MeasureTheory.setIntegral_const]
  simp only [MeasureTheory.Measure.real, Real.volume_Icc, smul_eq_mul]
  rw [show U + L - U = L by ring, ENNReal.toReal_ofReal hL]
  ring_nf; exact le_rfl

/-- **Theorem 3B (Fixed-Rate Erlang Obstruction on Any Sub-$\sqrt{k}$ Log-Width Window Sequence):**
For ANY fixed rate `σ > 0` and ANY nonnegative window sequence `[U(k), U(k) + L(k)]` whose
log-width satisfies `L(k) / √k → 0` (covering ALL fixed multiplicative windows `[Y, c Y]` and all
sub-square-root windows `[Y, Y · exp((log Y)^β)]` with `β < 1/2`), the unweighted Erlang($k+1,\sigma$)
mass captured inside `[U(k), U(k) + L(k)]` tends to `0`. -/
theorem sub_sqrt_window_kernel_mass_vanishes {σ : ℝ} (hσ : 0 < σ)
    (U L : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k) (hL : ∀ k, 0 ≤ L k)
    (hsub : Tendsto (fun k : ℕ => L k / Real.sqrt (k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ∫ u in Icc (U k) (U k + L k), erlangDensity k σ u) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun k : ℕ => 2 * L k * σ / Real.sqrt (k : ℝ)) ?_ ?_ ?_
  · filter_upwards with k
    exact setIntegral_nonneg measurableSet_Icc fun u hu => by
      dsimp [erlangDensity]
      have hu0 : 0 ≤ u := (hU k).trans hu.1
      positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact multiplicative_window_kernel_mass_le k hk hσ (hU k) (hL k)
  · have hmul : Tendsto (fun k : ℕ => (2 * σ) * (L k / Real.sqrt (k : ℝ))) atTop (𝓝 0) := by
      simpa using hsub.const_mul (2 * σ)
    exact hmul.congr fun k => by ring

/-- **Corollary 3C (Fixed Multiplicative Windows `[Y, c Y]`):**
Specializing `L(k) ≡ L = log c ≥ 0` immediately gives vanishing fixed-rate Erlang mass. -/
theorem multiplicative_window_kernel_mass_vanishes {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k) :
    Tendsto (fun k : ℕ => ∫ u in Icc (U k) (U k + L), erlangDensity k σ u) atTop (𝓝 0) := by
  refine sub_sqrt_window_kernel_mass_vanishes hσ U (fun _ => L) hU (fun _ => hL) ?_
  have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun k : ℕ => L * (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 (L * 0)) :=
    (tendsto_inv_atTop_zero.comp hsqrt).const_mul L
  simpa [div_eq_mul_inv] using hinv

#print axioms erlang_density_integral_one
#print axioms landau_tails_general
#print axioms zeta_zeroFree_of_lambda_windows
#print axioms RH_iff_oneSidedWindowsLambda
#print axioms oneSidedWindowsLambda_equiv
#print axioms primeCounting_suite_of_lambda_windows
#print axioms sharp_primeCounting_of_lambda_windows
#print axioms glued_chain_gamma_optimal
#print axioms glued_chain_gamma_lower_bound
#print axioms glued_chain_gamma_unique
#print axioms glued_chain_sqrt_barrier
#print axioms quasiRH_zeroFree_of_gamma_chain
#print axioms RH_of_gamma_one_chain
#print axioms poisson_peak_le
#print axioms erlang_density_le_peak
#print axioms multiplicative_window_kernel_mass_le
#print axioms sub_sqrt_window_kernel_mass_vanishes
#print axioms multiplicative_window_kernel_mass_vanishes

end AlpogeGeneralizedWindows

end
