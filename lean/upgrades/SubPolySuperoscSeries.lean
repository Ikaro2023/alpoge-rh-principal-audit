import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper 2, Proposition 6.5 (`prop:superosc-series`): Inductive Superoscillation Block Series and Meromorphic Laplace Transform with Unattained Pole Supremum `1` (`SubPolySuperoscSeries.lean`)

Standalone, pure-Mathlib, 5-checker-verifiable Lean 4.33.1 formalization of **Proposition 6.5**
(`prop:superosc-series`) from Paper 2, upgrading it from Tier (C) to Tier (A).

## Main Theorems Proved (Zero `sorry`, Only `[propext, Classical.choice, Quot.sound]`)

Given ANY width function `W : ℝ → ℝ` with `∀ U > 0, 0 < W U` and `W(U) = o(U)` as `U → +∞`:
1. **Superoscillation Polynomial Machinery:**
   - `superoscillation_exact_remainder`, `superoscillation_arc_bound`: for `N ≥ 1`, `‖z‖ = 1`, `‖1 - z‖ ≤ 1/2`,
     `‖P_{N, 5N}(z) - 1‖ ≤ (1/4) * (729/1024)^N` and `Re(P_{N, 5N}(z)) > 1/2`.
   - `superoscPoly5_monomial_expansion`, `superoscCoeff_ne_zero`, `superoscCoeff_abs_sum_le`:
     exact expansion `P_{L, 5L}(z) = ∑_{k=0}^{5L} c_{L,k} z^{L+k}` with every `c_{L,k} ≠ 0` and
     `∑_{k=0}^{5L} |c_{L,k}| ≤ 2^{11 L}`.
2. **Inductive Sequence Construction (`exists_admissibleSeq`):**
   - Constructs `U : ℕ → ℝ` with `1 ≤ U 0`, `∀ n, 2 * U n ≤ U (n + 1)` satisfying all block
     dominance and separation conditions.
3. **All Four Conclusions of Proposition 6.5 (`prop_6_5_superosc_series`):**
   - **(1) Absolute convergence on `[0, ∞)`:** `∀ u ≥ 0, Summable (fun n => ‖blockF W n (U n) u‖)`.
   - **(2) Global exponential bound:** `∀ u ≥ 0, |gStar W U u| ≤ Real.exp u`.
   - **(3) Window nonpositivity:** `∀ n, ∀ u ∈ Set.Icc (U n) (U n + W (U n)), gStar W U u ≤ 0`.
   - **(4) Meromorphic Laplace transform with exact simple poles & unattained supremum `1`:**
     - `laplace_gStar_eq_FStar`: for all `s : ℂ` with `1 < s.re`,
       `∫ u in Set.Ioi (0 : ℝ), ((gStar W U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) = FStar W U s`.
     - `FStar_differentiableOn_compl_poles`: `DifferentiableOn ℂ (FStar W U) (poleSet W U)ᶜ`.
     - `FStar_simple_pole_of_mem_poleSet`: every `ρ ∈ poleSet W U` is an exact simple pole with
       nonzero residue `∃ r ≠ 0, Tendsto (fun s => (s - ρ) * FStar W U s) (nhdsWithin ρ {ρ}ᶜ) (𝓝 r)`.
     - `poleSet_re_lt_one` & `poleSet_re_isLUB_one`: `∀ ρ ∈ poleSet W U, ρ.re < 1` and
       `IsLUB (Complex.re '' poleSet W U) 1`.
-/

open Complex MeasureTheory Set Filter Topology Finset BigOperators

noncomputable section

namespace SubPolySuperoscSeries

/-! ## Part 1: Superoscillation Polynomial, Monomial Expansion, Nonvanishing & `ℓ¹` Bound -/

/-- Superoscillation polynomial `P_{N, M}(z) = z^N * ∑_{j=0}^M C(N + j - 1, j) * (1 - z)^j`. -/
def superoscPoly (N M : ℕ) (z : ℂ) : ℂ :=
  z ^ N * ∑ j ∈ Finset.range (M + 1), ((Nat.choose (N + j - 1) j : ℕ) : ℂ) * (1 - z) ^ j

/-- Closed-form real monomial coefficient `c_{L, k} = (-1)^k * C(L - 1 + k, k) * C(6L, 5L - k)`
    of `z^{L + k}` in `P_{L, 5L}(z)`. -/
def superoscCoeff (L k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (Nat.choose (L - 1 + k) k : ℝ) * (Nat.choose (6 * L) (5 * L - k) : ℝ)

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
    have hnormsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 =
        (Real.cos x - 1) ^ 2 + (Real.sin x) ^ 2 := by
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

/-- Exact finite binomial remainder identity for `superoscPoly`. -/
theorem superoscillation_exact_remainder (N M : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    1 - superoscPoly N M z =
      (1 - z) ^ (M + 1) * ∑ k ∈ Finset.range N, ((Nat.choose (M + k) k : ℕ) : ℂ) * z ^ k := by
  induction M generalizing N with
  | zero =>
    unfold superoscPoly
    simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, pow_zero, mul_one, zero_add, pow_one, one_mul]
    rw [mul_comm (1 - z), geom_sum_mul_neg]
  | succ M ih =>
    have hstep : superoscPoly N (M + 1) z =
        superoscPoly N M z + z ^ N * ((Nat.choose (N + M) (M + 1) : ℕ) : ℂ) * (1 - z) ^ (M + 1) := by
      unfold superoscPoly
      rw [Finset.sum_range_succ, mul_add]
      have hidx : N + (M + 1) - 1 = N + M := by omega
      rw [hidx]; ring
    rw [hstep, sub_add_eq_sub_sub, ih N hN]
    have hpoly : (∑ k ∈ Finset.range N, ((Nat.choose (M + k) k : ℕ) : ℂ) * z ^ k) -
        ((Nat.choose (N + M) (M + 1) : ℕ) : ℂ) * z ^ N =
        (1 - z) * ∑ k ∈ Finset.range N, ((Nat.choose (M + 1 + k) k : ℕ) : ℂ) * z ^ k := by
      clear ih hstep hN
      induction N with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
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

/-- Superoscillation arc bound: for `N ≥ 1`, `‖z‖ = 1`, `‖1 - z‖ ≤ 1/2`,
    `‖P_{N, 5N}(z) - 1‖ ≤ (1/4) * (729/1024)^N` and `Re(P_{N, 5N}(z)) > 1/2`. -/
theorem superoscillation_arc_bound {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz1 : ‖z‖ = 1) (harc : ‖1 - z‖ ≤ 1 / 2) :
    ‖superoscPoly N (5 * N) z - 1‖ ≤ (1 / 4 : ℝ) * ((729 : ℝ) / 1024) ^ N ∧
      (1 / 2 : ℝ) < (superoscPoly N (5 * N) z).re := by
  have hrem := superoscillation_exact_remainder N (5 * N) hN z
  have hnorm_eq : ‖superoscPoly N (5 * N) z - 1‖ = ‖1 - superoscPoly N (5 * N) z‖ := norm_sub_rev _ _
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

/-- Exact binomial convolution identity used for the monomial coefficients of `P_{L, M}(z)`. -/
theorem superosc_choose_mul_sum (L k M : ℕ) (hL : 1 ≤ L) (hk : k ≤ M) :
    ∑ j ∈ Finset.Icc k M, Nat.choose (L - 1 + j) j * Nat.choose j k =
      Nat.choose (L - 1 + k) k * Nat.choose (L + M) (L + k) := by
  induction M, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, mul_one]
  | succ m hm ih =>
    have hIcc : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc k m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hcm : Nat.choose (L - 1 + (m + 1)) (m + 1) * Nat.choose (m + 1) k =
        Nat.choose (L - 1 + k) k * Nat.choose (L + m) (L - 1 + k) := by
      have hsub : L - 1 + (m + 1) = L + m := by omega
      rw [hsub]
      have hsym1 : Nat.choose (L + m) (m + 1) = Nat.choose (L + m) (L - 1) := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ L + m)]
        congr 1; omega
      have hkey := Nat.choose_mul (n := L + m) (k := L - 1 + k) (s := L - 1) (by omega)
      have hsub1 : L + m - (L - 1) = m + 1 := by omega
      have hsub2 : L - 1 + k - (L - 1) = k := by omega
      have hsym4 : Nat.choose (L - 1 + k) (L - 1) = Nat.choose (L - 1 + k) k := by
        have := Nat.choose_symm (n := L - 1 + k) (k := L - 1) (by omega)
        simpa [Nat.add_sub_cancel_left] using this.symm
      rw [hsub1, hsub2, hsym4] at hkey
      rw [hsym1]
      linarith
    rw [hcm, ← mul_add]
    have hpas : Nat.choose (L + m) (L - 1 + k) + Nat.choose (L + m) (L + k) =
        Nat.choose (L + (m + 1)) (L + k) := by
      have heq1 : L + (m + 1) = (L + m) + 1 := by omega
      have heq2 : L + k = (L - 1 + k) + 1 := by omega
      rw [heq1, heq2, Nat.choose_succ_succ]
    rw [hpas]

/-- Exact monomial expansion of `superoscPoly L (5 * L) z` on `ℂ`. -/
theorem superoscPoly5_monomial_expansion (L : ℕ) (hL : 1 ≤ L) (z : ℂ) :
    superoscPoly L (5 * L) z =
      ∑ k ∈ Finset.range (5 * L + 1), (superoscCoeff L k : ℂ) * z ^ (L + k) := by
  unfold superoscPoly
  have h1 : ∀ j ∈ Finset.range (5 * L + 1),
      ((Nat.choose (L + j - 1) j : ℕ) : ℂ) * (1 - z) ^ j =
        ∑ k ∈ Finset.range (5 * L + 1),
          if k ≤ j then
            ((Nat.choose (L - 1 + j) j * Nat.choose j k : ℕ) : ℂ) * (-1 : ℂ) ^ k * z ^ k
          else 0 := by
    intro j hj
    have hj_le : j ≤ 5 * L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : L + j - 1 = L - 1 + j := by omega
    rw [hsub]
    have hpow : (1 - z) ^ j =
        ∑ k ∈ Finset.range (j + 1), ((-1 : ℂ) ^ k * (Nat.choose j k : ℂ)) * z ^ k := by
      have h1z : (1 - z : ℂ) = (-z) + 1 := by ring
      rw [h1z, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hpow, Finset.mul_sum]
    have hfilt : ∑ k ∈ Finset.range (5 * L + 1),
        (if k ≤ j then
          ((Nat.choose (L - 1 + j) j * Nat.choose j k : ℕ) : ℂ) * (-1 : ℂ) ^ k * z ^ k
        else 0) =
        ∑ k ∈ (Finset.range (5 * L + 1)).filter (fun k => k ≤ j),
          ((Nat.choose (L - 1 + j) j * Nat.choose j k : ℕ) : ℂ) * (-1 : ℂ) ^ k * z ^ k := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hset : (Finset.range (5 * L + 1)).filter (fun k => k ≤ j) = Finset.range (j + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ 5 * L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (5 * L + 1)).filter (fun j => k ≤ j) = Finset.Icc k (5 * L) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt]
  have hpull : ∑ j ∈ Finset.Icc k (5 * L),
      ((Nat.choose (L - 1 + j) j * Nat.choose j k : ℕ) : ℂ) * (-1 : ℂ) ^ k * z ^ k =
      ((∑ j ∈ Finset.Icc k (5 * L), Nat.choose (L - 1 + j) j * Nat.choose j k : ℕ) : ℂ) *
        ((-1 : ℂ) ^ k * z ^ k) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, superosc_choose_mul_sum L k (5 * L) hL hk_le]
  have hsym : Nat.choose (L + 5 * L) (L + k) = Nat.choose (6 * L) (5 * L - k) := by
    have h6 : L + 5 * L = 6 * L := by omega
    rw [h6, ← Nat.choose_symm (by omega : L + k ≤ 6 * L)]
    congr 1; omega
  rw [hsym]
  unfold superoscCoeff
  rw [pow_add]
  push_cast
  ring

/-- Every monomial coefficient `c_{L, k}` (`0 ≤ k ≤ 5L`) of `P_{L, 5L}` is strictly nonzero! -/
theorem superoscCoeff_ne_zero {L k : ℕ} (_hL : 1 ≤ L) (hk : k ≤ 5 * L) :
    superoscCoeff L k ≠ 0 := by
  unfold superoscCoeff
  have h1 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2 : (Nat.choose (L - 1 + k) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h3 : (Nat.choose (6 * L) (5 * L - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Exact `ℓ¹` coefficient bound: `∑_{k=0}^{5L} |c_{L, k}| ≤ 2^{11 L}` for all `L ≥ 1`. -/
theorem superoscCoeff_abs_sum_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.range (5 * L + 1), |superoscCoeff L k| ≤ (2 : ℝ) ^ (11 * L) := by
  have habs_eq : ∀ k, |superoscCoeff L k| =
      (Nat.choose (L - 1 + k) k : ℝ) * (Nat.choose (6 * L) (5 * L - k) : ℝ) := by
    intro k
    unfold superoscCoeff
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  -- Evaluate `superoscPoly5_monomial_expansion` at `z = -1` to equate with `∑ C(L-1+j, j) 2^j`
  have heval := superoscPoly5_monomial_expansion L hL (-1)
  have hlhs : superoscPoly L (5 * L) (-1) =
      (-1 : ℂ) ^ L * ((∑ j ∈ Finset.range (5 * L + 1),
        (Nat.choose (L - 1 + j) j : ℝ) * (2 : ℝ) ^ j : ℝ) : ℂ) := by
    unfold superoscPoly
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : L + j - 1 = L - 1 + j := by omega
    rw [hsub]
    norm_num
  have hrhs : ∑ k ∈ Finset.range (5 * L + 1), (superoscCoeff L k : ℂ) * (-1 : ℂ) ^ (L + k) =
      (-1 : ℂ) ^ L * ((∑ k ∈ Finset.range (5 * L + 1), |superoscCoeff L k| : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [habs_eq k]
    unfold superoscCoeff
    rw [pow_add]
    push_cast
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (Nat.choose (L - 1 + k) k : ℂ) * (Nat.choose (6 * L) (5 * L - k) : ℂ) *
      (-1 : ℂ) ^ L * hsq
  have hcancel : ∑ k ∈ Finset.range (5 * L + 1), |superoscCoeff L k| =
      ∑ j ∈ Finset.range (5 * L + 1), (Nat.choose (L - 1 + j) j : ℝ) * (2 : ℝ) ^ j := by
    rw [hlhs, hrhs] at heval
    have hne : (-1 : ℂ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
    have hceq := mul_left_cancel₀ hne heval.symm
    exact Complex.ofReal_injective hceq
  rw [hcancel]
  have hstep1 : ∑ j ∈ Finset.range (5 * L + 1), (Nat.choose (L - 1 + j) j : ℝ) * (2 : ℝ) ^ j ≤
      (∑ j ∈ Finset.range (5 * L + 1), (Nat.choose (L - 1 + j) j : ℝ)) * (2 : ℝ) ^ (5 * L) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_le : j ≤ 5 * L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj_le) (Nat.cast_nonneg _)
  have hhs : ∑ j ∈ Finset.range (5 * L + 1), Nat.choose (L - 1 + j) j =
      Nat.choose (6 * L) (5 * L) := by
    rw [sum_choose_hockey_stick (L - 1) (5 * L + 1) (by omega)]
    congr 1; omega
  have hchoose_le : (Nat.choose (6 * L) (5 * L) : ℝ) ≤ (2 : ℝ) ^ (6 * L) := by
    have hnat : Nat.choose (6 * L) (5 * L) ≤ 2 ^ (6 * L) := by
      rw [← Nat.sum_range_choose (6 * L)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact_mod_cast hnat
  calc ∑ j ∈ Finset.range (5 * L + 1), (Nat.choose (L - 1 + j) j : ℝ) * (2 : ℝ) ^ j
      ≤ (∑ j ∈ Finset.range (5 * L + 1), (Nat.choose (L - 1 + j) j : ℝ)) * (2 : ℝ) ^ (5 * L) := hstep1
    _ = ((∑ j ∈ Finset.range (5 * L + 1), Nat.choose (L - 1 + j) j : ℕ) : ℝ) * (2 : ℝ) ^ (5 * L) := by
        push_cast; rfl
    _ = (Nat.choose (6 * L) (5 * L) : ℝ) * (2 : ℝ) ^ (5 * L) := by rw [hhs]
    _ ≤ (2 : ℝ) ^ (6 * L) * (2 : ℝ) ^ (5 * L) :=
        mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    _ = (2 : ℝ) ^ (11 * L) := by rw [← pow_add]; congr 1; omega

/-- Pointwise unit-circle bound `‖P_{L, 5L}(z)‖ ≤ 2^{11 L}` for `‖z‖ = 1`. -/
theorem superoscPoly5_norm_le_of_norm_one {L : ℕ} (hL : 1 ≤ L) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖superoscPoly L (5 * L) z‖ ≤ (2 : ℝ) ^ (11 * L) := by
  rw [superoscPoly5_monomial_expansion L hL z]
  calc ‖∑ k ∈ Finset.range (5 * L + 1), (superoscCoeff L k : ℂ) * z ^ (L + k)‖
      ≤ ∑ k ∈ Finset.range (5 * L + 1), ‖(superoscCoeff L k : ℂ) * z ^ (L + k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (5 * L + 1), |superoscCoeff L k| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow, mul_one]
    _ ≤ (2 : ℝ) ^ (11 * L) := superoscCoeff_abs_sum_le L hL

/-! ## Part 2: Block Parameters, Single-Block `blockF`, and Explicit Rational Laplace Transform -/

/-- Strictly increasing pole abscissae `b_n = 1 - 1 / (n + 3)` (`0`-indexed, matching paper's `1 - 1/(m+2)` for `m = n + 1 ≥ 1`). -/
def blockB (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 3)

/-- Margin sequence `δ_0 = 1/12`, `δ_n = (b_n - b_{n-1}) / 4 = 1 / (4 (n + 2) (n + 3))` (`n ≥ 1`). -/
def blockDelta (n : ℕ) : ℝ :=
  if n = 0 then (1 : ℝ) / 12 else 1 / (4 * ((n : ℝ) + 2) * ((n : ℝ) + 3))

/-- Effective window scale `K_n = max 1 (W U)`. -/
def blockK (W : ℝ → ℝ) (U : ℝ) : ℝ := max 1 (W U)

/-- Superoscillation degree `L_n = ⌈(n + 1) * K_n⌉₊` (always `≥ 1`). -/
def blockL (W : ℝ → ℝ) (n : ℕ) (U : ℝ) : ℕ := Nat.ceil (((n : ℝ) + 1) * blockK W U)

/-- Block amplitude `a_n = exp(-δ_n * U) * 2^{-(14 L_n)}`. -/
def blockA (W : ℝ → ℝ) (n : ℕ) (U : ℝ) : ℝ :=
  Real.exp (-blockDelta n * U) * (2 : ℝ) ^ (-(14 * (blockL W n U : ℤ)))

/-- Window midpoint `x_n = U + W(U) / 2`. -/
def blockX (W : ℝ → ℝ) (U : ℝ) : ℝ := U + W U / 2

/-- Single superoscillation block function `f_n(u) = -a_n e^{b_n u} Re P_{L_n, 5L_n}(e^{i (u - x_n) / K_n})`. -/
def blockF (W : ℝ → ℝ) (n : ℕ) (U u : ℝ) : ℝ :=
  -blockA W n U * Real.exp (blockB n * u) *
    (superoscPoly (blockL W n U) (5 * blockL W n U)
      (Complex.exp (Complex.I * (((u - blockX W U) / blockK W U : ℝ) : ℂ)))).re

/-- Frequency `(L_n + k) / K_n` of the `k`-th conjugate pole pair in block `n`. -/
def blockFreq (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (k : ℕ) : ℝ :=
  ((blockL W n U + k : ℕ) : ℝ) / blockK W U

/-- Explicit simple pole `b_n ± i * (L_n + k) / K_n` (`pos = true` for `+`, `pos = false` for `-`). -/
def blockPole (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (k : ℕ) (pos : Bool) : ℂ :=
  ⟨blockB n, (if pos then (1 : ℝ) else -1) * blockFreq W n U k⟩

/-- Explicit nonzero residue `- (a_n c_{L_n, k} / 2) * exp(∓ i ω_{n,k} x_n)` at `blockPole W n U k pos`. -/
def blockRes (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (k : ℕ) (pos : Bool) : ℂ :=
  -((blockA W n U * superoscCoeff (blockL W n U) k / 2 : ℝ) : ℂ) *
    Complex.exp (-((if pos then (1 : ℝ) else -1) : ℂ) * Complex.I *
      ((blockFreq W n U k * blockX W U : ℝ) : ℂ))

/-- Exact rational Laplace transform `L_f(n, s)` of block `n` with `2 (5 L_n + 1)` simple poles. -/
def blockLaplace (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (5 * blockL W n U + 1),
    (blockRes W n U k true / (s - blockPole W n U k true) +
     blockRes W n U k false / (s - blockPole W n U k false))

/-- The total superoscillation series `g_*(u) = ∑' n, f_n(u)`. -/
def gStar (W : ℝ → ℝ) (U : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n, blockF W n (U n) u

/-- The explicit meromorphic continuation `F(s) = ∑' n, L_f(n, s)` of the Laplace transform of `g_*`. -/
def FStar (W : ℝ → ℝ) (U : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n, blockLaplace W n (U n) s

/-- The exact discrete pole set `P = {b_n ± i (L_n + k) / K_n | n ∈ ℕ, 0 ≤ k ≤ 5 L_n}`. -/
def poleSet (W : ℝ → ℝ) (U : ℕ → ℝ) : Set ℂ :=
  {ρ : ℂ | ∃ (n k : ℕ) (pos : Bool), k ≤ 5 * blockL W n (U n) ∧ ρ = blockPole W n (U n) k pos}

/-! ### Elementary properties of block parameters -/

lemma blockB_pos (n : ℕ) : 0 < blockB n := by
  unfold blockB
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt : 1 / ((n : ℝ) + 3) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

lemma blockB_lt_one (n : ℕ) : blockB n < 1 := by
  unfold blockB
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  linarith

lemma blockB_strictMono : StrictMono blockB := by
  intro i j hij
  unfold blockB
  have hlt : (i : ℝ) + 3 < (j : ℝ) + 3 := by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hdiv : 1 / ((j : ℝ) + 3) < 1 / ((i : ℝ) + 3) :=
    one_div_lt_one_div_of_lt (by positivity) hlt
  linarith

lemma blockDelta_pos (n : ℕ) : 0 < blockDelta n := by
  unfold blockDelta
  split_ifs <;> positivity

lemma four_mul_blockDelta_le_sub {j n : ℕ} (hjn : j < n) :
    4 * blockDelta n ≤ blockB n - blockB j := by
  have hn0 : n ≠ 0 := by omega
  have hjle : j ≤ n - 1 := by omega
  have hbj : blockB j ≤ blockB (n - 1) := blockB_strictMono.monotone hjle
  have hdiff : blockB n - blockB (n - 1) = 4 * blockDelta n := by
    unfold blockB blockDelta
    rw [if_neg hn0]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast, show (n : ℝ) - 1 + 3 = (n : ℝ) + 2 by ring]
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h2, h3]
    ring
  linarith

lemma one_le_blockK (W : ℝ → ℝ) (U : ℝ) : 1 ≤ blockK W U :=
  le_max_left 1 (W U)

lemma blockK_pos (W : ℝ → ℝ) (U : ℝ) : 0 < blockK W U :=
  lt_of_lt_of_le zero_lt_one (one_le_blockK W U)

lemma one_le_blockL (W : ℝ → ℝ) (n : ℕ) (U : ℝ) : 1 ≤ blockL W n U := by
  unfold blockL
  have hge : (1 : ℝ) ≤ ((n : ℝ) + 1) * blockK W U := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) ≤ blockK W U := one_le_blockK W U
    nlinarith
  have hceil : (1 : ℝ) ≤ (Nat.ceil (((n : ℝ) + 1) * blockK W U) : ℝ) :=
    hge.trans (Nat.le_ceil _)
  exact_mod_cast hceil

lemma blockA_pos (W : ℝ → ℝ) (n : ℕ) (U : ℝ) : 0 < blockA W n U := by
  unfold blockA
  exact mul_pos (Real.exp_pos _) (zpow_pos (by norm_num) _)

lemma blockFreq_ge_succ (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (k : ℕ) :
    (n : ℝ) + 1 ≤ blockFreq W n U k := by
  unfold blockFreq blockL
  rw [le_div_iff₀ (blockK_pos W U)]
  have h1 : ((n : ℝ) + 1) * blockK W U ≤ (Nat.ceil (((n : ℝ) + 1) * blockK W U) : ℝ) :=
    Nat.le_ceil _
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma blockFreq_pos (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (k : ℕ) : 0 < blockFreq W n U k := by
  have h := blockFreq_ge_succ W n U k
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma blockRes_ne_zero (W : ℝ → ℝ) (n : ℕ) (U : ℝ) {k : ℕ} (hk : k ≤ 5 * blockL W n U) (pos : Bool) :
    blockRes W n U k pos ≠ 0 := by
  unfold blockRes
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [neg_ne_zero, Complex.ofReal_ne_zero]
  have ha := (blockA_pos W n U).ne'
  have hc := superoscCoeff_ne_zero (one_le_blockL W n U) hk
  exact div_ne_zero (mul_ne_zero ha hc) (by norm_num)

lemma blockRes_norm (W : ℝ → ℝ) (n : ℕ) (U : ℝ) (k : ℕ) (pos : Bool) :
    ‖blockRes W n U k pos‖ = blockA W n U * |superoscCoeff (blockL W n U) k| / 2 := by
  unfold blockRes
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have harg : -((if pos then (1 : ℝ) else -1) : ℂ) * Complex.I *
      ((blockFreq W n U k * blockX W U : ℝ) : ℂ) =
      ((((-(if pos then (1 : ℝ) else -1)) * (blockFreq W n U k * blockX W U) : ℝ) : ℂ)) * Complex.I := by
    cases pos <;> simp <;> ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, abs_div, abs_mul,
    abs_of_pos (blockA_pos W n U), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma blockA_mul_two_pow_eleven (W : ℝ → ℝ) (n : ℕ) (U : ℝ) :
    blockA W n U * (2 : ℝ) ^ (11 * blockL W n U) =
      Real.exp (-blockDelta n * U) * ((2 : ℝ) ^ (3 * blockL W n U))⁻¹ := by
  unfold blockA
  set L := blockL W n U
  rw [mul_assoc, zpow_neg, show (14 * (L : ℤ)) = ((14 * L : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hsplit : (2 : ℝ) ^ (14 * L) = (2 : ℝ) ^ (11 * L) * (2 : ℝ) ^ (3 * L) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_inv, mul_comm ((2 : ℝ) ^ (11 * L))⁻¹, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

/-- Pointwise bound on `|blockF W n U u|` valid for ALL `u : ℝ`. -/
lemma abs_blockF_le (W : ℝ → ℝ) (n : ℕ) (U u : ℝ) :
    |blockF W n U u| ≤ Real.exp (-blockDelta n * U) * Real.exp (blockB n * u) := by
  unfold blockF
  set L := blockL W n U
  set z : ℂ := Complex.exp (Complex.I * (((u - blockX W U) / blockK W U : ℝ) : ℂ))
  have hz1 : ‖z‖ = 1 := by
    dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hpoly : |(superoscPoly L (5 * L) z).re| ≤ (2 : ℝ) ^ (11 * L) :=
    (Complex.abs_re_le_norm _).trans (superoscPoly5_norm_le_of_norm_one (one_le_blockL W n U) hz1)
  have hpow_le : ((2 : ℝ) ^ (3 * L))⁻¹ ≤ 1 := by
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * L) := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ hge
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (blockA_pos W n U), abs_of_pos (Real.exp_pos _)]
  calc blockA W n U * Real.exp (blockB n * u) * |(superoscPoly L (5 * L) z).re|
      ≤ blockA W n U * Real.exp (blockB n * u) * (2 : ℝ) ^ (11 * L) :=
        mul_le_mul_of_nonneg_left hpoly (mul_nonneg (blockA_pos W n U).le (Real.exp_pos _).le)
    _ = (blockA W n U * (2 : ℝ) ^ (11 * L)) * Real.exp (blockB n * u) := by ring
    _ = Real.exp (-blockDelta n * U) * ((2 : ℝ) ^ (3 * L))⁻¹ * Real.exp (blockB n * u) := by
        rw [blockA_mul_two_pow_eleven]
    _ ≤ Real.exp (-blockDelta n * U) * 1 * Real.exp (blockB n * u) := by
        gcongr
    _ = Real.exp (-blockDelta n * U) * Real.exp (blockB n * u) := by ring

/-- Window upper bound on the main block: on `I_n = [U, U + W U]`, `f_n(u) ≤ -(1/2) a_n e^{b_n u}`. -/
lemma blockF_le_on_window {W : ℝ → ℝ} {n : ℕ} {U u : ℝ}
    (hu : u ∈ Set.Icc U (U + W U)) :
    blockF W n U u ≤ -(1 / 2 : ℝ) * blockA W n U * Real.exp (blockB n * u) := by
  unfold blockF
  set L := blockL W n U
  set θ : ℝ := (u - blockX W U) / blockK W U
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz1 : ‖z‖ = 1 := by
    dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hθ_abs : |θ| ≤ 1 / 2 := by
    dsimp [θ, blockX]
    have hKpos : 0 < blockK W U := blockK_pos W U
    have hWK : W U ≤ blockK W U := le_max_right 1 (W U)
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have harc : ‖1 - z‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    exact (norm_exp_I_sub_one_le θ).trans hθ_abs
  have hre_gt : (1 / 2 : ℝ) < (superoscPoly L (5 * L) z).re :=
    (superoscillation_arc_bound (one_le_blockL W n U) hz1 harc).2
  have hpos : 0 < blockA W n U * Real.exp (blockB n * u) :=
    mul_pos (blockA_pos W n U) (Real.exp_pos _)
  nlinarith

/-! ## Part 3: Inductive Choice of `U : ℕ → ℝ` (`AdmissibleSeq`) -/

/-- The five inductive inequalities satisfied by the chosen sequence `U : ℕ → ℝ`. -/
structure AdmissibleSeq (W : ℝ → ℝ) (U : ℕ → ℝ) : Prop where
  u0_ge_one : 1 ≤ U 0
  step_double : ∀ n, 2 * U n ≤ U (n + 1)
  cond1a : ∀ n : ℕ, 14 * (blockL W n (U n) : ℝ) * Real.log 2 ≤ blockDelta n * U n
  cond1b : ∀ n : ℕ, ((n : ℝ) + 2) * Real.log 2 ≤ blockDelta n * U n
  cond2 : ∀ j m, j < m → ∀ u ∈ Set.Icc (U j) (U j + W (U j)),
    Real.exp (-blockDelta m * U m) * Real.exp (blockB m * u) ≤
      (1 / 2 : ℝ) ^ (m + 1) * ((1 / 4 : ℝ) * blockA W j (U j) * Real.exp (blockB j * U j))

lemma AdmissibleSeq.ge_one {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (n : ℕ) :
    1 ≤ U n := by
  induction n with
  | zero => exact hU.u0_ge_one
  | succ k ih => linarith [hU.step_double k]

lemma AdmissibleSeq.pos {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (n : ℕ) :
    0 < U n :=
  lt_of_lt_of_le zero_lt_one (hU.ge_one n)

lemma AdmissibleSeq.strictMono {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) :
    StrictMono U :=
  strictMono_nat_of_lt_succ fun n => by linarith [hU.step_double n, hU.pos n]

/-- Key `o(U)` lemma: for fixed `n : ℕ`, `L_n(U) / U → 0` as `U → +∞`. -/
lemma blockL_div_tendsto_zero {W : ℝ → ℝ}
    (hW_pos : ∀ U > 0, 0 < W U)
    (hW_o : Tendsto (fun U => W U / U) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun U : ℝ => (blockL W n U : ℝ) / U) atTop (𝓝 0) := by
  have hhi : Tendsto (fun U : ℝ => ((n : ℝ) + 2) / U + ((n : ℝ) + 1) * (W U / U)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun U : ℝ => ((n : ℝ) + 2) / U) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun U : ℝ => ((n : ℝ) + 1) * (W U / U)) atTop (𝓝 0) := by
      simpa using hW_o.const_mul ((n : ℝ) + 1)
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hhi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    exact div_nonneg (Nat.cast_nonneg _) hU.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    have hWU : 0 < W U := hW_pos U hU
    have hK_le : blockK W U ≤ 1 + W U := max_le (by linarith) (by linarith)
    have hceil_lt : (blockL W n U : ℝ) < ((n : ℝ) + 1) * blockK W U + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (blockK_pos W U).le)
    have hL_le : (blockL W n U : ℝ) ≤ ((n : ℝ) + 2) + ((n : ℝ) + 1) * W U := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      nlinarith
    rw [div_le_iff₀ hU]
    have hcalc : (((n : ℝ) + 2) / U + ((n : ℝ) + 1) * (W U / U)) * U =
        ((n : ℝ) + 2) + ((n : ℝ) + 1) * W U := by
      field_simp [hU.ne']
    linarith

/-- Helper: given any lower bound `B : ℝ` and `n : ℕ`, there exists `U ≥ max 1 B` satisfying `cond1a` and `cond1b`. -/
private lemma exists_large_U {W : ℝ → ℝ}
    (hW_pos : ∀ U > 0, 0 < W U)
    (hW_o : Tendsto (fun U => W U / U) atTop (𝓝 0)) (n : ℕ) (B : ℝ) :
    ∃ U : ℝ, max 1 B ≤ U ∧
      14 * (blockL W n U : ℝ) * Real.log 2 ≤ blockDelta n * U ∧
      ((n : ℝ) + 2) * Real.log 2 ≤ blockDelta n * U := by
  have hδ : 0 < blockDelta n := blockDelta_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend := (blockL_div_tendsto_zero hW_pos hW_o n).const_mul (14 * Real.log 2)
  rw [mul_zero] at htend
  have hev := htend.eventually (gt_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨U₁, hU₁⟩ := hev
  let U : ℝ := max (max 1 B) (max U₁ (((n : ℝ) + 2) * Real.log 2 / blockDelta n))
  have hU_ge1 : 1 ≤ U := le_trans (le_max_left 1 B) (le_max_left _ _)
  have hU_pos : 0 < U := by linarith
  have hU_geU₁ : U₁ ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have hU_ge_c1b : ((n : ℝ) + 2) * Real.log 2 / blockDelta n ≤ U :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨U, le_max_left _ _, ?_, ?_⟩
  · have hlt : 14 * Real.log 2 * ((blockL W n U : ℝ) / U) < blockDelta n := hU₁ U hU_geU₁
    have hmul := mul_lt_mul_of_pos_right hlt hU_pos
    have hcancel : 14 * Real.log 2 * ((blockL W n U : ℝ) / U) * U =
        14 * (blockL W n U : ℝ) * Real.log 2 := by
      field_simp [hU_pos.ne']
    linarith
  · exact (div_le_iff₀ hδ).mp hU_ge_c1b |> fun h => by linarith

/-- Internal inductive state carrying `(U_n, M_n, μ_n)` at step `n`. -/
private structure IndState (W : ℝ → ℝ) (n : ℕ) where
  u : ℝ
  M : ℝ
  μ : ℝ
  hu_ge : 1 ≤ u
  hM_ge : u + W u ≤ M
  hμ_pos : 0 < μ
  hμ_le : μ ≤ (1 / 4 : ℝ) * blockA W n u * Real.exp (blockB n * u)
  hC1a : 14 * (blockL W n u : ℝ) * Real.log 2 ≤ blockDelta n * u
  hC1b : ((n : ℝ) + 2) * Real.log 2 ≤ blockDelta n * u

private lemma exists_base_state {W : ℝ → ℝ}
    (hW_pos : ∀ U > 0, 0 < W U)
    (hW_o : Tendsto (fun U => W U / U) atTop (𝓝 0)) :
    Nonempty (IndState W 0) := by
  obtain ⟨u₀, hu₀, h1a, h1b⟩ := exists_large_U hW_pos hW_o 0 1
  exact ⟨{
    u := u₀
    M := u₀ + W u₀
    μ := (1 / 4 : ℝ) * blockA W 0 u₀ * Real.exp (blockB 0 * u₀)
    hu_ge := le_trans (le_max_left 1 1) hu₀
    hM_ge := le_rfl
    hμ_pos := by positivity [blockA_pos W 0 u₀]
    hμ_le := le_rfl
    hC1a := h1a
    hC1b := h1b
  }⟩

private lemma exists_next_state {W : ℝ → ℝ}
    (hW_pos : ∀ U > 0, 0 < W U)
    (hW_o : Tendsto (fun U => W U / U) atTop (𝓝 0))
    {n : ℕ} (s : IndState W n) :
    ∃ s' : IndState W (n + 1),
      2 * s.u ≤ s'.u ∧ s.M ≤ s'.M ∧ s'.μ ≤ s.μ ∧
      Real.exp (-blockDelta (n + 1) * s'.u) * Real.exp s.M ≤
        (1 / 2 : ℝ) ^ (n + 2) * s.μ := by
  have hδ : 0 < blockDelta (n + 1) := blockDelta_pos (n + 1)
  have hrhs_pos : 0 < (1 / 2 : ℝ) ^ (n + 2) * s.μ := mul_pos (by positivity) s.hμ_pos
  let B : ℝ := max (2 * s.u) ((s.M - Real.log ((1 / 2 : ℝ) ^ (n + 2) * s.μ)) / blockDelta (n + 1))
  obtain ⟨u', hu', h1a, h1b⟩ := exists_large_U hW_pos hW_o (n + 1) B
  have hu'_ge_B : B ≤ u' := le_trans (le_max_right 1 B) hu'
  have hu'_2 : 2 * s.u ≤ u' := le_trans (le_max_left _ _) hu'_ge_B
  have hu'_c2 : (s.M - Real.log ((1 / 2 : ℝ) ^ (n + 2) * s.μ)) / blockDelta (n + 1) ≤ u' :=
    le_trans (le_max_right _ _) hu'_ge_B
  have hc2 : Real.exp (-blockDelta (n + 1) * u') * Real.exp s.M ≤
      (1 / 2 : ℝ) ^ (n + 2) * s.μ := by
    have hmul : s.M - Real.log ((1 / 2 : ℝ) ^ (n + 2) * s.μ) ≤ blockDelta (n + 1) * u' := by
      have := (div_le_iff₀ hδ).mp hu'_c2; linarith
    have hexp_le : Real.exp (-blockDelta (n + 1) * u' + s.M) ≤
        Real.exp (Real.log ((1 / 2 : ℝ) ^ (n + 2) * s.μ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log hrhs_pos] at hexp_le
    exact hexp_le
  have hcur_pos : 0 < (1 / 4 : ℝ) * blockA W (n + 1) u' * Real.exp (blockB (n + 1) * u') :=
    mul_pos (mul_pos (by norm_num) (blockA_pos W (n + 1) u')) (Real.exp_pos _)
  refine ⟨{
    u := u'
    M := max s.M (u' + W u')
    μ := min s.μ ((1 / 4 : ℝ) * blockA W (n + 1) u' * Real.exp (blockB (n + 1) * u'))
    hu_ge := le_trans (le_max_left 1 B) hu'
    hM_ge := le_max_right _ _
    hμ_pos := lt_min s.hμ_pos hcur_pos
    hμ_le := min_le_right _ _
    hC1a := h1a
    hC1b := h1b
  }, hu'_2, le_max_left _ _, min_le_left _ _, hc2⟩

/-- **Inductive Existence Theorem:** For any positive `W(U) = o(U)`, there exists an admissible
    sequence `U : ℕ → ℝ` (`1 ≤ U 0`, `2 * U n ≤ U (n + 1)`) satisfying all block inequalities. -/
theorem exists_admissibleSeq {W : ℝ → ℝ}
    (hW_pos : ∀ U > 0, 0 < W U)
    (hW_o : Tendsto (fun U => W U / U) atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ, AdmissibleSeq W U := by
  let s0 : IndState W 0 := Classical.choice (exists_base_state hW_pos hW_o)
  let step : ∀ n, IndState W n → IndState W (n + 1) :=
    fun _ s => Classical.choose (exists_next_state hW_pos hW_o s)
  have hstep : ∀ n (s : IndState W n),
      2 * s.u ≤ (step n s).u ∧ s.M ≤ (step n s).M ∧ (step n s).μ ≤ s.μ ∧
      Real.exp (-blockDelta (n + 1) * (step n s).u) * Real.exp s.M ≤
        (1 / 2 : ℝ) ^ (n + 2) * s.μ :=
    fun n s => Classical.choose_spec (exists_next_state hW_pos hW_o s)
  let seq : (n : ℕ) → IndState W n := Nat.rec s0 step
  have hseq_succ : ∀ n, seq (n + 1) = step n (seq n) := fun _ => rfl
  have hM_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).M ≤ (seq b).M := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hstep k (seq k)).2.1
  have hμ_anti : ∀ {a b : ℕ}, a ≤ b → (seq b).μ ≤ (seq a).μ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hstep k (seq k)).2.2.1.trans ih
  refine ⟨fun n => (seq n).u, {
    u0_ge_one := (seq 0).hu_ge
    step_double := fun n => (hstep n (seq n)).1
    cond1a := fun n => (seq n).hC1a
    cond1b := fun n => (seq n).hC1b
    cond2 := fun j m hjm u hu => ?_
  }⟩
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hjk : j ≤ k := by omega
  have hu_nonneg : 0 ≤ u := le_trans (by linarith [(seq j).hu_ge]) hu.1
  have hu_le_Mk : u ≤ (seq k).M :=
    hu.2.trans ((seq j).hM_ge.trans (hM_mono hjk))
  have hbu_le : blockB (k + 1) * u ≤ (seq k).M := by
    have hb1 : blockB (k + 1) ≤ 1 := (blockB_lt_one (k + 1)).le
    have : blockB (k + 1) * u ≤ 1 * u := mul_le_mul_of_nonneg_right hb1 hu_nonneg
    linarith
  have hstep_c2 := (hstep k (seq k)).2.2.2
  have hμ_le : (seq k).μ ≤ (1 / 4 : ℝ) * blockA W j (seq j).u * Real.exp (blockB j * (seq j).u) :=
    (hμ_anti hjk).trans (seq j).hμ_le
  calc Real.exp (-blockDelta (k + 1) * (seq (k + 1)).u) * Real.exp (blockB (k + 1) * u)
      ≤ Real.exp (-blockDelta (k + 1) * (seq (k + 1)).u) * Real.exp (seq k).M :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbu_le) (Real.exp_pos _).le
    _ ≤ (1 / 2 : ℝ) ^ (k + 2) * (seq k).μ := hstep_c2
    _ ≤ (1 / 2 : ℝ) ^ (k + 1 + 1) *
          ((1 / 4 : ℝ) * blockA W j (seq j).u * Real.exp (blockB j * (seq j).u)) := by
        have : k + 2 = k + 1 + 1 := by omega
        rw [← this]
        exact mul_le_mul_of_nonneg_left hμ_le (by positivity)

/-! ## Part 4: Conclusions 1, 2, and 3 (Absolute Convergence, Global Bound, Window Nonpositivity) -/

/-- From `cond1b`, `exp(-δ_n U_n) ≤ (1/2)^{n + 1}` (in fact `≤ (1/2)^{n + 2}`). -/
lemma exp_neg_delta_U_le_half_pow {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (n : ℕ) :
    Real.exp (-blockDelta n * U n) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have h1b : ((n : ℝ) + 2) * Real.log 2 ≤ blockDelta n * U n := hU.cond1b n
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h1 : (((n + 1 : ℕ) : ℝ) * Real.log 2) ≤ blockDelta n * U n := by
    push_cast; linarith
  have hexp : Real.exp (-blockDelta n * U n) ≤ Real.exp (-(((n + 1 : ℕ) : ℝ) * Real.log 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.exp (-(((n + 1 : ℕ) : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
  rwa [hpow] at hexp

/-- From `cond1a` and `cond1b`, `exp(-4 δ_n U_n) ≤ (1/4) a_n`. -/
lemma exp_neg_four_delta_U_le_quarter_a {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (n : ℕ) :
    Real.exp (-4 * blockDelta n * U n) ≤ (1 / 4 : ℝ) * blockA W n (U n) := by
  set L := blockL W n (U n)
  have h1a := hU.cond1a n
  have h1b := hU.cond1b n
  have hδU_pos : 0 ≤ blockDelta n * U n := mul_nonneg (blockDelta_pos n).le (hU.pos n).le
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h2log : 2 * Real.log 2 ≤ blockDelta n * U n := by
    have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hsum : (((14 * L + 2 : ℕ) : ℝ) * Real.log 2) ≤ 3 * blockDelta n * U n := by
    push_cast
    linarith
  have hexp : Real.exp (-3 * blockDelta n * U n) ≤
      Real.exp (-(((14 * L + 2 : ℕ) : ℝ) * Real.log 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.exp (-(((14 * L + 2 : ℕ) : ℝ) * Real.log 2)) =
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(14 * (L : ℤ))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      pow_add, mul_inv, zpow_neg, show (14 * (L : ℤ)) = ((14 * L : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    norm_num; ring
  rw [hpow] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-blockDelta n * U n)).le
  have hlhs : Real.exp (-3 * blockDelta n * U n) * Real.exp (-blockDelta n * U n) =
      Real.exp (-4 * blockDelta n * U n) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hlhs] at hmul
  unfold blockA
  linarith

/-- Geometric sum identity `∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1`. -/
lemma tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hshift : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; rw [pow_succ']
  rw [hshift, tsum_mul_left, h]
  norm_num

lemma summable_half_pow_succ : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  simpa [pow_succ'] using h.mul_left (1 / 2 : ℝ)

lemma summable_half_pow_shift (N₀ : ℕ) : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N₀ + 1)) := by
  have h : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N₀ + 1)) =
      fun m => (1 / 2 : ℝ) ^ (N₀ + 1) * (1 / 2 : ℝ) ^ m := by
    funext m; rw [← pow_add]; congr 1; omega
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- Per-term bound `|f_n(u)| ≤ (1/2)^{n + 1} * exp(b_n u) ≤ (1/2)^{n + 1} * exp(u)` for `u ≥ 0`. -/
lemma abs_blockF_le_half_pow_exp_b {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (n : ℕ) (u : ℝ) :
    |blockF W n (U n) u| ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (blockB n * u) :=
  (abs_blockF_le W n (U n) u).trans
    (mul_le_mul_of_nonneg_right (exp_neg_delta_U_le_half_pow hU n) (Real.exp_pos _).le)

lemma abs_blockF_le_half_pow_exp {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (n : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    |blockF W n (U n) u| ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp u := by
  have hb : blockB n * u ≤ u := by
    have := (blockB_lt_one n).le
    nlinarith
  exact (abs_blockF_le_half_pow_exp_b hU n u).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by positivity))

/-- **Proposition 6.5 (Conclusion 1): Absolute convergence on `[0, ∞)`.** -/
theorem series_summable_norm {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U)
    {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun n => ‖blockF W n (U n) u‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_half_pow_succ.mul_right (Real.exp u))
  rw [Real.norm_eq_abs]
  exact abs_blockF_le_half_pow_exp hU n hu

/-- **Proposition 6.5 (Conclusion 2): Global exponential bound `|g_*(u)| ≤ exp(u)` on `[0, ∞)`.** -/
theorem gStar_abs_le_exp {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U)
    {u : ℝ} (hu : 0 ≤ u) :
    |gStar W U u| ≤ Real.exp u := by
  unfold gStar
  have hsum_norm := series_summable_norm hU hu
  have h1 : |∑' n, blockF W n (U n) u| ≤ ∑' n, ‖blockF W n (U n) u‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  have h2 : ∑' n, ‖blockF W n (U n) u‖ ≤ ∑' n, (1 / 2 : ℝ) ^ (n + 1) * Real.exp u := by
    refine Summable.tsum_le_tsum (fun n => ?_) hsum_norm
      (summable_half_pow_succ.mul_right (Real.exp u))
    rw [Real.norm_eq_abs]
    exact abs_blockF_le_half_pow_exp hU n hu
  calc |∑' n, blockF W n (U n) u|
      ≤ ∑' n, ‖blockF W n (U n) u‖ := h1
    _ ≤ ∑' n, (1 / 2 : ℝ) ^ (n + 1) * Real.exp u := h2
    _ = (∑' n, (1 / 2 : ℝ) ^ (n + 1)) * Real.exp u := tsum_mul_right
    _ = Real.exp u := by rw [tsum_half_pow_succ, one_mul]

/-- **Proposition 6.5 (Conclusion 3): Window nonpositivity `g_*(u) ≤ 0` on every `I_n`.** -/
theorem gStar_nonpos_on_window {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (U n) (U n + W (U n))) :
    gStar W U u ≤ 0 := by
  have hu_nn : 0 ≤ u := le_trans (hU.pos n).le hu.1
  have hsum_norm := series_summable_norm hU hu_nn
  have hsum : Summable (fun j => blockF W j (U j) u) := hsum_norm.of_norm
  set A : ℝ := blockA W n (U n) * Real.exp (blockB n * u)
  have hA_pos : 0 < A := mul_pos (blockA_pos W n (U n)) (Real.exp_pos _)
  -- Split `g_*(u) = (∑_{j < n} f_j(u)) + f_n(u) + (∑'_{k} f_{k + n + 1}(u))`
  have hsplit : gStar W U u =
      (∑ j ∈ Finset.range n, blockF W j (U j) u) + blockF W n (U n) u +
        ∑' k, blockF W (k + (n + 1)) (U (k + (n + 1))) u := by
    unfold gStar
    rw [← hsum.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
  -- 1. Earlier blocks `j < n`: bounded by `(1/4) A`
  have hearlier : ∑ j ∈ Finset.range n, blockF W j (U j) u ≤ (1 / 4 : ℝ) * A := by
    have hterm : ∀ j ∈ Finset.range n,
        blockF W j (U j) u ≤ (1 / 2 : ℝ) ^ (j + 1) * ((1 / 4 : ℝ) * A) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hbd := four_mul_blockDelta_le_sub hjn
      have hexp_u : blockB j * u ≤ -4 * blockDelta n * U n + blockB n * u := by
        have h1 : (blockB n - blockB j) * u ≥ 4 * blockDelta n * u :=
          mul_le_mul_of_nonneg_right hbd hu_nn
        have h2 : 4 * blockDelta n * U n ≤ 4 * blockDelta n * u :=
          mul_le_mul_of_nonneg_left hu.1 (by linarith [blockDelta_pos n])
        linarith
      have hexp_le : Real.exp (blockB j * u) ≤ (1 / 4 : ℝ) * A := by
        calc Real.exp (blockB j * u)
            ≤ Real.exp (-4 * blockDelta n * U n + blockB n * u) := Real.exp_le_exp.mpr hexp_u
          _ = Real.exp (-4 * blockDelta n * U n) * Real.exp (blockB n * u) := Real.exp_add _ _
          _ ≤ ((1 / 4 : ℝ) * blockA W n (U n)) * Real.exp (blockB n * u) :=
              mul_le_mul_of_nonneg_right (exp_neg_four_delta_U_le_quarter_a hU n) (Real.exp_pos _).le
          _ = (1 / 4 : ℝ) * A := by dsimp [A]; ring
      calc blockF W j (U j) u
          ≤ |blockF W j (U j) u| := le_abs_self _
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) * Real.exp (blockB j * u) := abs_blockF_le_half_pow_exp_b hU j u
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) * ((1 / 4 : ℝ) * A) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hsum_half_le : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      calc ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) :=
            summable_half_pow_succ.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
        _ = 1 := tsum_half_pow_succ
    calc ∑ j ∈ Finset.range n, blockF W j (U j) u
        ≤ ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) * ((1 / 4 : ℝ) * A) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1)) * ((1 / 4 : ℝ) * A) := (Finset.sum_mul ..).symm
      _ ≤ 1 * ((1 / 4 : ℝ) * A) := mul_le_mul_of_nonneg_right hsum_half_le (by positivity)
      _ = (1 / 4 : ℝ) * A := one_mul _
  -- 2. Main block `n`: bounded by `-(1/2) A`
  have hmain : blockF W n (U n) u ≤ -(1 / 2 : ℝ) * A := by
    simpa [A, mul_assoc] using blockF_le_on_window (W := W) (n := n) (U := U n) hu
  -- 3. Later blocks `k + (n + 1)`: bounded by `(1/4) A`
  have hlater : ∑' k, blockF W (k + (n + 1)) (U (k + (n + 1))) u ≤ (1 / 4 : ℝ) * A := by
    have hsum_tail : Summable (fun k => blockF W (k + (n + 1)) (U (k + (n + 1))) u) :=
      hsum.comp_injective (add_left_injective (n + 1))
    have hsum_geom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1) + 1) * ((1 / 4 : ℝ) * A)) :=
      (summable_half_pow_shift (n + 1)).mul_right _
    have hterm : ∀ k : ℕ,
        blockF W (k + (n + 1)) (U (k + (n + 1))) u ≤
          (1 / 2 : ℝ) ^ (k + (n + 1) + 1) * ((1 / 4 : ℝ) * A) := by
      intro k
      have hc2 := hU.cond2 n (k + (n + 1)) (by omega) u hu
      have hexp_bn : Real.exp (blockB n * U n) ≤ Real.exp (blockB n * u) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 (blockB_pos n).le)
      have hA_le : (1 / 4 : ℝ) * blockA W n (U n) * Real.exp (blockB n * U n) ≤ (1 / 4 : ℝ) * A := by
        dsimp [A]
        have : 0 ≤ (1 / 4 : ℝ) * blockA W n (U n) := mul_nonneg (by norm_num) (blockA_pos W n (U n)).le
        nlinarith
      calc blockF W (k + (n + 1)) (U (k + (n + 1))) u
          ≤ |blockF W (k + (n + 1)) (U (k + (n + 1))) u| := le_abs_self _
        _ ≤ Real.exp (-blockDelta (k + (n + 1)) * U (k + (n + 1))) *
              Real.exp (blockB (k + (n + 1)) * u) := abs_blockF_le _ _ _ _
        _ ≤ (1 / 2 : ℝ) ^ (k + (n + 1) + 1) *
              ((1 / 4 : ℝ) * blockA W n (U n) * Real.exp (blockB n * U n)) := hc2
        _ ≤ (1 / 2 : ℝ) ^ (k + (n + 1) + 1) * ((1 / 4 : ℝ) * A) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
    have htsum_tail_le : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1) + 1) ≤ 1 := by
      have hsp := summable_half_pow_succ.sum_add_tsum_nat_add (n + 1)
      have hfin_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (j + 1) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith [tsum_half_pow_succ]
    calc ∑' k, blockF W (k + (n + 1)) (U (k + (n + 1))) u
        ≤ ∑' k, (1 / 2 : ℝ) ^ (k + (n + 1) + 1) * ((1 / 4 : ℝ) * A) :=
          Summable.tsum_le_tsum hterm hsum_tail hsum_geom
      _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1) + 1)) * ((1 / 4 : ℝ) * A) := tsum_mul_right
      _ ≤ 1 * ((1 / 4 : ℝ) * A) := mul_le_mul_of_nonneg_right htsum_tail_le (by positivity)
      _ = (1 / 4 : ℝ) * A := one_mul _
  linarith

/-! ## Part 5: Conclusion 4 — Laplace Integral, Meromorphic Continuation, Simple Poles & Unattained Supremum `1` -/

/-- Exact complex exponential representation of a single block `blockF W n U u`. -/
lemma blockF_ofReal_eq_sum_exp (W : ℝ → ℝ) (n : ℕ) (U u : ℝ) :
    ((blockF W n U u : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (5 * blockL W n U + 1),
        (blockRes W n U k true * Complex.exp (blockPole W n U k true * (u : ℂ)) +
         blockRes W n U k false * Complex.exp (blockPole W n U k false * (u : ℂ))) := by
  unfold blockF
  set L := blockL W n U
  set K := blockK W U
  set x := blockX W U
  set z : ℂ := Complex.exp (Complex.I * (((u - x) / K : ℝ) : ℂ))
  rw [superoscPoly5_monomial_expansion L (one_le_blockL W n U) z]
  rw [Complex.re_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set ω : ℝ := blockFreq W n U k
  have hzk : z ^ (L + k) = Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ)) := by
    dsimp [z, ω, blockFreq, L, K]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hzk]
  -- Simplify `(c * exp(I * θ)).re = c * (exp(I * θ) + exp(-I * θ)) / 2`
  have hre : (((superoscCoeff L k : ℂ) * Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ))).re : ℂ) =
      (superoscCoeff L k : ℂ) *
        ((Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((ω * (u - x) : ℝ) : ℂ))) / 2) := by
    have hc_re : ((superoscCoeff L k : ℂ) * Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ))).re =
        superoscCoeff L k * (Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ))).re := by
      simp [Complex.mul_re]
    rw [hc_re, Complex.ofReal_mul]
    congr 1
    have hcos1 : Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ)) =
        Complex.cos ((ω * (u - x) : ℝ) : ℂ) + Complex.sin ((ω * (u - x) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have hcos2 : Complex.exp (-Complex.I * ((ω * (u - x) : ℝ) : ℂ)) =
        Complex.cos ((ω * (u - x) : ℝ) : ℂ) - Complex.sin ((ω * (u - x) : ℝ) : ℂ) * Complex.I := by
      have : -Complex.I * ((ω * (u - x) : ℝ) : ℂ) = (-((ω * (u - x) : ℝ) : ℂ)) * Complex.I := by ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hre_cos : (Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ))).re = Real.cos (ω * (u - x)) := by
      rw [hcos1, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_cos, hcos1, hcos2, ← Complex.ofReal_cos]
    ring
  rw [hre]
  unfold blockRes blockPole
  simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_one]
  have hpole_p : (⟨blockB n, 1 * ω⟩ : ℂ) = (blockB n : ℂ) + Complex.I * (ω : ℂ) := by
    apply Complex.ext <;> simp
  have hpole_m : (⟨blockB n, -1 * ω⟩ : ℂ) = (blockB n : ℂ) - Complex.I * (ω : ℂ) := by
    apply Complex.ext <;> simp
  have hfreq_eq : blockFreq W n U k = ω := rfl
  have hx_eq : blockX W U = x := rfl
  have hL_eq : blockL W n U = L := rfl
  rw [hfreq_eq, hx_eq, hL_eq, hpole_p, hpole_m]
  have hexp_p : Complex.exp (-(1 : ℂ) * Complex.I * ((ω * x : ℝ) : ℂ)) *
      Complex.exp (((blockB n : ℂ) + Complex.I * (ω : ℂ)) * (u : ℂ)) =
      Complex.exp ((blockB n : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * ((ω * (u - x) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp_m : Complex.exp (-(-1 : ℂ) * Complex.I * ((ω * x : ℝ) : ℂ)) *
      Complex.exp (((blockB n : ℂ) - Complex.I * (ω : ℂ)) * (u : ℂ)) =
      Complex.exp ((blockB n : ℂ) * (u : ℂ)) * Complex.exp (-Complex.I * ((ω * (u - x) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [mul_assoc (-((blockA W n U * superoscCoeff L k / 2 : ℝ) : ℂ)), hexp_p,
    mul_assoc (-((blockA W n U * superoscCoeff L k / 2 : ℝ) : ℂ)), hexp_m]
  push_cast
  ring

/-- Elementary Laplace transform of a complex exponential on `(0, ∞)`:
    `∫ u in Ioi 0, exp((ρ - s) * u) = (s - ρ)⁻¹` whenever `ρ.re < s.re`. -/
lemma integral_Ioi_cexp_sub {ρ s : ℂ} (h : ρ.re < s.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((ρ - s) * (u : ℂ)) = (s - ρ)⁻¹ := by
  have hne : ρ - s ≠ 0 := by
    intro heq
    have := congrArg Complex.re heq
    simp at this
    linarith
  let G : ℝ → ℂ := fun u => (ρ - s)⁻¹ * Complex.exp ((ρ - s) * (u : ℂ))
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt G (Complex.exp ((ρ - s) * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (ρ - s) * (t : ℂ)) ((ρ - s) * 1) u := h1.const_mul (ρ - s)
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((ρ - s) * (t : ℂ)))
        (Complex.exp ((ρ - s) * (u : ℂ)) * ((ρ - s) * 1)) u := h2.cexp
    have h4 := h3.const_mul (ρ - s)⁻¹
    refine h4.congr_deriv ?_
    rw [mul_one, ← mul_assoc, mul_comm (ρ - s)⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hrate : 0 < s.re - ρ.re := sub_pos.mpr h
  have hint : IntegrableOn (fun u : ℝ => Complex.exp ((ρ - s) * (u : ℂ))) (Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(s.re - ρ.re) * u)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hrate).congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
    refine Integrable.mono' hdom (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => ?_)
    rw [Complex.norm_exp]
    have hre : ((ρ - s) * (u : ℂ)).re = -(s.re - ρ.re) * u := by
      simp [Complex.mul_re]
    rw [hre]
  have htend : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun u : ℝ => ‖G u‖) = fun u => ‖(ρ - s)⁻¹‖ * Real.exp (-(s.re - ρ.re) * u) := by
      funext u
      dsimp [G]
      rw [norm_mul, Complex.norm_exp]
      have hre : ((ρ - s) * (u : ℂ)).re = -(s.re - ρ.re) * u := by
        simp [Complex.mul_re]
      rw [hre]
    rw [hnorm]
    have hlin : Tendsto (fun u : ℝ => -(s.re - ρ.re) * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖(ρ - s)⁻¹‖
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  rw [hftc]
  dsimp [G]
  simp only [mul_zero, Complex.exp_zero, mul_one, zero_sub]
  rw [← inv_neg, neg_sub]

/-- Single-block Laplace transform identity: for `blockB n < s.re`,
    `∫ u in Ioi 0, (blockF W n U u : ℂ) * exp(-s * u) = blockLaplace W n U s`. -/
lemma integral_Ioi_blockF_eq_blockLaplace (W : ℝ → ℝ) (n : ℕ) (U : ℝ) {s : ℂ}
    (hs : blockB n < s.re) :
    ∫ u in Set.Ioi (0 : ℝ), ((blockF W n U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      blockLaplace W n U s := by
  have hfun : (fun u : ℝ => ((blockF W n U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))) =
      fun u : ℝ => ∑ k ∈ Finset.range (5 * blockL W n U + 1),
        (blockRes W n U k true * Complex.exp ((blockPole W n U k true - s) * (u : ℂ)) +
         blockRes W n U k false * Complex.exp ((blockPole W n U k false - s) * (u : ℂ))) := by
    funext u
    rw [blockF_ofReal_eq_sum_exp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> congr 1 <;> ring
  rw [hfun]
  have hint_exp : ∀ (k : ℕ) (pos : Bool),
      IntegrableOn (fun u : ℝ => blockRes W n U k pos *
        Complex.exp ((blockPole W n U k pos - s) * (u : ℂ))) (Ioi 0) := by
    intro k pos
    have hrate : 0 < s.re - (blockPole W n U k pos).re := by
      dsimp [blockPole]; linarith
    have hdom : IntegrableOn (fun u : ℝ => ‖blockRes W n U k pos‖ *
        Real.exp (-(s.re - (blockPole W n U k pos).re) * u)) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 hrate).congr_fun (fun u _ => by ring_nf)
        measurableSet_Ioi).const_mul _
    refine Integrable.mono' hdom (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : ((blockPole W n U k pos - s) * (u : ℂ)).re =
        -(s.re - (blockPole W n U k pos).re) * u := by
      simp [Complex.mul_re]
    rw [hre]
  have hint_pair : ∀ k ∈ Finset.range (5 * blockL W n U + 1),
      IntegrableOn (fun u : ℝ =>
        blockRes W n U k true * Complex.exp ((blockPole W n U k true - s) * (u : ℂ)) +
        blockRes W n U k false * Complex.exp ((blockPole W n U k false - s) * (u : ℂ))) (Ioi 0) :=
    fun k _ => (hint_exp k true).add (hint_exp k false)
  rw [integral_finsetSum _ hint_pair]
  unfold blockLaplace
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (hint_exp k true) (hint_exp k false),
    integral_const_mul, integral_const_mul,
    integral_Ioi_cexp_sub (by dsimp [blockPole]; exact hs),
    integral_Ioi_cexp_sub (by dsimp [blockPole]; exact hs),
    div_eq_mul_inv, div_eq_mul_inv]

/-- **Proposition 6.5 (Conclusion 4a): Exact Laplace transform on `Re(s) > 1`.** -/
theorem laplace_gStar_eq_FStar {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Set.Ioi (0 : ℝ), ((gStar W U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      FStar W U s := by
  let F : ℕ → ℝ → ℂ := fun n u => ((blockF W n (U n) u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))
  have hrate : 0 < s.re - 1 := sub_pos.mpr hs
  have hdom_base : IntegrableOn (fun u : ℝ => Real.exp (-(s.re - 1) * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hrate).congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
  have hnorm_le : ∀ n : ℕ, ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖F n u‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-(s.re - 1) * u) := by
    intro n u hu
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-s * (u : ℂ)).re = -s.re * u := by simp [Complex.mul_re]
    rw [hre]
    have hbf := abs_blockF_le_half_pow_exp hU n (le_of_lt hu)
    calc |blockF W n (U n) u| * Real.exp (-s.re * u)
        ≤ ((1 / 2 : ℝ) ^ (n + 1) * Real.exp u) * Real.exp (-s.re * u) :=
          mul_le_mul_of_nonneg_right hbf (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) ^ (n + 1) * (Real.exp u * Real.exp (-s.re * u)) := by ring
      _ = (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-(s.re - 1) * u) := by
          rw [← Real.exp_add]; congr 2; ring
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) := by
    intro n
    have hcont : Continuous (F n) := by
      dsimp [F, blockF, superoscPoly]
      fun_prop
    refine Integrable.mono' (hdom_base.const_mul ((1 / 2 : ℝ) ^ (n + 1))) hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hnorm_le n u hu)
  have hF_sum : Summable (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖) := by
    set C : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s.re - 1) * u)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (summable_half_pow_succ.mul_right C)
    calc ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-(s.re - 1) * u) :=
          setIntegral_mono_on (hF_int n).norm (hdom_base.const_mul _) measurableSet_Ioi (hnorm_le n)
      _ = (1 / 2 : ℝ) ^ (n + 1) * C := integral_const_mul _ _
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpointwise : ∀ u ∈ Set.Ioi (0 : ℝ),
      ((gStar W U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) = ∑' n, F n u := by
    intro u hu
    have hs_real : Summable (fun n => blockF W n (U n) u) :=
      (series_summable_norm hU (le_of_lt hu)).of_norm
    unfold gStar
    rw [Complex.ofReal_tsum]
    dsimp [F]
    rw [tsum_mul_right]
  have hEqInt : ∫ u in Set.Ioi (0 : ℝ), ((gStar W U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), ∑' n, F n u :=
    setIntegral_congr_fun measurableSet_Ioi hpointwise
  rw [hEqInt, ← hswap]
  unfold FStar
  congr 1
  funext n
  exact integral_Ioi_blockF_eq_blockLaplace W n (U n) (lt_trans (blockB_lt_one n) hs)

/-! ### Local tail holomorphy, global pole injectivity, holomorphy on `Pᶜ`, and simple poles -/

/-- Distance lower bound: if `|s.im| + 1 ≤ n + 1`, every pole of block `n` has `‖s - ρ‖ ≥ 1`. -/
lemma one_le_norm_sub_blockPole {W : ℝ → ℝ} {n : ℕ} {U : ℝ} {s : ℂ}
    (him : |s.im| + 1 ≤ (n : ℝ) + 1) (k : ℕ) (pos : Bool) :
    1 ≤ ‖s - blockPole W n U k pos‖ := by
  have hfreq : (n : ℝ) + 1 ≤ blockFreq W n U k := blockFreq_ge_succ W n U k
  have hpole_im : |(blockPole W n U k pos).im| = blockFreq W n U k := by
    dsimp [blockPole]
    rw [abs_mul, abs_of_pos (blockFreq_pos W n U k)]
    cases pos <;> norm_num
  have habs : |(blockPole W n U k pos).im| - |s.im| ≤ |s.im - (blockPole W n U k pos).im| := by
    have h := abs_sub_abs_le_abs_sub (blockPole W n U k pos).im s.im
    rw [abs_sub_comm] at h
    exact h
  calc (1 : ℝ) ≤ (n : ℝ) + 1 - |s.im| := by linarith
    _ ≤ |(blockPole W n U k pos).im| - |s.im| := by linarith
    _ ≤ |s.im - (blockPole W n U k pos).im| := habs
    _ = |(s - blockPole W n U k pos).im| := rfl
    _ ≤ ‖s - blockPole W n U k pos‖ := Complex.abs_im_le_norm _

/-- Uniform geometric norm bound on `blockLaplace W n (U n) s` when `|s.im| + 1 ≤ n + 1`. -/
lemma norm_blockLaplace_le {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) {n : ℕ} {s : ℂ}
    (him : |s.im| + 1 ≤ (n : ℝ) + 1) :
    ‖blockLaplace W n (U n) s‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold blockLaplace
  set L := blockL W n (U n)
  have hterm : ∀ k ∈ Finset.range (5 * L + 1),
      ‖blockRes W n (U n) k true / (s - blockPole W n (U n) k true) +
       blockRes W n (U n) k false / (s - blockPole W n (U n) k false)‖ ≤
      blockA W n (U n) * |superoscCoeff L k| := by
    intro k _
    have hp : 1 ≤ ‖s - blockPole W n (U n) k true‖ := one_le_norm_sub_blockPole him k true
    have hm : 1 ≤ ‖s - blockPole W n (U n) k false‖ := one_le_norm_sub_blockPole him k false
    have h1 : ‖blockRes W n (U n) k true / (s - blockPole W n (U n) k true)‖ ≤
        blockA W n (U n) * |superoscCoeff L k| / 2 := by
      rw [norm_div, blockRes_norm]
      exact div_le_self (by positivity [blockA_pos W n (U n)]) hp
    have h2 : ‖blockRes W n (U n) k false / (s - blockPole W n (U n) k false)‖ ≤
        blockA W n (U n) * |superoscCoeff L k| / 2 := by
      rw [norm_div, blockRes_norm]
      exact div_le_self (by positivity [blockA_pos W n (U n)]) hm
    calc _ ≤ ‖blockRes W n (U n) k true / (s - blockPole W n (U n) k true)‖ +
             ‖blockRes W n (U n) k false / (s - blockPole W n (U n) k false)‖ := norm_add_le _ _
      _ ≤ blockA W n (U n) * |superoscCoeff L k| / 2 +
          blockA W n (U n) * |superoscCoeff L k| / 2 := add_le_add h1 h2
      _ = blockA W n (U n) * |superoscCoeff L k| := by ring
  have hpow_le : ((2 : ℝ) ^ (3 * L))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  calc ‖∑ k ∈ Finset.range (5 * L + 1),
          (blockRes W n (U n) k true / (s - blockPole W n (U n) k true) +
           blockRes W n (U n) k false / (s - blockPole W n (U n) k false))‖
      ≤ ∑ k ∈ Finset.range (5 * L + 1),
          ‖blockRes W n (U n) k true / (s - blockPole W n (U n) k true) +
           blockRes W n (U n) k false / (s - blockPole W n (U n) k false)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (5 * L + 1), blockA W n (U n) * |superoscCoeff L k| :=
        Finset.sum_le_sum hterm
    _ = blockA W n (U n) * ∑ k ∈ Finset.range (5 * L + 1), |superoscCoeff L k| :=
        (Finset.mul_sum ..).symm
    _ ≤ blockA W n (U n) * (2 : ℝ) ^ (11 * L) :=
        mul_le_mul_of_nonneg_left (superoscCoeff_abs_sum_le L (one_le_blockL W n (U n)))
          (blockA_pos W n (U n)).le
    _ = Real.exp (-blockDelta n * U n) * ((2 : ℝ) ^ (3 * L))⁻¹ :=
        blockA_mul_two_pow_eleven W n (U n)
    _ ≤ Real.exp (-blockDelta n * U n) * 1 := by gcongr
    _ = Real.exp (-blockDelta n * U n) := mul_one _
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) := exp_neg_delta_U_le_half_pow hU n

/-- Every `s : ℂ` has a summable series `∑' n, blockLaplace W n (U n) s`. -/
lemma summable_blockLaplace {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) (s : ℂ) :
    Summable (fun n => blockLaplace W n (U n) s) := by
  let N₀ : ℕ := Nat.ceil (|s.im| + 1)
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N₀ + 1)) :=
    summable_half_pow_shift N₀
  refine Summable.of_norm_bounded hgeom fun m => ?_
  have him : |s.im| + 1 ≤ ((m + N₀ : ℕ) : ℝ) + 1 := by
    have h1 : |s.im| + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact norm_blockLaplace_le hU him

/-- **Tail Holomorphy Workhorse:** For any center `z₀ : ℂ` and cutoff `N₀ ≥ |z₀.im| + 1`,
    the tail series `∑' m, blockLaplace W (m + N₀) (U (m + N₀)) s` is holomorphic on `Metric.ball z₀ 1`! -/
lemma differentiableOn_FStar_tail {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U)
    (z₀ : ℂ) {N₀ : ℕ} (hN₀ : |z₀.im| + 1 ≤ (N₀ : ℝ)) :
    DifferentiableOn ℂ
      (fun s => ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s)
      (Metric.ball z₀ 1) := by
  have him_ball : ∀ (m : ℕ) (s : ℂ), s ∈ Metric.ball z₀ 1 →
      |s.im| + 1 ≤ ((m + N₀ : ℕ) : ℝ) + 1 := by
    intro m s hs
    have hdist : ‖s - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hdiff_im : |s.im - z₀.im| < 1 :=
      lt_of_le_of_lt (Complex.abs_im_le_norm (s - z₀)) hdist
    have hsim : |s.im| < |z₀.im| + 1 := by
      have := abs_sub_abs_le_abs_sub s.im z₀.im
      linarith
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N₀ + 1)) :=
    summable_half_pow_shift N₀
  refine differentiableOn_tsum_of_summable_norm hgeom (fun m => ?_) Metric.isOpen_ball
    (fun m s hs => norm_blockLaplace_le hU (him_ball m s hs))
  -- Each term `blockLaplace W (m + N₀) (U (m + N₀))` is differentiable on `Metric.ball z₀ 1`
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  unfold blockLaplace
  refine DifferentiableAt.fun_sum fun k _ => ?_
  have hne_p : s - blockPole W (m + N₀) (U (m + N₀)) k true ≠ 0 := by
    have h1 := one_le_norm_sub_blockPole (W := W) (U := U (m + N₀)) (him_ball m s hs) k true
    intro h0; rw [h0, norm_zero] at h1; linarith
  have hne_m : s - blockPole W (m + N₀) (U (m + N₀)) k false ≠ 0 := by
    have h1 := one_le_norm_sub_blockPole (W := W) (U := U (m + N₀)) (him_ball m s hs) k false
    intro h0; rw [h0, norm_zero] at h1; linarith
  have hd_p : DifferentiableAt ℂ
      (fun w => blockRes W (m + N₀) (U (m + N₀)) k true / (w - blockPole W (m + N₀) (U (m + N₀)) k true)) s :=
    (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _)) hne_p
  have hd_m : DifferentiableAt ℂ
      (fun w => blockRes W (m + N₀) (U (m + N₀)) k false / (w - blockPole W (m + N₀) (U (m + N₀)) k false)) s :=
    (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _)) hne_m
  exact hd_p.add hd_m

/-- **Global Pole Injectivity:** Distinct triples `(n, k, pos)` yield pairwise distinct complex poles! -/
lemma blockPole_injective (W : ℝ → ℝ) (U : ℕ → ℝ)
    {n₁ n₂ k₁ k₂ : ℕ} {p₁ p₂ : Bool}
    (h : blockPole W n₁ (U n₁) k₁ p₁ = blockPole W n₂ (U n₂) k₂ p₂) :
    n₁ = n₂ ∧ k₁ = k₂ ∧ p₁ = p₂ := by
  have hre : blockB n₁ = blockB n₂ := congrArg Complex.re h
  have hn : n₁ = n₂ := blockB_strictMono.injective hre
  subst hn
  have him : (if p₁ then (1 : ℝ) else -1) * blockFreq W n₁ (U n₁) k₁ =
      (if p₂ then (1 : ℝ) else -1) * blockFreq W n₁ (U n₁) k₂ := congrArg Complex.im h
  have hf1 : 0 < blockFreq W n₁ (U n₁) k₁ := blockFreq_pos W n₁ (U n₁) k₁
  have hf2 : 0 < blockFreq W n₁ (U n₁) k₂ := blockFreq_pos W n₁ (U n₁) k₂
  have hp : p₁ = p₂ := by
    cases p₁ <;> cases p₂ <;> simp at him ⊢ <;> linarith
  subst hp
  have hfreq_eq : blockFreq W n₁ (U n₁) k₁ = blockFreq W n₁ (U n₁) k₂ := by
    cases p₁ <;> simp at him <;> linarith
  unfold blockFreq at hfreq_eq
  have hKpos : blockK W (U n₁) ≠ 0 := (blockK_pos W (U n₁)).ne'
  have hnat_eq : ((blockL W n₁ (U n₁) + k₁ : ℕ) : ℝ) = ((blockL W n₁ (U n₁) + k₂ : ℕ) : ℝ) := by
    have := congrArg (fun t => t * blockK W (U n₁)) hfreq_eq
    simpa [div_mul_cancel₀ _ hKpos] using this
  have hk_nat : blockL W n₁ (U n₁) + k₁ = blockL W n₁ (U n₁) + k₂ := Nat.cast_injective hnat_eq
  exact ⟨rfl, by omega, rfl⟩

/-- **Proposition 6.5 (Conclusion 4b): `FStar` is holomorphic on the complement of `poleSet W U`.** -/
theorem FStar_differentiableOn_compl_poles {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U) :
    DifferentiableOn ℂ (FStar W U) (poleSet W U)ᶜ := by
  intro z₀ hz₀
  apply DifferentiableAt.differentiableWithinAt
  let N₀ : ℕ := Nat.ceil (|z₀.im| + 1)
  have hN₀ : |z₀.im| + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hsplit : FStar W U = fun s =>
      (∑ n ∈ Finset.range N₀, blockLaplace W n (U n) s) +
        ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s := by
    funext s
    unfold FStar
    exact ((summable_blockLaplace hU s).sum_add_tsum_nat_add N₀).symm
  rw [hsplit]
  have hd_tail : DifferentiableAt ℂ
      (fun s => ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s) z₀ :=
    (differentiableOn_FStar_tail hU z₀ hN₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hd_fin : DifferentiableAt ℂ (fun s => ∑ n ∈ Finset.range N₀, blockLaplace W n (U n) s) z₀ := by
    refine DifferentiableAt.fun_sum fun n _ => ?_
    unfold blockLaplace
    refine DifferentiableAt.fun_sum fun k hk => ?_
    have hk_le : k ≤ 5 * blockL W n (U n) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne_p : z₀ - blockPole W n (U n) k true ≠ 0 := by
      intro h0
      apply hz₀
      exact ⟨n, k, true, hk_le, sub_eq_zero.mp h0⟩
    have hne_m : z₀ - blockPole W n (U n) k false ≠ 0 := by
      intro h0
      apply hz₀
      exact ⟨n, k, false, hk_le, sub_eq_zero.mp h0⟩
    have hd_p : DifferentiableAt ℂ
        (fun w => blockRes W n (U n) k true / (w - blockPole W n (U n) k true)) z₀ :=
      (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _)) hne_p
    have hd_m : DifferentiableAt ℂ
        (fun w => blockRes W n (U n) k false / (w - blockPole W n (U n) k false)) z₀ :=
      (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _)) hne_m
    exact hd_p.add hd_m
  exact hd_fin.add hd_tail

/-- Helper: `(s - ρ) * (c / (s - ρ'))` tends to `c` if `ρ' = ρ` and to `0` if `ρ' ≠ ρ` along `𝓝[≠] ρ`. -/
private lemma tendsto_mul_div_sub_pole (ρ ρ' c : ℂ) :
    Tendsto (fun s : ℂ => (s - ρ) * (c / (s - ρ'))) (nhdsWithin ρ {ρ}ᶜ)
      (𝓝 (if ρ' = ρ then c else 0)) := by
  by_cases h : ρ' = ρ
  · subst h
    rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - ρ' ≠ 0 := sub_ne_zero.mpr hs
    exact (mul_div_cancel₀ c hne).symm
  · rw [if_neg h]
    have hne : ρ - ρ' ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hcont : ContinuousAt (fun s : ℂ => (s - ρ) * (c / (s - ρ'))) ρ :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))

/-- **Proposition 6.5 (Conclusion 4c): Every `ρ ∈ poleSet W U` is an exact simple pole with
    strictly nonzero residue `blockRes W n₀ (U n₀) k₀ p₀ ≠ 0`.** -/
theorem FStar_simple_pole_of_mem_poleSet {W : ℝ → ℝ} {U : ℕ → ℝ} (hU : AdmissibleSeq W U)
    {ρ : ℂ} (hρ : ρ ∈ poleSet W U) :
    ∃ r : ℂ, r ≠ 0 ∧
      Tendsto (fun s => (s - ρ) * FStar W U s) (nhdsWithin ρ {ρ}ᶜ) (𝓝 r) := by
  rcases hρ with ⟨n₀, k₀, p₀, hk₀, rfl⟩
  set ρ := blockPole W n₀ (U n₀) k₀ p₀
  set r := blockRes W n₀ (U n₀) k₀ p₀
  refine ⟨r, blockRes_ne_zero W n₀ (U n₀) hk₀ p₀, ?_⟩
  let N₀ : ℕ := max (n₀ + 1) (Nat.ceil (|ρ.im| + 1))
  have hn₀_lt : n₀ < N₀ := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_left _ _)
  have hN₀_ge : |ρ.im| + 1 ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (n₀ + 1) (Nat.ceil (|ρ.im| + 1)))
  have hsplit : (fun s => (s - ρ) * FStar W U s) = fun s =>
      (∑ n ∈ Finset.range N₀, (s - ρ) * blockLaplace W n (U n) s) +
        (s - ρ) * ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s := by
    funext s
    unfold FStar
    rw [← (summable_blockLaplace hU s).sum_add_tsum_nat_add N₀, mul_add, Finset.mul_sum]
  rw [hsplit]
  -- 1. Tail piece tends to `0` since the tail is holomorphic (hence continuous) at `ρ`
  have htail_tend : Tendsto
      (fun s => (s - ρ) * ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s)
      (nhdsWithin ρ {ρ}ᶜ) (𝓝 0) := by
    have hcont_tail : ContinuousAt
        (fun s => ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s) ρ :=
      ((differentiableOn_FStar_tail hU ρ hN₀_ge).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
    have hcont : ContinuousAt
        (fun s => (s - ρ) * ∑' m : ℕ, blockLaplace W (m + N₀) (U (m + N₀)) s) ρ :=
      (continuousAt_id.sub continuousAt_const).mul hcont_tail
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- 2. Finite prefix tends to `r` by global pole injectivity
  have hfin_tend : Tendsto
      (fun s => ∑ n ∈ Finset.range N₀, (s - ρ) * blockLaplace W n (U n) s)
      (nhdsWithin ρ {ρ}ᶜ) (𝓝 r) := by
    have hblock : ∀ n ∈ Finset.range N₀,
        Tendsto (fun s => (s - ρ) * blockLaplace W n (U n) s) (nhdsWithin ρ {ρ}ᶜ)
          (𝓝 (∑ k ∈ Finset.range (5 * blockL W n (U n) + 1),
            ((if blockPole W n (U n) k true = ρ then blockRes W n (U n) k true else 0) +
             (if blockPole W n (U n) k false = ρ then blockRes W n (U n) k false else 0)))) := by
      intro n _
      have heq : (fun s => (s - ρ) * blockLaplace W n (U n) s) =
          fun s => ∑ k ∈ Finset.range (5 * blockL W n (U n) + 1),
            ((s - ρ) * (blockRes W n (U n) k true / (s - blockPole W n (U n) k true)) +
             (s - ρ) * (blockRes W n (U n) k false / (s - blockPole W n (U n) k false))) := by
        funext s
        unfold blockLaplace
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
      rw [heq]
      refine tendsto_finsetSum _ fun k _ => ?_
      exact (tendsto_mul_div_sub_pole ρ (blockPole W n (U n) k true) (blockRes W n (U n) k true)).add
        (tendsto_mul_div_sub_pole ρ (blockPole W n (U n) k false) (blockRes W n (U n) k false))
    have hsum_tend := tendsto_finsetSum (Finset.range N₀) hblock
    -- Evaluate the finite sum of Kronecker deltas to `r` via `blockPole_injective`
    have hval : ∑ n ∈ Finset.range N₀,
        ∑ k ∈ Finset.range (5 * blockL W n (U n) + 1),
          ((if blockPole W n (U n) k true = ρ then blockRes W n (U n) k true else 0) +
           (if blockPole W n (U n) k false = ρ then blockRes W n (U n) k false else 0)) = r := by
      rw [Finset.sum_eq_single n₀]
      · rw [Finset.sum_eq_single k₀]
        · cases p₀
          · have hneq : blockPole W n₀ (U n₀) k₀ true ≠ blockPole W n₀ (U n₀) k₀ false := by
              intro heq
              have := (blockPole_injective W U heq).2.2
              cases this
            simp [ρ, r, hneq]
          · have hneq : blockPole W n₀ (U n₀) k₀ false ≠ blockPole W n₀ (U n₀) k₀ true := by
              intro heq
              have := (blockPole_injective W U heq).2.2
              cases this
            simp [ρ, r, hneq]
        · intro k _ hkne
          have h1 : blockPole W n₀ (U n₀) k true ≠ ρ := fun heq =>
            hkne (blockPole_injective W U heq).2.1
          have h2 : blockPole W n₀ (U n₀) k false ≠ ρ := fun heq =>
            hkne (blockPole_injective W U heq).2.1
          simp [h1, h2]
        · intro hnot
          exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · intro n _ hnne
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1 : blockPole W n (U n) k true ≠ ρ := fun heq =>
          hnne (blockPole_injective W U heq).1
        have h2 : blockPole W n (U n) k false ≠ ρ := fun heq =>
          hnne (blockPole_injective W U heq).1
        simp [h1, h2]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr hn₀_lt)
    rwa [hval] at hsum_tend
  simpa using hfin_tend.add htail_tend

/-- **Proposition 6.5 (Conclusion 4d-i): Every pole has real part strictly `< 1`.** -/
theorem poleSet_re_lt_one (W : ℝ → ℝ) (U : ℕ → ℝ) :
    ∀ ρ ∈ poleSet W U, ρ.re < 1 := by
  intro ρ hρ
  rcases hρ with ⟨n, k, pos, _, rfl⟩
  exact blockB_lt_one n

/-- **Proposition 6.5 (Conclusion 4d-ii): The supremum of pole real parts is `1` (unattained!).** -/
theorem poleSet_re_isLUB_one (W : ℝ → ℝ) (U : ℕ → ℝ) :
    IsLUB (Complex.re '' poleSet W U) 1 := by
  constructor
  · intro x hx
    rcases hx with ⟨ρ, hρ, rfl⟩
    exact (poleSet_re_lt_one W U ρ hρ).le
  · intro x hx
    by_contra hlt
    push Not at hlt
    have hpos : 0 < 1 - x := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
    have hmem : blockB n ∈ Complex.re '' poleSet W U := by
      refine ⟨blockPole W n (U n) 0 true, ⟨n, 0, true, Nat.zero_le _, rfl⟩, rfl⟩
    have hle : blockB n ≤ x := hx hmem
    have hgt : x < blockB n := by
      unfold blockB
      have h1 : 1 / ((n : ℝ) + 3) < 1 - x := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (1 - x) * (n : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hn
          linarith
        nlinarith
      linarith
    linarith

/-! ## Part 6: Master Theorem — Paper 2, Proposition 6.5 (`prop:superosc-series`) -/

/-- **Paper 2, Proposition 6.5 (`prop:superosc-series`, Tier A):**
    For EVERY positive width function `W : ℝ → ℝ` with `W(U) = o(U)` as `U → +∞`, there exists an
    inductively chosen strictly increasing sequence `U : ℕ → ℝ` (`1 ≤ U 0`, `∀ n, 2 * U n ≤ U (n + 1)`)
    such that `g_* u := ∑' n, blockF W n (U n) u` and its explicit meromorphic series
    `FStar W U s := ∑' n, blockLaplace W n (U n) s` satisfy ALL FOUR conclusions of Proposition 6.5:
    1. Absolute convergence on `[0, ∞)`;
    2. Global exponential bound `|g_* u| ≤ exp(u)` for all `u ≥ 0`;
    3. Window nonpositivity `g_* u ≤ 0` on every `I_n = [U_n, U_n + W(U_n)]`;
    4. Exact Laplace transform `∫_{u > 0} g_*(u) e^{-su} du = FStar(s)` on `Re(s) > 1`, holomorphy
       of `FStar` on `(poleSet W U)ᶜ`, actual simple poles with nonzero residue at every
       `ρ ∈ poleSet W U`, and unattained pole real-part supremum `1` (`∀ ρ ∈ P, ρ.re < 1` and
       `IsLUB (Complex.re '' P) 1`). -/
theorem prop_6_5_superosc_series (W : ℝ → ℝ)
    (hW_pos : ∀ U > 0, 0 < W U)
    (hW_o : Tendsto (fun U => W U / U) atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ,
      1 ≤ U 0 ∧
      (∀ n, 2 * U n ≤ U (n + 1)) ∧
      StrictMono U ∧
      -- (1) Absolute convergence on `[0, ∞)`
      (∀ u : ℝ, 0 ≤ u → Summable (fun n => ‖blockF W n (U n) u‖)) ∧
      -- (2) Global exponential bound on `[0, ∞)`
      (∀ u : ℝ, 0 ≤ u → |gStar W U u| ≤ Real.exp u) ∧
      -- (3) Window nonpositivity on every `I_n = [U_n, U_n + W(U_n)]`
      (∀ n : ℕ, ∀ u ∈ Set.Icc (U n) (U n + W (U n)), gStar W U u ≤ 0) ∧
      -- (4a) Exact Laplace transform on `Re(s) > 1`
      (∀ s : ℂ, 1 < s.re →
        ∫ u in Set.Ioi (0 : ℝ), ((gStar W U u : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) =
          FStar W U s) ∧
      -- (4b) Meromorphic continuation: holomorphic on `(poleSet W U)ᶜ`
      DifferentiableOn ℂ (FStar W U) (poleSet W U)ᶜ ∧
      -- (4c) Every point of `poleSet W U` is an exact simple pole with nonzero residue
      (∀ ρ ∈ poleSet W U, ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s => (s - ρ) * FStar W U s) (nhdsWithin ρ {ρ}ᶜ) (𝓝 r)) ∧
      -- (4d) Unattained supremum `1` of pole real parts
      (∀ ρ ∈ poleSet W U, ρ.re < 1) ∧
      IsLUB (Complex.re '' poleSet W U) 1 := by
  obtain ⟨U, hU⟩ := exists_admissibleSeq hW_pos hW_o
  exact ⟨U,
    hU.u0_ge_one,
    hU.step_double,
    hU.strictMono,
    fun _ hu => series_summable_norm hU hu,
    fun _ hu => gStar_abs_le_exp hU hu,
    fun n _ hu => gStar_nonpos_on_window hU n hu,
    fun _ hs => laplace_gStar_eq_FStar hU hs,
    FStar_differentiableOn_compl_poles hU,
    fun _ hρ => FStar_simple_pole_of_mem_poleSet hU hρ,
    poleSet_re_lt_one W U,
    poleSet_re_isLUB_one W U⟩

end SubPolySuperoscSeries

#print axioms SubPolySuperoscSeries.superoscillation_exact_remainder
#print axioms SubPolySuperoscSeries.superoscillation_arc_bound
#print axioms SubPolySuperoscSeries.superosc_choose_mul_sum
#print axioms SubPolySuperoscSeries.superoscPoly5_monomial_expansion
#print axioms SubPolySuperoscSeries.superoscCoeff_ne_zero
#print axioms SubPolySuperoscSeries.superoscCoeff_abs_sum_le
#print axioms SubPolySuperoscSeries.superoscPoly5_norm_le_of_norm_one
#print axioms SubPolySuperoscSeries.exists_admissibleSeq
#print axioms SubPolySuperoscSeries.series_summable_norm
#print axioms SubPolySuperoscSeries.gStar_abs_le_exp
#print axioms SubPolySuperoscSeries.gStar_nonpos_on_window
#print axioms SubPolySuperoscSeries.laplace_gStar_eq_FStar
#print axioms SubPolySuperoscSeries.FStar_differentiableOn_compl_poles
#print axioms SubPolySuperoscSeries.FStar_simple_pole_of_mem_poleSet
#print axioms SubPolySuperoscSeries.poleSet_re_lt_one
#print axioms SubPolySuperoscSeries.poleSet_re_isLUB_one
#print axioms SubPolySuperoscSeries.prop_6_5_superosc_series
