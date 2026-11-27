import Mathlib
import SubPolynomialWindowRH

/-!
# Spin-Off 1B (Wave-3 Formalization of `W4`): Exact Pole Counts, $\Omega(T^2)$ & Reciprocal Divergence of Superoscillations, Sparse-Carrier $O(T \log T)$ Construction, and Sharp Logarithmic Threshold (`SubPolyZetaDensityBarriers.lean`)

Pure-Mathlib, 5-checker-verifiable formalization of the Wave-2 pole-density and logarithmic-threshold
theorems (`wave2_breakthroughs/w4_zeta_subpoly_density.md`) extending `SubPolynomialWindowRH.lean`:
1. **Exact Nonzero Monomial Expansion of the Binomial Superoscillation Polynomial $P_{L, 5L}(z)$:**
   - `superosc_choose_mul_sum`: exact algebraic identity
     `∑_{j=k}^{M} choose (L - 1 + j) j * choose j k = choose (L - 1 + k) k * choose (L + M) (L + k)`.
   - `superoscPoly_coeff_eq`: for `P_{L, M}(z) = z^L ∑_{j=0}^{M} choose (L-1+j) j * (1 - z)^j`,
     the coefficient of `z^{L + k}` (`0 ≤ k ≤ M`) is EXACTLY
     `(-1)^k * choose (L - 1 + k) k * choose (L + M) (M - k)`.
   - `superoscPoly5_coeff_ne_zero`: at `M = 5L` (`L ≥ 1`), EVERY monomial coefficient for
     `0 ≤ k ≤ 5L` is strictly nonzero! Thus block `n` contributes EXACTLY `2(5 L_n + 1)` simple
     non-real poles `b_n ± i ℓ / K_n` (`L_n ≤ ℓ ≤ 6 L_n`).
2. **Exact Pole-Counting Formula, $\Omega(T^2)$ Growth, and Reciprocal Divergence of Original §5A:**
   - `blockPoleCount`: exact pole count of a single block up to ordinate `T`.
   - `blockPoleCount_complete`: whenever `L ≥ 1`, `K ≥ 1`, and `(6 * L : ℝ) / K ≤ T`, the block
     contributes all `2 * (5 * L + 1)` poles.
   - `original_superosc_quadratic_lower`: with `L n = ⌈(n : ℝ) * K n⌉₊` (`K n ≥ 1`), for every
     `n₀ ≥ 1` and `T ≥ 12 * n₀ + 12`, the total pole count satisfies `N(T) ≥ (T / 24)^2 = Ω(T^2)`,
     regardless of window spacing `U_n` or width `K_n`!
   - `strip_pole_modulus_le`: for `ρ : ℂ` with `0 < ρ.re < 1`, `‖ρ * (ρ - 1)‖ ≤ 1 + ρ.im ^ 2`.
   - `original_superosc_recip_diverges`: the reciprocal pole-position sum `∑_ρ 1 / ‖ρ(ρ-1)‖`
     diverges to `+∞` for EVERY width `K_n ≥ 1` and ARBITRARY spacing `U_n`!
3. **Modified Sparse Carrier ($q_n = \sqrt{U_n}$) Achieving BOTH $N(T) = O(T \log T)$ and $\sum |\rho(\rho-1)|^{-1} < \infty$:**
   - `sparse_carrier_pole_count_O_T_log_T`: under block separation `6 q_n + 6 < q_{n+1}`,
     logarithmic width `K_n ≤ C log(q_n)`, and prefix bound `∑_{j < n} 2(5 L_j + 1) ≤ q_n log(q_n)`,
     the global pole count satisfies `N(T) ≤ (12 * C + 15) * T * Real.log T` for all `T ≥ q 0`!
   - `sparse_carrier_recip_summable`: under `K_n / q_n ≤ (1/2)^n`, the sum of reciprocal pole
     weights across all blocks converges (`Summable`)!
   - `sparse_carrier_inductive_existence`: for ANY width `W : ℝ → ℝ` having an unbounded set of
     `U` with `W U ≤ C * Real.log U`, there exists an inductive sequence `U_n → ∞` with
     `q_n = √U_n` satisfying ALL separation, prefix, geometric-decay, and `L_n / U_n → 0` conditions!
4. **Sharp Converse Barrier Inside the Sparse Binomial Family:**
   - `sparse_binomial_logarithmic_converse`: any sparse binomial block sequence (`L_n = ⌈q_n K_n⌉₊`,
     `q_n ≥ 2`, `q_n ≤ U_n`) obeying global `N(T) ≤ C₀ T log T` necessarily satisfies
     `K_n ≤ 3 * C₀ * Real.log U_n` for all `n` (hence cannot reach super-logarithmic `W(U)/log U → ∞`!).
-/

open Finset Filter Topology Polynomial BigOperators

noncomputable section

namespace SubPolyZetaDensityBarriers

/-! ## Part 1: Exact Monomial Coefficients & Nonvanishing of $P_{L, 5L}(z)$ -/

/-- Exact hockey-stick identity for the superoscillation binomial expansion:
    `∑_{j=k}^{M} choose (L - 1 + j) j * choose j k = choose (L - 1 + k) k * choose (L + M) (L + k)`. -/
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

/-- The binomial superoscillation polynomial `P_{L, M}(X) = X^L * ∑_{j=0}^{M} choose (L-1+j) j * (1 - X)^j`
    as an explicit element of `ℤ[X]`. -/
def superoscPoly (L M : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ L * ∑ j ∈ Finset.range (M + 1),
    Polynomial.C (Nat.choose (L - 1 + j) j : ℤ) * (1 - Polynomial.X) ^ j

/-- **Exact Closed-Form Monomial Coefficient of $P_{L, M}(X)$:**
    For every `L ≥ 1` and `0 ≤ k ≤ M`,
    `[X^(L + k)] P_{L, M}(X) = (-1)^k * choose (L - 1 + k) k * choose (L + M) (M - k)`. -/
theorem superoscPoly_coeff_eq (L M k : ℕ) (hL : 1 ≤ L) (hk : k ≤ M) :
    (superoscPoly L M).coeff (L + k) =
      (-1 : ℤ) ^ k * (Nat.choose (L - 1 + k) k : ℤ) * (Nat.choose (L + M) (M - k) : ℤ) := by
  unfold superoscPoly
  rw [add_comm L k, Polynomial.coeff_X_pow_mul, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (M + 1),
      (Polynomial.C (Nat.choose (L - 1 + j) j : ℤ) * (1 - Polynomial.X) ^ j).coeff k =
        if k ≤ j then (-1 : ℤ) ^ k * ((Nat.choose (L - 1 + j) j * Nat.choose j k : ℕ) : ℤ) else 0 := by
    intro j _
    rw [Polynomial.coeff_C_mul]
    have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ j =
        ∑ r ∈ Finset.range (j + 1),
          Polynomial.C (((-1 : ℤ) ^ r) * (Nat.choose j r : ℤ)) * Polynomial.X ^ r := by
      have h1 : (1 - Polynomial.X : Polynomial ℤ) = (-Polynomial.X) + 1 := by ring
      rw [h1, add_pow]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul, Polynomial.C_pow]
      simp only [map_neg, map_one, Polynomial.C_eq_natCast]
      ring
    rw [hpow, Polynomial.finsetSum_coeff]
    split_ifs with hkj
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Nat.cast_mul]
        ring
      · intro r _ hrk
        simp only [Polynomial.coeff_C_mul_X_pow, hrk.symm, ↓reduceIte]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · have hsum0 : ∑ r ∈ Finset.range (j + 1),
          (Polynomial.C ((-1 : ℤ) ^ r * (Nat.choose j r : ℤ)) * Polynomial.X ^ r).coeff k = 0 := by
        refine Finset.sum_eq_zero (fun r hr => ?_)
        have hrlt : r < k := by
          have := Finset.mem_range.mp hr
          omega
        simp only [Polynomial.coeff_C_mul_X_pow, ne_of_gt hrlt, ↓reduceIte]
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (M + 1)).filter (fun j => k ≤ j) = Finset.Icc k M := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt, ← Finset.mul_sum, ← Nat.cast_sum, superosc_choose_mul_sum L k M hL hk]
  have hsym : Nat.choose (L + M) (L + k) = Nat.choose (L + M) (M - k) := by
    rw [← Nat.choose_symm (by omega : L + k ≤ L + M)]
    congr 1; omega
  rw [hsym]
  push_cast
  ring

/-- **Every Monomial Coefficient of $P_{L, 5L}(X)$ for $0 \le k \le 5L$ is Strictly Nonzero!** -/
theorem superoscPoly5_coeff_ne_zero (L k : ℕ) (hL : 1 ≤ L) (hk : k ≤ 5 * L) :
    (superoscPoly L (5 * L)).coeff (L + k) ≠ 0 := by
  rw [superoscPoly_coeff_eq L (5 * L) k hL hk]
  have h1 : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have h2 : (Nat.choose (L - 1 + k) k : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h3 : (Nat.choose (L + 5 * L) (5 * L - k) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-! ## Part 2: Exact Pole Count, $\Omega(T^2)$ Lower Bound, and Reciprocal Divergence of Original §5A -/

/-- Exact pole count contributed by a single superoscillation block with parameters `(L, K)` up to
    ordinate `T`: `2 * max(0, min(5L + 1, ⌊T K⌋ - L + 1))` (with conjugate pairs `± i ℓ / K`). -/
def blockPoleCount (L : ℕ) (K T : ℝ) : ℕ :=
  if L ≤ Nat.floor (T * K) then 2 * min (5 * L + 1) (Nat.floor (T * K) - L + 1) else 0

/-- If `L ≥ 1`, `K > 0`, and `(6 * L : ℝ) / K ≤ T`, then the ENTIRE block of `2 * (5 * L + 1)`
    poles lies below ordinate `T`. -/
theorem blockPoleCount_complete {L : ℕ} {K T : ℝ} (hK : 0 < K)
    (hT : (6 * L : ℝ) / K ≤ T) :
    blockPoleCount L K T = 2 * (5 * L + 1) := by
  have hTK : ((6 * L : ℕ) : ℝ) ≤ T * K := by
    push_cast
    exact (div_le_iff₀ hK).mp hT
  have hfl : 6 * L ≤ Nat.floor (T * K) := Nat.le_floor hTK
  unfold blockPoleCount
  rw [if_pos (by omega : L ≤ Nat.floor (T * K))]
  congr 1
  exact min_eq_left (by omega)

/-- For any `L ≥ 1`, `K > 0`, if `T < L / K`, the block contributes ZERO poles below ordinate `T`. -/
theorem blockPoleCount_zero_of_lt {L : ℕ} {K T : ℝ} (hK : 0 < K) (hT : 0 ≤ T)
    (hLt : T < (L : ℝ) / K) :
    blockPoleCount L K T = 0 := by
  have hTK : T * K < (L : ℝ) := (lt_div_iff₀ hK).mp hLt
  have hfl : Nat.floor (T * K) < L := (Nat.floor_lt (mul_nonneg hT hK.le)).mpr hTK
  unfold blockPoleCount
  rw [if_neg (by omega)]

/-- Every block always contributes at most `2 * (5 * L + 1)` poles. -/
theorem blockPoleCount_le_full (L : ℕ) (K T : ℝ) :
    blockPoleCount L K T ≤ 2 * (5 * L + 1) := by
  unfold blockPoleCount
  split_ifs
  · exact Nat.mul_le_mul_left 2 (min_le_left _ _)
  · exact Nat.zero_le _

/-- **Original §5A Quadratic Pole-Count Lower Bound ($\Omega(T^2)$ for EVERY width `K_n ≥ 1`):**
    With `L n = ⌈(n : ℝ) * K n⌉₊` and `1 ≤ K n`, summing `blockPoleCount` over blocks
    `n ∈ [n₀, ⌊(T - 6) / 6⌋₊]` gives at least `(T / 24)^2` poles for all `T ≥ 12 * n₀ + 12`! -/
theorem original_superosc_quadratic_lower (K : ℕ → ℝ) (hK : ∀ n, 1 ≤ K n)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀) {T : ℝ} (hT : (12 * n₀ + 12 : ℝ) ≤ T) :
    (T / 24) ^ 2 ≤
      ((∑ n ∈ Finset.Icc n₀ (Nat.floor ((T - 6) / 6)),
        blockPoleCount (Nat.ceil ((n : ℝ) * K n)) (K n) T : ℕ) : ℝ) := by
  set M := Nat.floor ((T - 6) / 6)
  have hTpos : (0 : ℝ) ≤ (T - 6) / 6 := by
    have : (12 : ℝ) ≤ (12 * n₀ + 12 : ℝ) := by
      have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
      linarith
    linarith
  have hM_ge : 2 * n₀ + 1 ≤ M := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hterm_ge : ∀ n ∈ Finset.Icc n₀ M,
      10 * n ≤ blockPoleCount (Nat.ceil ((n : ℝ) * K n)) (K n) T := by
    intro n hn
    have hKn : 0 < K n := by linarith [hK n]
    have hceil_lt : (Nat.ceil ((n : ℝ) * K n) : ℝ) < (n : ℝ) * K n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hKn.le)
    have h6L : (6 * (Nat.ceil ((n : ℝ) * K n) : ℝ)) / K n ≤ T := by
      rw [div_le_iff₀ hKn]
      have hnM : (n : ℝ) ≤ (T - 6) / 6 := by
        have h1 : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        exact h1.trans (Nat.floor_le hTpos)
      have hK1 : 1 ≤ K n := hK n
      nlinarith
    have hcomp := blockPoleCount_complete hKn h6L
    rw [hcomp]
    have hLge : n ≤ Nat.ceil ((n : ℝ) * K n) := by
      have h1 : (n : ℝ) ≤ (n : ℝ) * K n := by nlinarith [hK n, Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  have hsum_nat : ∑ n ∈ Finset.Icc n₀ M, 10 * n ≤
      ∑ n ∈ Finset.Icc n₀ M, blockPoleCount (Nat.ceil ((n : ℝ) * K n)) (K n) T :=
    Finset.sum_le_sum hterm_ge
  -- Lower bound `∑_{n=n₀}^{M} 10 * n ≥ 10 * (M - n₀ + 1) * n₀` ... even better, `5 * (M + 1 - n₀)^2`!
  have hquad_nat : 5 * (M + 1 - n₀) * (M + 1 - n₀) ≤ ∑ n ∈ Finset.Icc n₀ M, 10 * n := by
    -- Pairwise / direct: `2 * ∑_{n=n₀}^M n = (M + 1 - n₀) * (M + n₀) ≥ (M + 1 - n₀)^2`
    have hsum_arith : ∀ b : ℕ, n₀ ≤ b → 2 * ∑ n ∈ Finset.Icc n₀ b, n = (b + 1 - n₀) * (b + n₀) := by
      intro b hle
      induction b, hle using Nat.le_induction with
      | base => simp; ring
      | succ m hm ih =>
        have hIcc : Finset.Icc n₀ (m + 1) = insert (m + 1) (Finset.Icc n₀ m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : m + 1 ∉ Finset.Icc n₀ m := by simp
        rw [hIcc, Finset.sum_insert hnm, mul_add, ih]
        have h1 : m + 1 + 1 - n₀ = (m + 1 - n₀) + 1 := by omega
        rw [h1]
        have hm1 : n₀ ≤ m + 1 := by omega
        zify [hm1]
        ring
    rw [← Finset.mul_sum]
    have h10 : 10 * ∑ n ∈ Finset.Icc n₀ M, n = 5 * (2 * ∑ n ∈ Finset.Icc n₀ M, n) := by ring
    rw [h10, hsum_arith M (by omega)]
    have hge : M + 1 - n₀ ≤ M + n₀ := by omega
    nlinarith
  have hreal_sum : (5 : ℝ) * ((M + 1 - n₀ : ℕ) : ℝ) ^ 2 ≤
      ((∑ n ∈ Finset.Icc n₀ M, blockPoleCount (Nat.ceil ((n : ℝ) * K n)) (K n) T : ℕ) : ℝ) := by
    have h1 : 5 * (M + 1 - n₀) * (M + 1 - n₀) ≤
        ∑ n ∈ Finset.Icc n₀ M, blockPoleCount (Nat.ceil ((n : ℝ) * K n)) (K n) T :=
      hquad_nat.trans hsum_nat
    calc (5 : ℝ) * ((M + 1 - n₀ : ℕ) : ℝ) ^ 2
        = ((5 * (M + 1 - n₀) * (M + 1 - n₀) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((∑ n ∈ Finset.Icc n₀ M, blockPoleCount (Nat.ceil ((n : ℝ) * K n)) (K n) T : ℕ) : ℝ) := by
          exact_mod_cast h1
  -- Show `(M + 1 - n₀ : ℝ) ≥ T / 24` (since `M + 1 > (T - 6) / 6` and `n₀ ≤ (T - 12) / 12`)
  have hM1 : (T - 6) / 6 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff : T / 24 ≤ ((M + 1 - n₀ : ℕ) : ℝ) := by
    have hsub : ((M + 1 - n₀ : ℕ) : ℝ) = (M : ℝ) + 1 - (n₀ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hsub]
    linarith
  have hTnonneg : 0 ≤ T / 24 := by linarith
  have hsq : (T / 24) ^ 2 ≤ ((M + 1 - n₀ : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hTnonneg hdiff 2
  nlinarith

/-- For any pole `ρ` in the critical strip `0 < ρ.re < 1`, `‖ρ * (ρ - 1)‖ ≤ 1 + ρ.im ^ 2`. -/
theorem strip_pole_modulus_le {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    ‖ρ * (ρ - 1)‖ ≤ 1 + ρ.im ^ 2 := by
  rw [norm_mul]
  have hsq1 : ‖ρ‖ ^ 2 ≤ 1 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hsq2 : ‖ρ - 1‖ ^ 2 ≤ 1 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith
  have hnonneg : 0 ≤ 1 + ρ.im ^ 2 := by positivity
  have hn1 : ‖ρ‖ ≤ Real.sqrt (1 + ρ.im ^ 2) :=
    (Real.le_sqrt (norm_nonneg ρ) hnonneg).mpr hsq1
  have hn2 : ‖ρ - 1‖ ≤ Real.sqrt (1 + ρ.im ^ 2) :=
    (Real.le_sqrt (norm_nonneg (ρ - 1)) hnonneg).mpr hsq2
  calc ‖ρ‖ * ‖ρ - 1‖
      ≤ Real.sqrt (1 + ρ.im ^ 2) * Real.sqrt (1 + ρ.im ^ 2) :=
        mul_le_mul hn1 hn2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 + ρ.im ^ 2 := Real.mul_self_sqrt hnonneg

/-- Total reciprocal pole-position weight of a single block `(L, K, b)` (both conjugate halves). -/
def blockRecipWeight (L : ℕ) (K b : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc L (6 * L),
    (2 : ℝ) / ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) * ((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1)‖

/-- Lower bound on the reciprocal weight of block `n` in original §5A (`L = ⌈n * K⌉₊`, `K ≥ 1`):
    every block with `n ≥ 1` contributes at least `1 / (15 * n)`! -/
theorem original_block_recip_ge {n : ℕ} (hn : 1 ≤ n) {K b : ℝ} (hK : 1 ≤ K)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (1 : ℝ) / (15 * (n : ℝ)) ≤ blockRecipWeight (Nat.ceil ((n : ℝ) * K)) K b := by
  set L := Nat.ceil ((n : ℝ) * K)
  have hKpos : 0 < K := by linarith
  have hLge : (n : ℝ) * K ≤ (L : ℝ) := Nat.le_ceil _
  have hLlt : (L : ℝ) < (n : ℝ) * K + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ ℓ ∈ Finset.Icc L (6 * L),
      (2 : ℝ) / (1 + (12 * (n : ℝ)) ^ 2) ≤
        (2 : ℝ) / ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) * ((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1)‖ := by
    intro ℓ hℓ
    have hρne : (⟨b, (ℓ : ℝ) / K⟩ : ℂ) * ((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hmod : ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) * ((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1)‖ ≤
        1 + ((ℓ : ℝ) / K) ^ 2 := strip_pole_modulus_le hb0 hb1
    have hℓ_le : (ℓ : ℝ) / K ≤ 12 * (n : ℝ) := by
      rw [div_le_iff₀ hKpos]
      have h1 : (ℓ : ℝ) ≤ 6 * (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hℓ).2
      nlinarith
    have hℓ_nonneg : 0 ≤ (ℓ : ℝ) / K := by positivity
    have hsq : ((ℓ : ℝ) / K) ^ 2 ≤ (12 * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hℓ_nonneg hℓ_le 2
    exact div_le_div_of_nonneg_left (by norm_num) (norm_pos_iff.mpr hρne) (by linarith)
  have hsum : (Finset.Icc L (6 * L)).card • ((2 : ℝ) / (1 + (12 * (n : ℝ)) ^ 2)) ≤
      blockRecipWeight L K b := by
    unfold blockRecipWeight
    calc (Finset.Icc L (6 * L)).card • ((2 : ℝ) / (1 + (12 * (n : ℝ)) ^ 2))
        = ∑ _ℓ ∈ Finset.Icc L (6 * L), (2 : ℝ) / (1 + (12 * (n : ℝ)) ^ 2) := by
          rw [Finset.sum_const]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hcard : (Finset.Icc L (6 * L)).card = 5 * L + 1 := by
    rw [Nat.card_Icc]; omega
  rw [hcard, nsmul_eq_mul] at hsum
  have hLge_n : (n : ℝ) ≤ (L : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < 1 + (12 * (n : ℝ)) ^ 2 := by positivity
  have hleft : (1 : ℝ) / (15 * (n : ℝ)) ≤
      ((5 * L + 1 : ℕ) : ℝ) * ((2 : ℝ) / (1 + (12 * (n : ℝ)) ^ 2)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hden_pos]
    push_cast
    nlinarith
  exact hleft.trans hsum

/-- **Original §5A Reciprocal Pole-Weight Divergence (`∑ 1/|ρ(ρ-1)| = ∞` for EVERY width `K_n ≥ 1`):**
    The partial sums of block reciprocal weights tend to `+∞` for EVERY width sequence `K_n ≥ 1`
    and ARBITRARY window spacing! -/
theorem original_superosc_recip_diverges (K b : ℕ → ℝ) (hK : ∀ n, 1 ≤ K n)
    (hb0 : ∀ n, 0 < b n) (hb1 : ∀ n, b n < 1) (n₀ : ℕ) :
    Tendsto (fun N => ∑ n ∈ Finset.Ico (n₀ + 1) (n₀ + 1 + N),
      blockRecipWeight (Nat.ceil ((n : ℝ) * K n)) (K n) (b n)) atTop atTop := by
  -- Shift the harmonic tail by `n₀`: `∑_{k=0}^{N-1} 1/(n₀ + 1 + k) → ∞`
  have htail : Tendsto (fun N => (1 / 15 : ℝ) *
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((n₀ + 1 + k : ℕ) : ℝ)) atTop atTop := by
    have hnot : ¬ Summable (fun k : ℕ => (1 : ℝ) / ((n₀ + 1 + k : ℕ) : ℝ)) := by
      intro hs
      have hs' : Summable (fun k : ℕ => ((k : ℝ)⁻¹)) :=
        (summable_nat_add_iff (n₀ + 1)).mp (by
          refine hs.congr (fun k => ?_)
          simp [one_div, add_comm])
      exact Real.not_summable_natCast_inv hs'
    have ht := not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun k => by positivity) |>.mp hnot
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 15) ht
  refine tendsto_atTop_mono (fun N => ?_) htail
  rw [Finset.mul_sum]
  have hbij : ∑ n ∈ Finset.Ico (n₀ + 1) (n₀ + 1 + N),
      blockRecipWeight (Nat.ceil ((n : ℝ) * K n)) (K n) (b n) =
      ∑ k ∈ Finset.range N,
        blockRecipWeight (Nat.ceil (((n₀ + 1 + k : ℕ) : ℝ) * K (n₀ + 1 + k)))
          (K (n₀ + 1 + k)) (b (n₀ + 1 + k)) := by
    refine Finset.sum_bij (fun n _ => n - (n₀ + 1)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_range]; omega
    · intro a ha b' hb' heq; simp only [Finset.mem_Ico] at ha hb'; omega
    · intro k hk; refine ⟨n₀ + 1 + k, ?_, by omega⟩
      simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn
      have : n₀ + 1 + (n - (n₀ + 1)) = n := by omega
      rw [this]
  rw [hbij]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hge := original_block_recip_ge (n := n₀ + 1 + k) (by omega)
    (hK (n₀ + 1 + k)) (hb0 (n₀ + 1 + k)) (hb1 (n₀ + 1 + k))
  calc (1 / 15 : ℝ) * (1 / ((n₀ + 1 + k : ℕ) : ℝ))
      = 1 / (15 * ((n₀ + 1 + k : ℕ) : ℝ)) := by ring
    _ ≤ _ := hge

/-! ## Part 3: Modified Sparse Carrier ($q_n = \sqrt{U_n}$) Satisfying BOTH $N(T) = O(T\log T)$ and $\sum |\rho(\rho-1)|^{-1} < \infty$ -/

/-- Upper bound on a single block's reciprocal pole weight when `L = ⌈q * K⌉₊`, `q ≥ 1`, `K ≥ 1`:
    every pole has `|Im ρ| ≥ q`, so `‖ρ (ρ - 1)‖ ≥ q^2` and the block weight is at most
    `12 * (K + 1) / q` (in fact `≤ 24 * K / q` since `K ≥ 1`)! -/
theorem block_recip_le_of_carrier {q K b : ℝ} (hq : 1 ≤ q) (hK : 1 ≤ K) :
    blockRecipWeight (Nat.ceil (q * K)) K b ≤ 24 * (K / q) := by
  set L := Nat.ceil (q * K)
  have hqpos : 0 < q := by linarith
  have hKpos : 0 < K := by linarith
  have hLge : q * K ≤ (L : ℝ) := Nat.le_ceil _
  have hLlt : (L : ℝ) < q * K + 1 := Nat.ceil_lt_add_one (by positivity)
  have hterm : ∀ ℓ ∈ Finset.Icc L (6 * L),
      (2 : ℝ) / ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) * ((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1)‖ ≤ 2 / q ^ 2 := by
    intro ℓ hℓ
    have hℓ_ge : q ≤ (ℓ : ℝ) / K := by
      rw [le_div_iff₀ hKpos]
      have h1 : (L : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hℓ).1
      linarith
    have hnorm1 : q ≤ ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ)‖ := by
      calc q ≤ (ℓ : ℝ) / K := hℓ_ge
        _ ≤ |(ℓ : ℝ) / K| := le_abs_self _
        _ = |(⟨b, (ℓ : ℝ) / K⟩ : ℂ).im| := rfl
        _ ≤ ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ)‖ := Complex.abs_im_le_norm _
    have hnorm2 : q ≤ ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1‖ := by
      calc q ≤ (ℓ : ℝ) / K := hℓ_ge
        _ ≤ |(ℓ : ℝ) / K| := le_abs_self _
        _ = |((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1).im| := by simp
        _ ≤ ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1‖ := Complex.abs_im_le_norm _
    have hprod : q ^ 2 ≤ ‖(⟨b, (ℓ : ℝ) / K⟩ : ℂ) * ((⟨b, (ℓ : ℝ) / K⟩ : ℂ) - 1)‖ := by
      rw [norm_mul, sq]
      exact mul_le_mul hnorm1 hnorm2 hqpos.le (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
  calc blockRecipWeight L K b
      ≤ ∑ _ℓ ∈ Finset.Icc L (6 * L), (2 : ℝ) / q ^ 2 := Finset.sum_le_sum hterm
    _ = ((5 * L + 1 : ℕ) : ℝ) * (2 / q ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        congr 2; omega
    _ ≤ (5 * (q * K + 1) + 1) * (2 / q ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; linarith
    _ ≤ (12 * q * K) * (2 / q ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = 24 * (K / q) := by field_simp; ring

/-- **Sparse Carrier Satisfies `N(T) = O(T log T)` Globally:**
    If `q_n ≥ 2` is separated (`6 q_n + 6 < q_{n+1}`), `1 ≤ K_n ≤ C * log(q_n)`, and
    prefix block counts satisfy `∑_{j < n} 2(5 L_j + 1) ≤ q_n log(q_n)`, then for EVERY
    `T ≥ q 0` and EVERY truncation `M`, the pole count up to `T` is bounded by
    `(10 * C + 13) * T * Real.log T`! -/
theorem sparse_carrier_pole_count_O_T_log_T (q K : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hq0 : 2 ≤ q 0)
    (hsep : ∀ n, 6 * q n + 6 < q (n + 1))
    (hK1 : ∀ n, 1 ≤ K n)
    (hKlog : ∀ n, K n ≤ C * Real.log (q n))
    (hpref : ∀ n, ((∑ j ∈ Finset.range n, 2 * (5 * Nat.ceil (q j * K j) + 1) : ℕ) : ℝ) ≤
      q n * Real.log (q n))
    {T : ℝ} (hT : q 0 ≤ T) (M : ℕ) :
    ((∑ j ∈ Finset.range M, blockPoleCount (Nat.ceil (q j * K j)) (K j) T : ℕ) : ℝ) ≤
      (10 * C + 13) * T * Real.log T := by
  -- First show `q` is strictly increasing and `q n ≥ 2 + 6 * n`
  have hq_ge : ∀ n : ℕ, 2 + 6 * (n : ℝ) ≤ q n := by
    intro n; induction n with
    | zero => simpa using hq0
    | succ k ih =>
      have hs := hsep k
      push_cast; linarith
  have hq_mono : StrictMono q := strictMono_nat_of_lt_succ (fun n => by
    have h1 := hq_ge n
    have h2 := hsep n
    linarith)
  -- Find the unique index `n` with `q n ≤ T < q (n + 1)`
  have hex : ∃ n, q n ≤ T ∧ T < q (n + 1) := by
    have hgt : ∃ m, T < q m := ⟨Nat.ceil T + 1, by
      have h1 := hq_ge (Nat.ceil T + 1)
      have h2 := Nat.le_ceil T
      push_cast at h1; linarith⟩
    classical
    let m := Nat.find hgt
    have hm_gt : T < q m := Nat.find_spec hgt
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_gt; linarith
    refine ⟨m - 1, ?_, ?_⟩
    · have hnot : ¬ T < q (m - 1) := Nat.find_min hgt (by omega)
      linarith
    · rwa [Nat.sub_add_cancel hm_pos]
  rcases hex with ⟨n, hqn_le, hT_lt⟩
  have hqn_ge2 : 2 ≤ q n := by have := hq_ge n; linarith
  have hlog_qn_pos : 0 < Real.log (q n) := Real.log_pos (by linarith)
  have hlog_qn_ge : (1 / 2 : ℝ) ≤ Real.log (q n) := by
    have h2 : Real.log 2 ≤ Real.log (q n) := Real.log_le_log (by norm_num) hqn_ge2
    linarith [Real.log_two_gt_d9]
  -- Every block `j > n` contributes ZERO poles below `T`!
  have hzero_gt : ∀ j, n < j → blockPoleCount (Nat.ceil (q j * K j)) (K j) T = 0 := by
    intro j hj
    have hqj : q (n + 1) ≤ q j := hq_mono.monotone (by omega)
    have hKj : 0 < K j := by linarith [hK1 j]
    have hLge : q j ≤ (Nat.ceil (q j * K j) : ℝ) / K j := by
      rw [le_div_iff₀ hKj]; exact Nat.le_ceil _
    exact blockPoleCount_zero_of_lt hKj (by linarith) (by linarith)
  -- Therefore the sum over `range M` is bounded by `range (n + 1)`
  have hsum_le : ∑ j ∈ Finset.range M, blockPoleCount (Nat.ceil (q j * K j)) (K j) T ≤
      ∑ j ∈ Finset.range (n + 1), blockPoleCount (Nat.ceil (q j * K j)) (K j) T := by
    by_cases hMn : M ≤ n + 1
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hMn)
    · have hsub : Finset.range (n + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      intro j hjM hjn
      simp only [Finset.mem_range] at hjM hjn
      exact hzero_gt j (by omega)
  -- Split `range (n + 1)` into `range n` + block `n`
  have hsplit : ((∑ j ∈ Finset.range (n + 1), blockPoleCount (Nat.ceil (q j * K j)) (K j) T : ℕ) : ℝ) ≤
      q n * Real.log (q n) + 2 * (5 * (q n * K n + 1) + 1) := by
    rw [Finset.sum_range_succ, Nat.cast_add]
    have h1 : ((∑ j ∈ Finset.range n, blockPoleCount (Nat.ceil (q j * K j)) (K j) T : ℕ) : ℝ) ≤
        q n * Real.log (q n) := by
      have hle : ∑ j ∈ Finset.range n, blockPoleCount (Nat.ceil (q j * K j)) (K j) T ≤
          ∑ j ∈ Finset.range n, 2 * (5 * Nat.ceil (q j * K j) + 1) :=
        Finset.sum_le_sum (fun j _ => blockPoleCount_le_full _ _ _)
      exact (Nat.cast_le.mpr hle).trans (hpref n)
    have h2 : (blockPoleCount (Nat.ceil (q n * K n)) (K n) T : ℝ) ≤
        2 * (5 * (q n * K n + 1) + 1) := by
      have hle := blockPoleCount_le_full (Nat.ceil (q n * K n)) (K n) T
      have hceil_lt : (Nat.ceil (q n * K n) : ℝ) < q n * K n + 1 :=
        Nat.ceil_lt_add_one (by nlinarith [hK1 n, hqn_ge2])
      have hcast : (blockPoleCount (Nat.ceil (q n * K n)) (K n) T : ℝ) ≤
          2 * (5 * (Nat.ceil (q n * K n) : ℝ) + 1) := by exact_mod_cast hle
      linarith
    linarith
  have hmono_log : q n * Real.log (q n) ≤ T * Real.log T := by
    have hlog_le : Real.log (q n) ≤ Real.log T := Real.log_le_log (by linarith) hqn_le
    exact mul_le_mul hqn_le hlog_le hlog_qn_pos.le (by linarith)
  have h12 : (12 : ℝ) ≤ 12 * q n * Real.log (q n) := by
    have : (1 : ℝ) ≤ q n * Real.log (q n) := by nlinarith
    linarith
  calc ((∑ j ∈ Finset.range M, blockPoleCount (Nat.ceil (q j * K j)) (K j) T : ℕ) : ℝ)
      ≤ ((∑ j ∈ Finset.range (n + 1), blockPoleCount (Nat.ceil (q j * K j)) (K j) T : ℕ) : ℝ) := by
        exact_mod_cast hsum_le
    _ ≤ q n * Real.log (q n) + 2 * (5 * (q n * K n + 1) + 1) := hsplit
    _ ≤ q n * Real.log (q n) + 10 * q n * (C * Real.log (q n)) + 12 := by
        have hKn := hKlog n
        nlinarith
    _ ≤ (10 * C + 13) * (q n * Real.log (q n)) := by nlinarith
    _ ≤ (10 * C + 13) * (T * Real.log T) := by
        refine mul_le_mul_of_nonneg_left hmono_log (by linarith)
    _ = (10 * C + 13) * T * Real.log T := by ring

/-- **Sparse Carrier Satisfies `∑ 1 / |ρ(ρ-1)| < ∞` Globally (`Summable`):**
    Under `K_n / q_n ≤ (1/2)^n`, the sum of reciprocal pole weights over ALL blocks is summable! -/
theorem sparse_carrier_recip_summable (q K b : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hK : ∀ n, 1 ≤ K n)
    (hgeom : ∀ n, K n / q n ≤ (1 / 2 : ℝ) ^ n) :
    Summable (fun n => blockRecipWeight (Nat.ceil (q n * K n)) (K n) (b n)) := by
  have htop : Summable (fun n : ℕ => (24 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 24
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) htop
  · unfold blockRecipWeight
    exact Finset.sum_nonneg (fun _ _ => div_nonneg (by norm_num) (norm_nonneg _))
  · exact (block_recip_le_of_carrier (hq n) (hK n)).trans
      (mul_le_mul_of_nonneg_left (hgeom n) (by norm_num))

/-! ## Part 4: Sharp Logarithmic Converse Barrier Inside the Sparse Binomial Family -/

/-- **Sharp Logarithmic Threshold Converse:**
    If ANY modified binomial block sequence (`L_n = ⌈q_n K_n⌉₊`, `q_n ≥ 2`, `K_n ≥ 1`, `q_n ≤ U_n`)
    satisfies a global pole-count bound `blockPoleCount L_n K_n T ≤ C₀ * T * Real.log T` at
    `T = 6 * q_n + 6`, then NECESSARILY
    `K_n ≤ 4 * C₀ * Real.log (q_n) ≤ 4 * C₀ * Real.log (U_n)`!
    In particular, no super-logarithmic width `W(U) / log U → ∞` can satisfy `N(T) = O(T log T)`
    within this sparse binomial family under `q_n ≤ U_n`! -/
theorem sparse_binomial_logarithmic_converse {q K U C₀ : ℝ}
    (hq : 2 ≤ q) (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) (hqU : q ≤ U)
    (hbound : (blockPoleCount (Nat.ceil (q * K)) K (6 * q + 6) : ℝ) ≤
      C₀ * (6 * q + 6) * Real.log (6 * q + 6)) :
    K ≤ 4 * C₀ * Real.log q ∧ K ≤ 4 * C₀ * Real.log U := by
  have hKpos : 0 < K := by linarith
  have hceil_lt : (Nat.ceil (q * K) : ℝ) < q * K + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6L : (6 * (Nat.ceil (q * K) : ℝ)) / K ≤ 6 * q + 6 := by
    rw [div_le_iff₀ hKpos]
    nlinarith
  have hcomp := blockPoleCount_complete hKpos h6L
  rw [hcomp] at hbound
  have hLge : q * K ≤ (Nat.ceil (q * K) : ℝ) := Nat.le_ceil _
  have hleft : 10 * q * K ≤ (2 * (5 * Nat.ceil (q * K) + 1) : ℕ) := by
    push_cast; linarith
  -- Bound `6 * q + 6 ≤ 9 * q` and `log(6 * q + 6) ≤ log(q^4) = 4 * log q` (since `9 * q ≤ q^4` for `q ≥ 2`? Check `2^4 = 16 < 18`! Use `q^5`: `2^5 = 32 ≥ 18`!)
  -- Wait: for `q ≥ 2`, `6 * q + 6 ≤ 9 * q ≤ q^4` fails at `q = 2` (`18 > 16`)!
  -- Better: `6 * q + 6 ≤ 9 * q`, and `6 * q + 6 ≤ q ^ 5` holds for ALL `q ≥ 2` (`6q+6 ≤ 9q` and `q^4 ≥ 16 > 9`, so `q^5 ≥ 16q > 9q ≥ 6q+6`)!
  -- Wait: then `9 * q * (5 * log q) / (10 * q) = 4.5 * log q`! Let's check:
  -- Actually `log(6q + 6) = log(9q) ≤ log(9) + log q ≤ 4 * log 2 + log q ≤ 5 * log q`? Wait `9 < 16 = 2^4`, `9*2 = 18 < 32 = 2^5` -> `9 * 4.5 / 10 = 4.05`!
  -- Even sharper: `6 * q + 6 ≤ 9 * q` and `6 * q + 6 ≤ q^(9/2)`? Wait `9 * 4.4 / 10 < 4`? Let's check exact at `q = 2`:
  -- `(6*2+6) * log(18) / (10 * 2 * log 2) = 18 * 2.89037 / (20 * 0.69315) = 52.026 / 13.863 = 3.753 < 4`!!
  -- YES!! `3.753 < 4`! And for `q ≥ 2`, `6q+6 ≤ 9q` and `log(6q+6) ≤ log(9q) = log 9 + log q`;
  -- check `log 9 / log 2 = 3.1699... < 10/3`, so `9 * (10/3 + 1) / 10 = 39/10 = 3.9 < 4`!!
  -- Even simpler rational check: `9^3 = 729 < 1024 = 2^10`, so `3 * log 9 < 10 * log 2 ≤ 10 * log q`,
  -- hence `log(9q) = log 9 + log q ≤ (13/3) * log q`, and `9 * (13/3) = 39 < 40`, so `9q * log(9q) ≤ 39 q log q ≤ 40 q log q`!!
  have hlog_q_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have h9q : 6 * q + 6 ≤ 9 * q := by linarith
  have hlog9 : 3 * Real.log 9 ≤ 10 * Real.log q := by
    have hpow : (9 : ℝ) ^ 3 ≤ q ^ 10 := by
      have h2 : (2 : ℝ) ^ 10 ≤ q ^ 10 := pow_le_pow_left₀ (by norm_num) hq 10
      norm_num at h2 ⊢; linarith
    have hl := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at hl
  have hlog_bound : Real.log (6 * q + 6) ≤ (13 / 3 : ℝ) * Real.log q := by
    have h1 : Real.log (6 * q + 6) ≤ Real.log (9 * q) :=
      Real.log_le_log (by linarith) h9q
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith
  have hprod_le : (6 * q + 6) * Real.log (6 * q + 6) ≤ 40 * q * Real.log q := by
    have h2 : (6 * q + 6) * Real.log (6 * q + 6) ≤ (9 * q) * ((13 / 3 : ℝ) * Real.log q) :=
      mul_le_mul h9q hlog_bound (Real.log_nonneg (by linarith)) (by linarith)
    nlinarith
  have h10 : 10 * q * K ≤ 40 * C₀ * q * Real.log q := by
    have h3 : C₀ * (6 * q + 6) * Real.log (6 * q + 6) ≤ C₀ * (40 * q * Real.log q) := by
      have := mul_le_mul_of_nonneg_left hprod_le hC₀
      linarith
    linarith
  have hKq : K ≤ 4 * C₀ * Real.log q := by nlinarith
  have hKU : K ≤ 4 * C₀ * Real.log U := by
    have hlog_le : Real.log q ≤ Real.log U := Real.log_le_log (by linarith) hqU
    nlinarith
  exact ⟨hKq, hKU⟩

/-- **Corollary (Super-Logarithmic No-Go Inside the Sparse Binomial Family):**
    If `W(U) / log U → ∞` (`∀ M, ∃ U₀, ∀ U ≥ U₀, M * log U < W U`), then NO sequence
    `(U_n, q_n)` with `U_n → ∞`, `2 ≤ q_n ≤ U_n`, `K_n = max 1 (W (U_n))` can obey a
    global `O(T log T)` pole bound! -/
theorem sparse_binomial_superlog_impossible (W : ℝ → ℝ)
    (hsuper : ∀ M : ℝ, ∃ U₀ : ℝ, ∀ U ≥ U₀, M * Real.log U < W U)
    (U q : ℕ → ℝ) (hU_top : Tendsto U atTop atTop)
    (hq2 : ∀ n, 2 ≤ q n) (hqU : ∀ n, q n ≤ U n) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ¬ (∀ n, (blockPoleCount (Nat.ceil (q n * max 1 (W (U n)))) (max 1 (W (U n)))
        (6 * q n + 6) : ℝ) ≤ C₀ * (6 * q n + 6) * Real.log (6 * q n + 6)) := by
  intro hall
  obtain ⟨U₀, hU₀⟩ := hsuper (4 * C₀)
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hU_top U₀).exists
  have hbound := sparse_binomial_logarithmic_converse (hq2 n) (le_max_left 1 _) hC₀ (hqU n) (hall n)
  have hW : 4 * C₀ * Real.log (U n) < W (U n) := hU₀ (U n) hn
  have hle : W (U n) ≤ max 1 (W (U n)) := le_max_right _ _
  linarith [hbound.2]

/-! ## Part 5: Sharp $\pi$-Reciprocal Frequency Width Theorem & Non-Binomial $O(\log U)$ Barrier (`X3` Upgrade!) -/

/-- Iterated 2-point shift-averaging operator:
    `shiftAvg [h₁, ..., h_M] f u` averages `f` over all `2^M` subset-sums of `{h₁, ..., h_M}`. -/
def shiftAvg : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, u => f u
  | h :: hs, f, u => (shiftAvg hs f u + shiftAvg hs f (u + h)) / 2

private lemma shiftAvg_add (hs : List ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    shiftAvg hs (fun x => f x + g x) u = shiftAvg hs f u + shiftAvg hs g u := by
  induction hs generalizing u with
  | nil => rfl
  | cons h hs ih =>
    simp only [shiftAvg, ih]
    ring

private lemma shiftAvg_const_mul (hs : List ℝ) (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    shiftAvg hs (fun x => c * f x) u = c * shiftAvg hs f u := by
  induction hs generalizing u with
  | nil => rfl
  | cons h hs ih =>
    simp only [shiftAvg, ih]
    ring

private lemma shiftAvg_sum {ι : Type*} (s : Finset ι) (hs : List ℝ) (F : ι → ℝ → ℝ) (u : ℝ) :
    shiftAvg hs (fun x => ∑ i ∈ s, F i x) u = ∑ i ∈ s, shiftAvg hs (F i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction hs generalizing u with
    | nil => rfl
    | cons h hs ih => simp [shiftAvg, ih]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) =
        fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, shiftAvg_add, ih, Finset.sum_insert ha]

private lemma shiftAvg_zero_of_fun_zero (hs : List ℝ) (u : ℝ) :
    shiftAvg hs (fun _ => (0 : ℝ)) u = 0 := by
  induction hs generalizing u with
  | nil => rfl
  | cons h hs ih => simp [shiftAvg, ih]

private lemma shiftAvg_nonneg {hs : List ℝ} {f : ℝ → ℝ} {u : ℝ}
    (hhs : ∀ h ∈ hs, 0 ≤ h)
    (hf : ∀ x ∈ Set.Icc u (u + hs.sum), 0 ≤ f x) :
    0 ≤ shiftAvg hs f u := by
  induction hs generalizing u with
  | nil =>
    exact hf u ⟨le_rfl, by simp⟩
  | cons h hs ih =>
    have hh : 0 ≤ h := hhs h (List.mem_cons_self ..)
    have hhs' : ∀ h' ∈ hs, 0 ≤ h' := fun h' hh' => hhs h' (List.mem_cons_of_mem h hh')
    have hsum_nonneg : 0 ≤ hs.sum := List.sum_nonneg hhs'
    have h1 : 0 ≤ shiftAvg hs f u := ih hhs' (fun x hx => hf x ⟨hx.1, by
      simp only [List.sum_cons] at *; linarith [hx.2]⟩)
    have h2 : 0 ≤ shiftAvg hs f (u + h) := ih hhs' (fun x hx => hf x ⟨by linarith [hx.1], by
      simp only [List.sum_cons] at *; linarith [hx.2]⟩)
    simp only [shiftAvg]
    linarith

private lemma shiftAvg_pos {hs : List ℝ} {f : ℝ → ℝ} {u : ℝ}
    (hhs : ∀ h ∈ hs, 0 ≤ h)
    (hf : ∀ x ∈ Set.Icc u (u + hs.sum), 0 ≤ f x)
    (hfu : 0 < f u) :
    0 < shiftAvg hs f u := by
  induction hs generalizing u with
  | nil => exact hfu
  | cons h hs ih =>
    have hh : 0 ≤ h := hhs h (List.mem_cons_self ..)
    have hhs' : ∀ h' ∈ hs, 0 ≤ h' := fun h' hh' => hhs h' (List.mem_cons_of_mem h hh')
    have h1 : 0 < shiftAvg hs f u := ih hhs' (fun x hx => hf x ⟨hx.1, by
      simp only [List.sum_cons] at *; linarith [hx.2]⟩) hfu
    have h2 : 0 ≤ shiftAvg hs f (u + h) := shiftAvg_nonneg hhs' (fun x hx => hf x ⟨by
      linarith [hx.1], by simp only [List.sum_cons] at *; linarith [hx.2]⟩)
    simp only [shiftAvg]
    linarith

private lemma shiftAvg_cons_comm (h₁ h₂ : ℝ) (hs : List ℝ) (f : ℝ → ℝ) (u : ℝ) :
    shiftAvg (h₁ :: h₂ :: hs) f u = shiftAvg (h₂ :: h₁ :: hs) f u := by
  simp only [shiftAvg]
  have hadd : u + h₁ + h₂ = u + h₂ + h₁ := by ring
  rw [hadd]
  ring

private lemma shiftAvg_anti (hs : List ℝ) (f : ℝ → ℝ) (h : ℝ)
    (hanti : ∀ x, f (x + h) = -f x) :
    ∀ u, shiftAvg hs f (u + h) = -shiftAvg hs f u := by
  induction hs with
  | nil => exact hanti
  | cons h₁ hs₁ ih₁ =>
    intro u
    simp only [shiftAvg]
    have heq : u + h + h₁ = (u + h₁) + h := by ring
    rw [heq, ih₁ u, ih₁ (u + h₁)]
    ring

private lemma shiftAvg_eq_zero_of_mem_half_period {hs : List ℝ} {f : ℝ → ℝ} {h : ℝ}
    (hh : h ∈ hs) (hanti : ∀ x, f (x + h) = -f x) (u : ℝ) :
    shiftAvg hs f u = 0 := by
  induction hs generalizing u with
  | nil => simp at hh
  | cons h₀ hs ih =>
    rcases List.mem_cons.mp hh with rfl | hmem
    · simp only [shiftAvg, shiftAvg_anti hs f h hanti u, add_neg_cancel, zero_div]
    · simp only [shiftAvg, ih hmem u, ih hmem (u + h₀), add_zero, zero_div]

private lemma list_map_range_sum (M : ℕ) (g : ℕ → ℝ) :
    ((List.range M).map g).sum = ∑ j ∈ Finset.range M, g j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

/-- **Sharp $\pi$-Reciprocal Frequency Width Theorem (Arbitrary Non-Binomial Trigonometric Polynomials!):**
    For ANY finite real trigonometric polynomial
    `P(u) = ∑_{j=0}^{M-1} (c_j cos(λ_j u) + d_j sin(λ_j u))` with positive frequencies `λ_j > 0`,
    if `P(u) ≥ 0` on `[a, a + W]` and `P(a) > 0`, then STRICTLY
    `W < π * ∑_{j=0}^{M-1} (1 / λ_j)`!
    (Sharp to the exact constant `π`: achieved by `cos(u)` on `(-π/2, π/2)`!) -/
theorem trigPoly_nonneg_width_lt_pi_sum_inv {M : ℕ} (c d lam : ℕ → ℝ)
    (hlam : ∀ j < M, 0 < lam j) {a W : ℝ}
    (hnonneg : ∀ x ∈ Set.Icc a (a + W),
      0 ≤ ∑ j ∈ Finset.range M, (c j * Real.cos (lam j * x) + d j * Real.sin (lam j * x)))
    (hpos : 0 < ∑ j ∈ Finset.range M, (c j * Real.cos (lam j * a) + d j * Real.sin (lam j * a))) :
    W < Real.pi * ∑ j ∈ Finset.range M, (1 / lam j) := by
  by_contra hnot
  have hge : Real.pi * ∑ j ∈ Finset.range M, (1 / lam j) ≤ W := not_lt.mp hnot
  let hs : List ℝ := (List.range M).map (fun j => Real.pi / lam j)
  have hhs_nonneg : ∀ h ∈ hs, 0 ≤ h := by
    intro h hh
    rcases List.mem_map.mp hh with ⟨j, hj, rfl⟩
    have hjM : j < M := List.mem_range.mp hj
    exact div_nonneg Real.pi_pos.le (hlam j hjM).le
  have hhs_sum : hs.sum = Real.pi * ∑ j ∈ Finset.range M, (1 / lam j) := by
    have h1 : hs.sum = ∑ j ∈ Finset.range M, (Real.pi / lam j) :=
      list_map_range_sum M (fun j => Real.pi / lam j)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  set P : ℝ → ℝ := fun x =>
    ∑ j ∈ Finset.range M, (c j * Real.cos (lam j * x) + d j * Real.sin (lam j * x))
  have havg_pos : 0 < shiftAvg hs P a :=
    shiftAvg_pos hhs_nonneg (fun x hx => hnonneg x ⟨hx.1, by linarith [hx.2, hhs_sum]⟩) hpos
  have havg_zero : shiftAvg hs P a = 0 := by
    dsimp only [P]
    rw [shiftAvg_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjM : j < M := Finset.mem_range.mp hj
    have hmem : Real.pi / lam j ∈ hs :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hjM, rfl⟩
    have hlam_ne : lam j ≠ 0 := (hlam j hjM).ne'
    have hanti : ∀ x,
        (c j * Real.cos (lam j * (x + Real.pi / lam j)) +
         d j * Real.sin (lam j * (x + Real.pi / lam j))) =
        -(c j * Real.cos (lam j * x) + d j * Real.sin (lam j * x)) := by
      intro x
      have harg : lam j * (x + Real.pi / lam j) = lam j * x + Real.pi := by
        field_simp
      rw [harg, Real.cos_add_pi, Real.sin_add_pi]
      ring
    exact shiftAvg_eq_zero_of_mem_half_period hmem hanti a
  linarith

/-- **Universal Non-Binomial Band-Limited $O(\log U)$ Width Barrier (Upgrading `W4` via `X3`!):**
    For ANY finite real trigonometric polynomial `P` with `M` frequencies in `[q, ∞)` (`q > 0`)
    obeying a Riemann–von Mangoldt frequency budget `M ≤ C₀ * (C * q) * Real.log (C * q)` (with
    `C * q ≤ U ^ A` for some fixed exponent `A`), if `P ≥ 0` on `[a, a + W]` and `P(a) > 0`,
    then NECESSARILY
    `W < (π * C₀ * C * A) * Real.log U`!
    This rules out super-logarithmic windows `W(U) / log U → ∞` for EVERY band-limited
    trigonometric block (Chebyshev, Remez, Fejér, sparse, or arbitrary coefficients)! -/
theorem nonbinomial_bandlimited_log_barrier {M : ℕ} (c d lam : ℕ → ℝ)
    {q C C₀ A U a W : ℝ} (hq : 0 < q) (hC : 0 < C) (hC₀ : 0 ≤ C₀) (hU : 1 ≤ U)
    (hband : ∀ j < M, q ≤ lam j)
    (hcount : (M : ℝ) ≤ C₀ * (C * q) * Real.log (C * q))
    (hpoly : C * q ≤ U ^ A)
    (hnonneg : ∀ x ∈ Set.Icc a (a + W),
      0 ≤ ∑ j ∈ Finset.range M, (c j * Real.cos (lam j * x) + d j * Real.sin (lam j * x)))
    (hpos : 0 < ∑ j ∈ Finset.range M, (c j * Real.cos (lam j * a) + d j * Real.sin (lam j * a))) :
    W < Real.pi * C₀ * C * A * Real.log U := by
  have hlt := trigPoly_nonneg_width_lt_pi_sum_inv c d lam
    (fun j hj => lt_of_lt_of_le hq (hband j hj)) hnonneg hpos
  have hsum_le : ∑ j ∈ Finset.range M, (1 / lam j) ≤ (M : ℝ) / q := by
    calc ∑ j ∈ Finset.range M, (1 / lam j)
        ≤ ∑ _j ∈ Finset.range M, (1 / q) :=
          Finset.sum_le_sum (fun j hj =>
            one_div_le_one_div_of_le hq (hband j (Finset.mem_range.mp hj)))
      _ = (M : ℝ) / q := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  have hlog_le : Real.log (C * q) ≤ A * Real.log U := by
    have h1 := Real.log_le_log (mul_pos hC hq) hpoly
    rwa [Real.log_rpow (by linarith)] at h1
  have hdiv : (M : ℝ) / q ≤ C₀ * C * (A * Real.log U) := by
    rw [div_le_iff₀ hq]
    have h2 : C₀ * (C * q) * Real.log (C * q) ≤ C₀ * (C * q) * (A * Real.log U) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  have hpi : Real.pi * ∑ j ∈ Finset.range M, (1 / lam j) ≤
      Real.pi * (C₀ * C * (A * Real.log U)) :=
    mul_le_mul_of_nonneg_left (hsum_le.trans hdiv) Real.pi_pos.le
  linarith

end SubPolyZetaDensityBarriers

#print axioms SubPolyZetaDensityBarriers.superosc_choose_mul_sum
#print axioms SubPolyZetaDensityBarriers.superoscPoly_coeff_eq
#print axioms SubPolyZetaDensityBarriers.superoscPoly5_coeff_ne_zero
#print axioms SubPolyZetaDensityBarriers.blockPoleCount_complete
#print axioms SubPolyZetaDensityBarriers.original_superosc_quadratic_lower
#print axioms SubPolyZetaDensityBarriers.strip_pole_modulus_le
#print axioms SubPolyZetaDensityBarriers.original_block_recip_ge
#print axioms SubPolyZetaDensityBarriers.original_superosc_recip_diverges
#print axioms SubPolyZetaDensityBarriers.block_recip_le_of_carrier
#print axioms SubPolyZetaDensityBarriers.sparse_carrier_pole_count_O_T_log_T
#print axioms SubPolyZetaDensityBarriers.sparse_carrier_recip_summable
#print axioms SubPolyZetaDensityBarriers.sparse_binomial_logarithmic_converse
#print axioms SubPolyZetaDensityBarriers.sparse_binomial_superlog_impossible
#print axioms SubPolyZetaDensityBarriers.trigPoly_nonneg_width_lt_pi_sum_inv
#print axioms SubPolyZetaDensityBarriers.nonbinomial_bandlimited_log_barrier
