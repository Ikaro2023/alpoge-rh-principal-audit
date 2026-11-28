import DedekindAndDirichletWindows
import T6Growth

/-! Rankin–Selberg prime-power weights in the unitary normalization, and their
connection to the smoothed one-sided window criterion. -/

noncomputable section
namespace T6Rankin
open SelbergPositiveWindowRH

/-- Newton power sum for the two roots of X² − a X + d. -/
def powerTrace (a d : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => a
  | k + 2 => a * powerTrace a d (k + 1) - d * powerTrace a d k

theorem powerTrace_roots (α β : ℂ) (k : ℕ) :
    powerTrace (α + β) (α * β) k = α ^ k + β ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [powerTrace]; norm_num
  | one => simp [powerTrace]
  | more k ih₀ ih₁ =>
    rw [powerTrace, ih₀, ih₁]
    simp only [pow_succ]
    ring

/-- At a good prime the tensor trace is the squared norm of the unitary power sum. -/
def goodWeight (a d : ℂ) (p k : ℕ) : ℝ :=
  Complex.normSq (powerTrace a d k) * Real.log p

theorem goodWeight_roots (α β : ℂ) (p k : ℕ) :
    goodWeight (α + β) (α * β) p k =
      Complex.normSq (α ^ k + β ^ k) * Real.log p := by
  rw [goodWeight, powerTrace_roots]

theorem goodWeight_real_square (α β : ℂ) (p k : ℕ) (t : ℝ)
    (ht : α ^ k + β ^ k = (t : ℂ)) :
    goodWeight (α + β) (α * β) p k = t ^ 2 * Real.log p := by
  simp [goodWeight_roots, ht, Complex.normSq_ofReal, pow_two]

theorem goodWeight_nonneg (a d : ℂ) {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    0 ≤ goodWeight a d p k :=
  rankinSelberg_weights_nonneg _ hp

/-- Extend local weights by zero off nontrivial prime powers. -/
def weights (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if IsPrimePow n then w n.minFac (n.factorization n.minFac) else 0

theorem weights_prime_pow (w : ℕ → ℕ → ℝ) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) : weights w (p ^ k) = w p k := by
  rw [weights, if_pos (hp.isPrimePow.pow hk.ne'), Nat.pow_minFac hk.ne', hp.minFac_eq,
    Nat.factorization_pow_self hp]

theorem weights_zero (w : ℕ → ℕ → ℝ) : weights w 0 = 0 := by
  simp [weights, not_isPrimePow_zero]

theorem weights_nonneg {w : ℕ → ℕ → ℝ}
    (hw : ∀ p, p.Prime → ∀ k, 0 ≤ w p k) (n : ℕ) : 0 ≤ weights w n := by
  classical
  unfold weights
  split_ifs with h
  · exact hw _ (Nat.minFac_prime h.ne_one) _
  · exact le_rfl

/-- Mathlib's level-one discriminant supplies the first local trace. -/
def deltaLocal (p k : ℕ) : ℝ :=
  let τ := (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p
  goodWeight (τ / (Real.sqrt ((p : ℝ) ^ 11) : ℂ)) 1 p k

theorem deltaLocal_nonneg (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ deltaLocal p k :=
  goodWeight_nonneg _ _ hp.one_le k

/-- Full local tensor for the level-23 form, with the inertia-invariant
two-dimensional tensor factor at the conductor prime. -/
def level23Local (a : ℕ → ℤ) (p k : ℕ) : ℝ :=
  if p = 23 then 2 * Real.log 23
  else goodWeight (a p) (jacobiSym (p : ℤ) 23) p k

theorem level23Local_nonneg (a : ℕ → ℤ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    0 ≤ level23Local a p k := by
  unfold level23Local
  split_ifs
  · positivity
  · exact goodWeight_nonneg _ _ hp.one_le k

theorem level23_weight_at_conductor (a : ℕ → ℤ) {k : ℕ} (hk : 0 < k) :
    weights (level23Local a) (23 ^ k) = 2 * Real.log 23 := by
  rw [weights_prime_pow _ (by decide : Nat.Prime 23) hk]
  simp [level23Local]

/-- Analytic realization of these precise local weights. The entire function
here removes the pole at one; it does not include archimedean gamma factors. -/
structure AnalyticInput (w : ℕ → ℕ → ℝ) (L : ℂ → ℂ) where
  regularized : ℂ → ℂ
  constantTerm : ℝ
  entire : Differentiable ℂ regularized
  regularized_eq : ∀ s : ℂ, s ≠ 1 → regularized s = (s - 1) * L s
  regularized_one : regularized 1 ≠ 0
  logDeriv_one : deriv regularized 1 / regularized 1 = (constantTerm : ℂ)
  boundary : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → L s ≠ 0
  summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (weights w n : ℂ)) s
  logDeriv : ∀ s : ℂ, 1 < s.re →
    LSeries (fun n => (weights w n : ℂ)) s = -(deriv L s / L s)
  reflect : ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → L (1 - s) = 0

def AnalyticInput.positiveData {w L} (A : AnalyticInput w L)
    (hw : ∀ p, p.Prime → ∀ k, 0 ≤ w p k) : PositiveLFunctionData where
  L := L
  vonMangoldt := weights w
  poleOrder := 1
  eulerKronecker := A.constantTerm
  poleOrder_pos := by decide
  vonMangoldt_zero := weights_zero w
  vonMangoldt_nonneg := weights_nonneg hw
  completion := A.regularized
  completion_diff := A.entire
  completion_eq := by simpa only [pow_one] using A.regularized_eq
  completion_one_ne_zero := A.regularized_one
  completion_logDeriv_one := A.logDeriv_one
  L_ne_zero_of_one_le_re := A.boundary
  LSeries_summable := A.summable
  LSeries_eq_neg_logDeriv := A.logDeriv
  chebyshev_quad_bound := T6Growth.quadratic_of_LSeriesSummable_two (weights w)
    (weights_nonneg hw) (A.summable 2 (by norm_num))

def smoothedError (w : ℕ → ℕ → ℝ) (γ y : ℝ) : ℝ :=
  (∑ n ∈ Finset.range (⌊y⌋₊ + 1), weights w n * max (y / n - 1) 0)
    - y * Real.log y + (1 + γ) * y

def StripGRH (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1 / 2

theorem rankinSelberg_GRH_of_windows {w L} (A : AnalyticInput w L)
    (hw : ∀ p, p.Prime → ∀ k, 0 ≤ w p k) {lam : ℝ} (hlam : 1 < lam)
    (windows : OneSidedWindowsLambda lam (smoothedError w A.constantTerm)) : StripGRH L := by
  apply GRH_of_lambda_windows_and_zeroSymmetry (A.positiveData hw) hlam A.reflect
  have hG : selbergG (A.positiveData hw) = smoothedError w A.constantTerm := by
    funext y
    simp [selbergG, AnalyticInput.positiveData, smoothedError]
  rwa [hG]

end T6Rankin

#print axioms T6Rankin.powerTrace_roots
#print axioms T6Rankin.goodWeight_roots
#print axioms T6Rankin.goodWeight_real_square
#print axioms T6Rankin.goodWeight_nonneg
#print axioms T6Rankin.weights_prime_pow
#print axioms T6Rankin.weights_zero
#print axioms T6Rankin.weights_nonneg
#print axioms T6Rankin.deltaLocal_nonneg
#print axioms T6Rankin.level23Local_nonneg
#print axioms T6Rankin.level23_weight_at_conductor
#print axioms T6Rankin.AnalyticInput.positiveData
#print axioms T6Rankin.rankinSelberg_GRH_of_windows
