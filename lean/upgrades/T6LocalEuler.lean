import Mathlib

/-! Formal local logarithmic derivatives for a finite multiset of Euler roots. -/
noncomputable section
namespace T6LocalEuler
open PowerSeries
open scoped ComplexConjugate

/-- The denominator of a local Euler factor. -/
def denominator (roots : List ℂ) : PowerSeries ℂ :=
  (roots.map fun r => (1 - C r * X : PowerSeries ℂ)).prod

/-- The series of strictly positive powers of a single Euler root. -/
def powers (r : ℂ) : PowerSeries ℂ := mk (fun k => r ^ k) - 1

def powerSums (roots : List ℂ) : PowerSeries ℂ := (roots.map powers).sum

private theorem single_identity (r : ℂ) :
    powers r * (1 - C r * X) = -X * derivative ℂ (1 - C r * X) := by
  have hgeom : mk (fun k => r ^ k) * (1 - C r * X) = (1 : PowerSeries ℂ) := by
    rw [mul_sub, mul_one, ← mul_assoc]
    apply PowerSeries.ext
    intro k
    cases k with
    | zero => simp
    | succ k => simp [coeff_succ_mul_X, coeff_mul_C, coeff_one, pow_succ]
  rw [powers, sub_mul, hgeom, one_mul]
  simp [Derivation.leibniz, smul_eq_mul, mul_comm]

/-- Polynomial form of the local logarithmic-derivative formula. -/
theorem powerSums_mul_denominator (roots : List ℂ) :
    powerSums roots * denominator roots = -X * derivative ℂ (denominator roots) := by
  induction roots with
  | nil => simp [powerSums, denominator]
  | cons r rs ih =>
    change (powers r + powerSums rs) * ((1 - C r * X) * denominator rs) =
      -X * derivative ℂ ((1 - C r * X) * denominator rs)
    calc
      _ = (powers r * (1 - C r * X)) * denominator rs +
          (powerSums rs * denominator rs) * (1 - C r * X) := by ring
      _ = _ := by rw [single_identity, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem denominator_constant (roots : List ℂ) : constantCoeff (denominator roots) = 1 := by
  induction roots with
  | nil => simp [denominator]
  | cons r rs ih =>
    change constantCoeff ((1 - C r * X) * denominator rs) = _
    simp [ih]

/-- The local coefficient series after division by log(p). -/
def localLog (roots : List ℂ) : PowerSeries ℂ :=
  -X * derivative ℂ (denominator roots) * (denominator roots)⁻¹

theorem localLog_eq_powerSums (roots : List ℂ) : localLog roots = powerSums roots := by
  rw [localLog, ← powerSums_mul_denominator, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
  simp [denominator_constant]

theorem coeff_localLog {k : ℕ} (hk : 0 < k) (roots : List ℂ) :
    coeff k (localLog roots) = (roots.map fun r => r ^ k).sum := by
  rw [localLog_eq_powerSums]
  induction roots with
  | nil => simp [powerSums]
  | cons r rs ih =>
    change coeff k (powers r + powerSums rs) = r ^ k + (rs.map fun x => x ^ k).sum
    simp only [map_add, powers, map_sub, coeff_mk, coeff_one, if_neg hk.ne', sub_zero, ih]

/-- The four good-prime tensor eigenvalues give the squared norm of the trace. -/
theorem coeff_good_tensor (a b : ℂ) {k : ℕ} (hk : 0 < k) :
    coeff k (localLog [a * conj a, a * conj b, b * conj a, b * conj b]) =
      (Complex.normSq (a ^ k + b ^ k) : ℂ) := by
  rw [coeff_localLog hk, Complex.normSq_eq_conj_mul_self]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    map_add, map_pow, mul_pow]
  ring

/-- Two inertia-fixed unit roots at the conductor prime each contribute one. -/
theorem coeff_ramified_tensor {k : ℕ} (hk : 0 < k) :
    coeff k (localLog [1, 1]) = 2 := by
  rw [coeff_localLog hk]
  norm_num

end T6LocalEuler

#print axioms T6LocalEuler.powerSums_mul_denominator
#print axioms T6LocalEuler.denominator_constant
#print axioms T6LocalEuler.localLog_eq_powerSums
#print axioms T6LocalEuler.coeff_localLog
#print axioms T6LocalEuler.coeff_good_tensor
#print axioms T6LocalEuler.coeff_ramified_tensor
