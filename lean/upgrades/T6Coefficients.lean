import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic

/-! Exact local arithmetic for the discriminant −23 cubic and the eta product.
The q-series is defined by its stabilized coefficients. Every coefficient is
proved equal to the coefficient of every sufficiently long product in ℤ[[X]].
The Dirichlet convolution uses the cubic's local Artin coefficient model. -/

namespace T6Coefficients

open PowerSeries

/-- The coefficient operator for multiplication by `1 - X^k`. -/
def removeShift (k : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - if k ≤ n then a (n-k) else 0

/-- The starting series is X. Stage m+1 includes the two factors indexed by m+1. -/
def etaRow : ℕ → ℕ → ℤ
  | 0 => fun n => if n = 1 then 1 else 0
  | m+1 => removeShift (23 * (m+1)) (removeShift (m+1) (etaRow m))

/-- The full formal eta product, interpreted coefficient by coefficient. -/
def eta23Coeff (n : ℕ) : ℤ := etaRow n n

noncomputable def eta23Series : PowerSeries ℤ := PowerSeries.mk eta23Coeff

noncomputable def etaPartial (m : ℕ) : PowerSeries ℤ :=
  X * ∏ j ∈ Finset.range m, ((1 - X^(j+1)) * (1 - X^(23*(j+1))))

theorem coeff_mul_one_sub_X_pow (P : PowerSeries ℤ) (k n : ℕ) :
    coeff n (P * (1 - X^k)) = removeShift k (fun i => coeff i P) n := by
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', removeShift]

theorem coeff_etaPartial (m n : ℕ) : coeff n (etaPartial m) = etaRow m n := by
  induction m generalizing n with
  | zero => simp [etaPartial, etaRow, coeff_X]
  | succ m ih =>
    have h : etaPartial (m+1) =
        etaPartial m * (1 - X^(m+1)) * (1 - X^(23*(m+1))) := by
      simp [etaPartial, Finset.prod_range_succ, mul_assoc]
    rw [h, coeff_mul_one_sub_X_pow]
    simp only [coeff_mul_one_sub_X_pow, ih, etaRow]

theorem etaRow_stable (m n : ℕ) (h : n ≤ m) : etaRow m n = eta23Coeff n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h₁ : ¬m + 1 ≤ n := by omega
    have h₂ : ¬23 * (m+1) ≤ n := by omega
    simpa only [etaRow, removeShift, if_neg h₁, if_neg h₂, sub_zero] using ih

/-- Formal coefficient stabilization for the infinite product, at EVERY degree. -/
theorem coeff_eta23Series_eq_partial {n m : ℕ} (hnm : n ≤ m) :
    coeff n eta23Series = coeff n (etaPartial m) := by
  simp only [eta23Series, coeff_mk, coeff_etaPartial, etaRow_stable m n hnm]

open scoped PowerSeries.WithPiTopology Topology
open Filter

/-- The stabilized coefficients give the actual infinite formal power series product. -/
theorem eta23Series_eq_eulerProduct :
    eta23Series = X * ∏' j : ℕ, ((1 - X^(j+1)) * (1 - X^(23*(j+1)))) := by
  have h23 : Multipliable (fun j : ℕ => (1 : PowerSeries ℤ) - X^(23*(j+1))) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
      Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro m hm
    rw [order_neg, order_X_pow]
    exact_mod_cast (show n < 23*(m+1) by omega)
  have h := ((WithPiTopology.multipliable_one_sub_X_pow ℤ).mul h23).tendsto_prod_tprod_nat
  apply tendsto_nhds_unique (f := etaPartial) ?_ (tendsto_const_nhds.mul h)
  apply (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
  intro n
  exact tendsto_atTop_of_eventually_const fun m (hnm : n < m) =>
    (coeff_eta23Series_eq_partial hnm.le).symm

/-- Distinct roots in the residue ring. The value at 0 is a harmless convention. -/
def cubicRootCount (p : ℕ) : ℕ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    (Finset.univ.filter (fun x : ZMod p => x^3 - x - 1 = 0)).card

def checkedPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 59]

theorem checkedPrimes_prime {p : ℕ} (hp : p ∈ checkedPrimes) : p.Prime := by
  simp only [checkedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem eta23_prime_table :
    checkedPrimes.map (fun p => (eta23Coeff p, cubicRootCount p)) =
      [(-1,0), (-1,0), (0,1), (0,1), (0,1), (-1,0), (0,1), (0,1),
       (1,2), (-1,0), (-1,0), (2,3)] := by
  decide +kernel

theorem eta23_eq_roots_sub_one {p : ℕ} (hp : p ∈ checkedPrimes) :
    coeff p eta23Series = (cubicRootCount p : ℤ) - 1 := by
  have hmem := List.mem_map_of_mem (f := fun q => (eta23Coeff q, cubicRootCount q)) hp
  rw [eta23_prime_table] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rw [eta23Series, coeff_mk]
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨ha, hr⟩ := h <;> norm_num [ha, hr]

/-- At 23 the inertia-invariant space is one-dimensional, so the local
denominator has no quadratic term. At good primes its quadratic coefficient is
the sign of the permutation, negative precisely in splitting type (1,2). -/
def cubicEulerDet (p : ℕ) : ℤ :=
  if p = 23 then 0 else if cubicRootCount p = 1 then -1 else 1

/-- Coefficients of the inverse polynomial (1 - tT + dT²)⁻¹. -/
def quadraticEulerCoeff (t d : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => t
  | k+2 => t * quadraticEulerCoeff t d (k+1) - d * quadraticEulerCoeff t d k

/-- The recurrence indeed inverts the stated Euler polynomial in ℤ[[X]]. -/
theorem quadraticEulerCoeff_inverse (t d : ℤ) :
    PowerSeries.mk (quadraticEulerCoeff t d) *
      (1 - C t * X^1 + C d * X^2) = 1 := by
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_X_pow',
    coeff_mul_C, coeff_mk, coeff_one]
  rcases n with _ | _ | n
  · simp [quadraticEulerCoeff]
  · simp [quadraticEulerCoeff]
  · simp [quadraticEulerCoeff]
    ring

def cubicLocalCoeff (p k : ℕ) : ℤ :=
  quadraticEulerCoeff ((cubicRootCount p : ℤ) - 1) (cubicEulerDet p) k

noncomputable def artinEulerCoeff : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod cubicLocalCoeff, by simp⟩

theorem artinEulerCoeff_multiplicative : artinEulerCoeff.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [artinEulerCoeff]
  · intro m n hm hn hmn
    simp only [artinEulerCoeff, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
      if_neg (mul_ne_zero hm hn), Nat.factorization_mul_of_coprime hmn]
    exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors cubicLocalCoeff

theorem artinEulerCoeff_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    artinEulerCoeff (p^k) = cubicLocalCoeff p k := by
  simp only [artinEulerCoeff, ArithmeticFunction.coe_mk, if_neg (pow_ne_zero k hp.ne_zero),
    hp.factorization_pow]
  exact Finsupp.prod_single_index (show cubicLocalCoeff p 0 = 1 by rfl)

theorem eta23_eq_artinEulerCoeff {p : ℕ} (hrow : p ∈ checkedPrimes) :
    coeff p eta23Series = artinEulerCoeff p := by
  rw [eta23_eq_roots_sub_one hrow]
  simpa [cubicLocalCoeff, quadraticEulerCoeff] using
    (artinEulerCoeff_prime_pow (checkedPrimes_prime hrow) 1).symm

/-- Coefficients in the zeta-times-Artin factorization, defined on all integers n ≥ 0. -/
noncomputable def dedekindConvCoeff : ArithmeticFunction ℤ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * artinEulerCoeff

theorem dedekindConvCoeff_divisor_sum (n : ℕ) :
    dedekindConvCoeff n = ∑ d ∈ n.divisors, artinEulerCoeff d :=
  ArithmeticFunction.coe_zeta_mul_apply

theorem dedekindConvCoeff_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    dedekindConvCoeff (p^k) = ∑ j ∈ Finset.range (k+1), cubicLocalCoeff p j := by
  rw [dedekindConvCoeff_divisor_sum, Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun j _ => artinEulerCoeff_prime_pow hp j

theorem dedekindConvCoeff_multiplicative : dedekindConvCoeff.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul artinEulerCoeff_multiplicative

theorem dedekindConvCoeff_coprime {m n : ℕ} (h : m.Coprime n) :
    dedekindConvCoeff (m*n) = dedekindConvCoeff m * dedekindConvCoeff n :=
  dedekindConvCoeff_multiplicative.map_mul_of_coprime h

theorem dedekindConvCoeff_prime {p : ℕ} (hp : p.Prime) :
    dedekindConvCoeff p = (cubicRootCount p : ℤ) := by
  have ht := artinEulerCoeff_prime_pow hp 1
  simp only [pow_one, cubicLocalCoeff, quadraticEulerCoeff] at ht
  rw [dedekindConvCoeff_divisor_sum, Nat.Prime.divisors hp]
  simp [hp.ne_one.symm, artinEulerCoeff_multiplicative.map_one, ht]

theorem dedekindConvCoeff_eq_one_add_eta23 {p : ℕ} (hrow : p ∈ checkedPrimes) :
    dedekindConvCoeff p = 1 + coeff p eta23Series := by
  rw [dedekindConvCoeff_prime (checkedPrimes_prime hrow), eta23_eq_roots_sub_one hrow]
  ring

end T6Coefficients

#print axioms T6Coefficients.coeff_mul_one_sub_X_pow
#print axioms T6Coefficients.coeff_etaPartial
#print axioms T6Coefficients.etaRow_stable
#print axioms T6Coefficients.coeff_eta23Series_eq_partial
#print axioms T6Coefficients.eta23Series_eq_eulerProduct
#print axioms T6Coefficients.checkedPrimes_prime
#print axioms T6Coefficients.eta23_prime_table
#print axioms T6Coefficients.eta23_eq_roots_sub_one
#print axioms T6Coefficients.quadraticEulerCoeff_inverse
#print axioms T6Coefficients.artinEulerCoeff_multiplicative
#print axioms T6Coefficients.artinEulerCoeff_prime_pow
#print axioms T6Coefficients.eta23_eq_artinEulerCoeff
#print axioms T6Coefficients.dedekindConvCoeff_divisor_sum
#print axioms T6Coefficients.dedekindConvCoeff_prime_pow
#print axioms T6Coefficients.dedekindConvCoeff_multiplicative
#print axioms T6Coefficients.dedekindConvCoeff_coprime
#print axioms T6Coefficients.dedekindConvCoeff_prime
#print axioms T6Coefficients.dedekindConvCoeff_eq_one_add_eta23
