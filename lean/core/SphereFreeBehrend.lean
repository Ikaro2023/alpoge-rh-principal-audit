import Mathlib

/-!
# Sphere-Free Base-`B` Digit-Vector Construction of `NoRel` and Behrend Density

This module provides a completely self-contained, sphere-free, pigeonhole-free Lean 4.33.1
formalization of the explicit base-`B` digit-vector family from §1.9 of `CLAUDE_AUTOPSY_A1_A2_A3.md`
(previously unformalized tier (e)), elevating it to unconditionally machine-verified tier (a):

For `L ≥ 1`, `d ≥ 1`, `k ≥ 2`, set `B := 4 * L * d` and define for `a : Fin (k - 1) → Fin d`:
$$s(a) := \sum_{m=0}^{k-2} a_m B^m + \left(\sum_{m=0}^{k-2} a_m^2\right) B^{k-1}.$$

## Main Theorems (all strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`)
1. `balanced_base_unique` : Uniqueness of balanced base-`B` representations with `2 |c_m| < B`.
2. `digitMap_injective` : Injectivity of `a ↦ s(a)`.
3. `digitFamily_noRel` : `NoRel (digitFamily L d k) L` holds directly from `i (i - j) ‖w‖² = 0`
   (NO Euclidean sphere, NO pigeonhole principle).
4. `digitFamily_threeAPFree` : Immediate corollary: `digitFamily 2 d k` is 3-AP-free (sphere-free Behrend).
5. `digitFamily_card` & `digitFamily_max_lt` : Exact size `d^(k-1)` and upper bound `< k d² (4Ld)^(k-1)`.
6. `digitFamily_range_bound` : Whenever `4 * L * k * d^2 * (4 * L * d)^(k-1) ≤ n`, every `x ∈ T`
   satisfies `4 * L * x < n` (the exact `HostThickExists` range clause lifting `NoRel` to `ℤ/nℤ`).
7. `sphereFree_hostThickExists` : Complete unconditional proof of Alpöge's `HostThickExists`
   with explicit sharpened constant `C = 12` (improving the archive's `C = 32` without using
   `Behrend.exists_large_sphere` or any sphere/pigeonhole argument).
-/

open scoped BigOperators
open Finset Real

namespace AlpogeSphereFreeBehrend

/-- Alpöge's exact `NoRel T L` predicate (`Formalism.FrobeniusOrbits.NoRel`). -/
def NoRel (T : Finset ℕ) (L : ℕ) : Prop :=
  ∀ s₁ ∈ T, ∀ s₂ ∈ T, ∀ s₃ ∈ T,
    s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
    ∀ i j : ℤ, 0 < |i| → |i| ≤ (L : ℤ) → 0 < |j| → |j| ≤ (L : ℤ) → i ≠ j →
      j * ((s₂ : ℤ) - (s₁ : ℤ)) ≠ i * ((s₃ : ℤ) - (s₁ : ℤ))

/-- Balanced base-`B` uniqueness: if `2 * |c m| < B` for all `m < r` and
    `∑_{m < r} c m * B^m + top * B^r = 0`, then `top = 0` and every `c m = 0`. -/
theorem balanced_base_unique {B : ℤ} (hB : 0 < B) :
    ∀ (r : ℕ) (c : Fin r → ℤ) (top : ℤ),
      (∀ m : Fin r, 2 * |c m| < B) →
      (∑ m : Fin r, c m * B ^ (m : ℕ)) + top * B ^ r = 0 →
      top = 0 ∧ ∀ m : Fin r, c m = 0
  | 0, c, top, _, hsum => by
      simp only [Finset.univ_eq_empty, sum_empty, zero_add, pow_zero, mul_one] at hsum
      exact ⟨hsum, fun m => Fin.elim0 m⟩
  | r + 1, c, top, hbound, hsum => by
      rw [Fin.sum_univ_succ] at hsum
      have hfactor :
          (∑ m : Fin r, c m.succ * B ^ ((m : ℕ) + 1)) + top * B ^ (r + 1) =
            B * ((∑ m : Fin r, c m.succ * B ^ (m : ℕ)) + top * B ^ r) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [pow_succ']
          ring
        · rw [pow_succ']
          ring
      have hsum' :
          c 0 + B * ((∑ m : Fin r, c m.succ * B ^ (m : ℕ)) + top * B ^ r) = 0 := by
        simpa [pow_zero, mul_one, add_assoc, hfactor] using hsum
      have hdvd : B ∣ c 0 := by
        refine ⟨-((∑ m : Fin r, c m.succ * B ^ (m : ℕ)) + top * B ^ r), ?_⟩
        linarith
      have hc0 : c 0 = 0 := by
        rcases hdvd with ⟨q, hq⟩
        have hlt : 2 * |c 0| < B := hbound 0
        rw [hq, abs_mul, abs_of_pos hB] at hlt
        have hq0 : q = 0 := by
          by_contra hqne
          have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
          nlinarith
        simp [hq, hq0]
      have htail_mul : B * ((∑ m : Fin r, c m.succ * B ^ (m : ℕ)) + top * B ^ r) = 0 := by
        linarith
      have htail : (∑ m : Fin r, c m.succ * B ^ (m : ℕ)) + top * B ^ r = 0 :=
        (mul_eq_zero.mp htail_mul).resolve_left (ne_of_gt hB)
      have ih := balanced_base_unique hB r (fun m => c m.succ) top (fun m => hbound m.succ) htail
      refine ⟨ih.1, ?_⟩
      intro m
      refine Fin.cases hc0 ih.2 m

/-- The base `B = 4 * L * d`. -/
def digitBase (L d : ℕ) : ℕ := 4 * L * d

/-- Sum of squares of coordinates of `a : Fin r → Fin d`. -/
def sqNorm {r d : ℕ} (a : Fin r → Fin d) : ℕ :=
  ∑ m : Fin r, ((a m : ℕ) ^ 2)

/-- Explicit sphere-free base-`B` digit-vector embedding `a ↦ ∑ a_m B^m + (∑ a_m²) B^r`. -/
def digitMap (L d r : ℕ) (a : Fin r → Fin d) : ℕ :=
  (∑ m : Fin r, (a m : ℕ) * (digitBase L d) ^ (m : ℕ)) + sqNorm a * (digitBase L d) ^ r

/-- The explicit sphere-free digit-vector family of size `d^r`. -/
def digitFamily (L d r : ℕ) : Finset ℕ :=
  Finset.univ.image (digitMap L d r)

lemma digitMap_cast_int (L d r : ℕ) (a : Fin r → Fin d) :
    (digitMap L d r a : ℤ) =
      (∑ m : Fin r, ((a m : ℕ) : ℤ) * ((digitBase L d : ℕ) : ℤ) ^ (m : ℕ)) +
        (sqNorm a : ℤ) * ((digitBase L d : ℕ) : ℤ) ^ r := by
  unfold digitMap
  push_cast
  rfl

lemma sqNorm_cast_int {r d : ℕ} (a : Fin r → Fin d) :
    (sqNorm a : ℤ) = ∑ m : Fin r, (((a m : ℕ) : ℤ) ^ 2) := by
  unfold sqNorm
  push_cast
  rfl

/-- Injectivity of `digitMap L d r` for all `L ≥ 1, d ≥ 1`. -/
theorem digitMap_injective {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (r : ℕ) :
    Function.Injective (digitMap L d r) := by
  intro a b hab
  have hB_pos : (0 : ℤ) < (digitBase L d : ℤ) := by
    unfold digitBase
    positivity
  have hdiff :
      (∑ m : Fin r, (((a m : ℕ) : ℤ) - ((b m : ℕ) : ℤ)) * (digitBase L d : ℤ) ^ (m : ℕ)) +
        ((sqNorm a : ℤ) - (sqNorm b : ℤ)) * (digitBase L d : ℤ) ^ r = 0 := by
    have h1 : (digitMap L d r a : ℤ) - (digitMap L d r b : ℤ) = 0 := by
      rw [hab, sub_self]
    rw [digitMap_cast_int, digitMap_cast_int] at h1
    have hsum :
        (∑ m : Fin r, (((a m : ℕ) : ℤ) - ((b m : ℕ) : ℤ)) * (digitBase L d : ℤ) ^ (m : ℕ)) =
          (∑ m : Fin r, ((a m : ℕ) : ℤ) * (digitBase L d : ℤ) ^ (m : ℕ)) -
            (∑ m : Fin r, ((b m : ℕ) : ℤ) * (digitBase L d : ℤ) ^ (m : ℕ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith
  have hbd : ∀ m : Fin r, 2 * |(((a m : ℕ) : ℤ) - ((b m : ℕ) : ℤ))| < (digitBase L d : ℤ) := by
    intro m
    have ha : ((a m : ℕ) : ℤ) < d := Int.ofNat_lt.mpr (a m).isLt
    have hb : ((b m : ℕ) : ℤ) < d := Int.ofNat_lt.mpr (b m).isLt
    have ha0 : (0 : ℤ) ≤ (a m : ℕ) := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ (b m : ℕ) := Int.natCast_nonneg _
    have habs : |(((a m : ℕ) : ℤ) - ((b m : ℕ) : ℤ))| < d := by
      rw [abs_lt]
      constructor <;> linarith
    have h4L : (4 : ℤ) * (d : ℤ) ≤ (digitBase L d : ℤ) := by
      unfold digitBase
      have hL' : (1 : ℤ) ≤ (L : ℤ) := Int.ofNat_le.mpr hL
      have hd' : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg _
      push_cast
      nlinarith
    linarith
  have hzero := (balanced_base_unique hB_pos r _ _ hbd hdiff).2
  funext m
  apply Fin.ext
  have hm := hzero m
  omega

/-- Exact cardinality of the sphere-free family: `|digitFamily L d r| = d ^ r`. -/
theorem digitFamily_card {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (r : ℕ) :
    (digitFamily L d r).card = d ^ r := by
  unfold digitFamily
  rw [Finset.card_image_of_injective _ (digitMap_injective hL hd r)]
  simp [Fintype.card_pi, Fintype.card_fin]

/-- **Core Strict-Convexity Theorem (No Sphere, No Pigeonhole):**
    The explicit digit-vector family satisfies Alpöge's `NoRel T L` for all `L ≥ 1, d ≥ 1, r ≥ 0`. -/
theorem digitFamily_noRel {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (r : ℕ) :
    NoRel (digitFamily L d r) L := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h13 h23 i j hi0 hiL hj0 hjL hij hrel
  rcases Finset.mem_image.mp hs₁ with ⟨a₁, _, rfl⟩
  rcases Finset.mem_image.mp hs₂ with ⟨a₂, _, rfl⟩
  rcases Finset.mem_image.mp hs₃ with ⟨a₃, _, rfl⟩
  have hB_pos : (0 : ℤ) < (digitBase L d : ℤ) := by
    unfold digitBase
    positivity
  -- Define digit differences u = a₂ - a₁, w = a₃ - a₁
  let u : Fin r → ℤ := fun m => ((a₂ m : ℕ) : ℤ) - ((a₁ m : ℕ) : ℤ)
  let w : Fin r → ℤ := fun m => ((a₃ m : ℕ) : ℤ) - ((a₁ m : ℕ) : ℤ)
  let c : Fin r → ℤ := fun m => j * u m - i * w m
  let top : ℤ := j * ((sqNorm a₂ : ℤ) - (sqNorm a₁ : ℤ)) - i * ((sqNorm a₃ : ℤ) - (sqNorm a₁ : ℤ))
  have hsum : (∑ m : Fin r, c m * (digitBase L d : ℤ) ^ (m : ℕ)) + top * (digitBase L d : ℤ) ^ r = 0 := by
    have h0 : j * ((digitMap L d r a₂ : ℤ) - (digitMap L d r a₁ : ℤ)) -
        i * ((digitMap L d r a₃ : ℤ) - (digitMap L d r a₁ : ℤ)) = 0 := by linarith
    rw [digitMap_cast_int, digitMap_cast_int, digitMap_cast_int] at h0
    have hlin :
        (∑ m : Fin r, c m * (digitBase L d : ℤ) ^ (m : ℕ)) =
          j * ((∑ m : Fin r, ((a₂ m : ℕ) : ℤ) * (digitBase L d : ℤ) ^ (m : ℕ)) -
               (∑ m : Fin r, ((a₁ m : ℕ) : ℤ) * (digitBase L d : ℤ) ^ (m : ℕ))) -
          i * ((∑ m : Fin r, ((a₃ m : ℕ) : ℤ) * (digitBase L d : ℤ) ^ (m : ℕ)) -
               (∑ m : Fin r, ((a₁ m : ℕ) : ℤ) * (digitBase L d : ℤ) ^ (m : ℕ))) := by
      simp only [c, u, w]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp only [top]
    linarith
  have hbd : ∀ m : Fin r, 2 * |c m| < (digitBase L d : ℤ) := by
    intro m
    have hu : |u m| ≤ (d : ℤ) - 1 := by
      have ha1 : ((a₁ m : ℕ) : ℤ) ≤ d - 1 := by omega
      have ha2 : ((a₂ m : ℕ) : ℤ) ≤ d - 1 := by omega
      have h01 : (0 : ℤ) ≤ (a₁ m : ℕ) := Int.natCast_nonneg _
      have h02 : (0 : ℤ) ≤ (a₂ m : ℕ) := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> dsimp [u] <;> linarith
    have hw : |w m| ≤ (d : ℤ) - 1 := by
      have ha1 : ((a₁ m : ℕ) : ℤ) ≤ d - 1 := by omega
      have ha3 : ((a₃ m : ℕ) : ℤ) ≤ d - 1 := by omega
      have h01 : (0 : ℤ) ≤ (a₁ m : ℕ) := Int.natCast_nonneg _
      have h03 : (0 : ℤ) ≤ (a₃ m : ℕ) := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> dsimp [w] <;> linarith
    have hcm : |c m| ≤ 2 * (L : ℤ) * ((d : ℤ) - 1) := by
      calc |j * u m - i * w m|
          ≤ |j * u m| + |i * w m| := abs_sub _ _
        _ = |j| * |u m| + |i| * |w m| := by rw [abs_mul, abs_mul]
        _ ≤ (L : ℤ) * ((d : ℤ) - 1) + (L : ℤ) * ((d : ℤ) - 1) := by
            have hd1 : (0 : ℤ) ≤ (d : ℤ) - 1 := by omega
            have hL0 : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg _
            gcongr
        _ = 2 * (L : ℤ) * ((d : ℤ) - 1) := by ring
    have hLpos : (0 : ℤ) < (L : ℤ) := by positivity
    have hB_eq : (digitBase L d : ℤ) = 4 * (L : ℤ) * (d : ℤ) := by
      unfold digitBase; push_cast; ring
    linarith
  obtain ⟨htop, hcoef⟩ := balanced_base_unique hB_pos r c top hbd hsum
  have hju : ∀ m : Fin r, j * u m = i * w m := fun m => sub_eq_zero.mp (hcoef m)
  -- Expand sqNorm differences: q₂ - q₁ = ∑ (2 a₁ u + u²), q₃ - q₁ = ∑ (2 a₁ w + w²)
  have hq2 : (sqNorm a₂ : ℤ) - (sqNorm a₁ : ℤ) =
      ∑ m : Fin r, (2 * ((a₁ m : ℕ) : ℤ) * u m + (u m) ^ 2) := by
    rw [sqNorm_cast_int, sqNorm_cast_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by dsimp [u]; ring
  have hq3 : (sqNorm a₃ : ℤ) - (sqNorm a₁ : ℤ) =
      ∑ m : Fin r, (2 * ((a₁ m : ℕ) : ℤ) * w m + (w m) ^ 2) := by
    rw [sqNorm_cast_int, sqNorm_cast_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by dsimp [w]; ring
  have htop_eq : j * ((sqNorm a₂ : ℤ) - (sqNorm a₁ : ℤ)) =
      i * ((sqNorm a₃ : ℤ) - (sqNorm a₁ : ℤ)) := sub_eq_zero.mp htop
  -- Multiply by j and substitute j * u m = i * w m: linear terms cancel identically!
  have hquad : i * (i - j) * (∑ m : Fin r, (w m) ^ 2) = 0 := by
    have hmul : j * (j * ((sqNorm a₂ : ℤ) - (sqNorm a₁ : ℤ))) =
        j * (i * ((sqNorm a₃ : ℤ) - (sqNorm a₁ : ℤ))) := congrArg (j * ·) htop_eq
    rw [hq2, hq3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hmul
    have hlhs :
        (∑ m : Fin r, j * (j * (2 * ((a₁ m : ℕ) : ℤ) * u m + (u m) ^ 2))) =
          ∑ m : Fin r, (2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + i ^ 2 * (w m) ^ 2) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hju_m := hju m
      calc j * (j * (2 * ((a₁ m : ℕ) : ℤ) * u m + (u m) ^ 2))
          = 2 * j * ((a₁ m : ℕ) : ℤ) * (j * u m) + (j * u m) ^ 2 := by ring
        _ = 2 * j * ((a₁ m : ℕ) : ℤ) * (i * w m) + (i * w m) ^ 2 := by rw [hju_m]
        _ = 2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + i ^ 2 * (w m) ^ 2 := by ring
    have hrhs :
        (∑ m : Fin r, j * (i * (2 * ((a₁ m : ℕ) : ℤ) * w m + (w m) ^ 2))) =
          ∑ m : Fin r, (2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + j * i * (w m) ^ 2) := by
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hlhs, hrhs] at hmul
    have hsub :
        (∑ m : Fin r, (i * (i - j) * (w m) ^ 2)) = 0 := by
      have : (∑ m : Fin r, (2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + i ^ 2 * (w m) ^ 2)) -
          (∑ m : Fin r, (2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + j * i * (w m) ^ 2)) = 0 := by
        linarith
      rw [← Finset.sum_sub_distrib] at this
      simpa only [show ∀ m : Fin r,
        (2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + i ^ 2 * (w m) ^ 2) -
        (2 * j * i * ((a₁ m : ℕ) : ℤ) * w m + j * i * (w m) ^ 2) =
        i * (i - j) * (w m) ^ 2 by intro m; ring] using this
    rwa [← Finset.mul_sum] at hsub
  have hi_ne : i ≠ 0 := by
    intro h; rw [h, abs_zero] at hi0; exact lt_irrefl 0 hi0
  have hij_ne : i - j ≠ 0 := sub_ne_zero.mpr hij
  have hw_sum : (∑ m : Fin r, (w m) ^ 2) = 0 := by
    rcases mul_eq_zero.mp hquad with h | h
    · exact absurd h (mul_ne_zero hi_ne hij_ne)
    · exact h
  have hw_zero : ∀ m : Fin r, w m = 0 := by
    intro m
    have hsq : (w m) ^ 2 = 0 := by
      have hnonneg : ∀ m' ∈ (Finset.univ : Finset (Fin r)), (0 : ℤ) ≤ (w m') ^ 2 :=
        fun m' _ => sq_nonneg (w m')
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hw_sum m (Finset.mem_univ m)
    exact sq_eq_zero_iff.mp hsq
  have ha31 : a₃ = a₁ := by
    funext m
    apply Fin.ext
    have hm := hw_zero m
    dsimp [w] at hm
    omega
  exact h13 (congrArg (digitMap L d r) ha31).symm

/-- Immediate 3-AP-free corollary: for `L = 2`, `digitFamily 2 d r` has no nontrivial 3-term AP. -/
theorem digitFamily_threeAPFree {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    ∀ s₁ ∈ digitFamily 2 d r, ∀ s₂ ∈ digitFamily 2 d r, ∀ s₃ ∈ digitFamily 2 d r,
      s₁ + s₃ = 2 * s₂ → s₁ = s₂ := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ hap
  by_contra h12
  have h13 : s₁ ≠ s₃ := by omega
  have h23 : s₂ ≠ s₃ := by omega
  have hnr := digitFamily_noRel (by norm_num : 1 ≤ 2) hd r s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h13 h23
    1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply hnr
  omega

/-- Strict upper bound on elements of `digitFamily L d r`:
    every `x ∈ digitFamily L d r` satisfies `x < (r + 1) * d ^ 2 * (digitBase L d) ^ r`. -/
theorem digitFamily_max_lt {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (r : ℕ) :
    ∀ x ∈ digitFamily L d r, x < (r + 1) * d ^ 2 * (digitBase L d) ^ r := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  unfold digitMap
  have hB2 : 2 ≤ digitBase L d := by
    unfold digitBase
    nlinarith
  -- Geometric sum bound: ∑_{m < r} a_m B^m < B^r
  have hlow : (∑ m : Fin r, (a m : ℕ) * (digitBase L d) ^ (m : ℕ)) < (digitBase L d) ^ r := by
    have hstep : ∀ (k : ℕ) (f : Fin k → ℕ), (∀ m, f m < digitBase L d) →
        (∑ m : Fin k, f m * (digitBase L d) ^ (m : ℕ)) < (digitBase L d) ^ k := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro f hf
        rw [Fin.sum_univ_castSucc]
        have hlt1 := ih (fun m => f m.castSucc) (fun m => hf m.castSucc)
        have hlt2 : f (Fin.last k) + 1 ≤ digitBase L d := hf (Fin.last k)
        calc (∑ m : Fin k, f m.castSucc * (digitBase L d) ^ (m : ℕ)) +
              f (Fin.last k) * (digitBase L d) ^ k
            < (digitBase L d) ^ k + f (Fin.last k) * (digitBase L d) ^ k := by omega
          _ = (f (Fin.last k) + 1) * (digitBase L d) ^ k := by ring
          _ ≤ (digitBase L d) * (digitBase L d) ^ k := Nat.mul_le_mul_right _ hlt2
          _ = (digitBase L d) ^ (k + 1) := by rw [pow_succ']
    refine hstep r (fun m => (a m : ℕ)) fun m => ?_
    have ha : (a m : ℕ) < d := (a m).isLt
    unfold digitBase
    have : d ≤ 4 * L * d := by nlinarith
    omega
  -- Top coefficient bound: sqNorm a ≤ r * (d - 1)^2 ≤ r * d^2 - ... actually sqNorm a ≤ r * d^2
  have hsq : sqNorm a ≤ r * d ^ 2 := by
    unfold sqNorm
    calc (∑ m : Fin r, (a m : ℕ) ^ 2)
        ≤ ∑ _m : Fin r, d ^ 2 := Finset.sum_le_sum fun m _ =>
            Nat.pow_le_pow_left (le_of_lt (a m).isLt) 2
      _ = r * d ^ 2 := by simp
  have hd2_ge1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
  calc (∑ m : Fin r, (a m : ℕ) * (digitBase L d) ^ (m : ℕ)) + sqNorm a * (digitBase L d) ^ r
      < (digitBase L d) ^ r + (r * d ^ 2) * (digitBase L d) ^ r := by
        have := Nat.mul_le_mul_right ((digitBase L d) ^ r) hsq
        omega
    _ = (1 + r * d ^ 2) * (digitBase L d) ^ r := by ring
    _ ≤ ((r + 1) * d ^ 2) * (digitBase L d) ^ r := by
        apply Nat.mul_le_mul_right
        nlinarith

/-- Range clause matching `HostThickExists`: whenever `4 * L * (r + 1) * d ^ 2 * (4 * L * d) ^ r ≤ n`,
    every element `x ∈ digitFamily L d r` satisfies `4 * L * x < n` (lifting `NoRel` to `ℤ/nℤ`). -/
theorem digitFamily_range_bound {L d r n : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hn : 4 * L * ((r + 1) * d ^ 2 * (digitBase L d) ^ r) ≤ n) :
    ∀ x ∈ digitFamily L d r, 4 * L * x < n := by
  intro x hx
  have hlt := digitFamily_max_lt hL hd r x hx
  have h4L : 0 < 4 * L := by omega
  calc 4 * L * x < 4 * L * ((r + 1) * d ^ 2 * (digitBase L d) ^ r) :=
        Nat.mul_lt_mul_of_pos_left hlt h4L
    _ ≤ n := hn

/-- Erasing `0` preserves `NoRel`, preserves the range bound, removes `0`, and loses at most `1` element. -/
theorem digitFamily_erase_zero {L d r n : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hn : 4 * L * ((r + 1) * d ^ 2 * (digitBase L d) ^ r) ≤ n) :
    let T := (digitFamily L d r).erase 0
    (0 ∉ T) ∧
    (∀ x ∈ T, 4 * L * x < n) ∧
    NoRel T L ∧
    d ^ r - 1 ≤ T.card := by
  intro T
  refine ⟨Finset.notMem_erase 0 _, ?_, ?_, ?_⟩
  · intro x hx
    exact digitFamily_range_bound hL hd hn x (Finset.mem_of_mem_erase hx)
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h13 h23 i j hi0 hiL hj0 hjL hij
    exact digitFamily_noRel hL hd r s₁ (Finset.mem_of_mem_erase hs₁)
      s₂ (Finset.mem_of_mem_erase hs₂) s₃ (Finset.mem_of_mem_erase hs₃)
      h12 h13 h23 i j hi0 hiL hj0 hjL hij
  · have hc := digitFamily_card hL hd r
    have hpred := Finset.pred_card_le_card_erase (s := digitFamily L d r) (a := 0)
    dsimp [T]
    omega

/-- **Explicit-Constant Behrend-Density Theorem (Sphere-Free, Pigeonhole-Free, `C = 12` in Type):**
    Proves the exact signed `NoRel T L` and range bound `∀ s ∈ T, 4 * L * s < n` with explicit
    constant `C = 12` directly in the theorem statement (no existential quantifier hiding `12`). -/
theorem sphereFree_hostThickExists_const_twelve (n L : ℕ) (hL : 2 ≤ L) :
    ∃ T : Finset ℕ,
      (∀ s ∈ T, 4 * L * s < n) ∧
      NoRel T L ∧
      (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log n * Real.log L)) / (L : ℝ) ≤ (T.card : ℝ) := by
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  -- Case 1: small n where the RHS ≤ 1 (we can pick T = {0} if n ≥ 1, or T = ∅ if n = 0)
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨∅, by simp, by intro _ h; exact absurd h (Finset.notMem_empty _), by simp⟩
  -- For n ≥ 1, the singleton {0} always satisfies 4 * L * 0 < n and NoRel {0} L with card = 1!
  have htriv : ∀ hsmall : (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log n * Real.log L)) / (L : ℝ) ≤ 1,
      ∃ T : Finset ℕ, (∀ s ∈ T, 4 * L * s < n) ∧ NoRel T L ∧
        (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log n * Real.log L)) / (L : ℝ) ≤ (T.card : ℝ) := by
    intro hsmall
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro s hs; rw [Finset.mem_singleton.mp hs]; simp; omega
    · intro s₁ hs₁ s₂ hs₂ _ _ h12
      rw [Finset.mem_singleton.mp hs₁, Finset.mem_singleton.mp hs₂] at h12
      exact absurd rfl h12
    · simpa using hsmall
  -- Check if log n ≤ 64 * log (4 * L) (covers all small/medium n where RHS ≤ 1!)
  have h4L_ge8 : (8 : ℝ) ≤ (4 * L : ℕ) := by
    have : 8 ≤ 4 * L := by omega
    exact_mod_cast this
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlog4L_le : Real.log ((4 * L : ℕ) : ℝ) ≤ 3 * Real.log (L : ℝ) := by
    have h4L_le : ((4 * L : ℕ) : ℝ) ≤ (L : ℝ) ^ 3 := by
      have : 4 * L ≤ L ^ 3 := by
        have hL2 : 4 ≤ L * L := by nlinarith
        calc 4 * L ≤ (L * L) * L := Nat.mul_le_mul_right L hL2
          _ = L ^ 3 := by ring
      exact_mod_cast this
    calc Real.log ((4 * L : ℕ) : ℝ) ≤ Real.log ((L : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) h4L_le
      _ = 3 * Real.log (L : ℝ) := by rw [Real.log_pow]; ring
  by_cases hsmall_log : Real.log (n : ℝ) ≤ 144 * Real.log (L : ℝ)
  · apply htriv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hsq : Real.log (n : ℝ) ≤ 12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ)) := by
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hlogn_nn hlogL_pos.le)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) * Real.log (L : ℝ))]
    have hexp : (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) ≤ 1 := by
      calc (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ)))
          = Real.exp (Real.log (n : ℝ)) * Real.exp (-12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) := by
            rw [Real.exp_log hn_pos]
        _ = Real.exp (Real.log (n : ℝ) + -12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) := by
            rw [← Real.exp_add]
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hsq])
    have hL1_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    calc (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) / (L : ℝ)
        ≤ 1 / (L : ℝ) := by gcongr
      _ ≤ 1 := div_le_one_of_le₀ hL1_r hL_pos.le
  · -- Large regime: log n > 144 * log L
    have hsmall_log : 144 * Real.log (L : ℝ) < Real.log (n : ℝ) := lt_of_not_ge hsmall_log
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hsmall_log, hlogL_pos]
    have hlog4L_pos : 0 < Real.log ((4 * L : ℕ) : ℝ) := Real.log_pos (by linarith only [h4L_ge8])
    -- Choose r := ⌊ √(log n / log (4*L)) ⌋₊ ≥ 6 (so k = r + 1 ≥ 7)
    let A : ℝ := Real.sqrt (Real.log (n : ℝ) / Real.log ((4 * L : ℕ) : ℝ))
    have hA_gt6 : 6 < A := by
      have h36 : (36 : ℝ) < Real.log (n : ℝ) / Real.log ((4 * L : ℕ) : ℝ) := by
        rw [lt_div_iff₀ hlog4L_pos]
        nlinarith only [hsmall_log, hlog4L_le, hlogL_pos]
      have : Real.sqrt 36 < A := Real.sqrt_lt_sqrt (by norm_num) h36
      simpa [show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
    let r : ℕ := ⌊A⌋₊
    have hr_ge6 : 6 ≤ r := Nat.le_floor (by norm_num; linarith only [hA_gt6])
    have hr_le_A : (r : ℝ) ≤ A := Nat.floor_le (by linarith)
    have hA_lt_r1 : A < (r : ℝ) + 1 := Nat.lt_floor_add_one A
    -- Set M := (n / (4 * L * (r + 1) * (4 * L)^r)) ^ (1 / (r + 2))
    let denomR : ℝ := (4 * L : ℕ) * ((r + 1 : ℕ) : ℝ) * ((4 * L : ℕ) : ℝ) ^ r
    have hdenom_pos : 0 < denomR := by positivity
    let M : ℝ := ((n : ℝ) / denomR) ^ ((1 : ℝ) / ((r : ℝ) + 2))
    have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hn_pos hdenom_pos) _
    -- Prove log denomR ≤ (r + 3) * log (4 * L) ≤ (1/2) * log n, so M ≥ 2!
    have hr1_le_4L : ((r + 1 : ℕ) : ℝ) ≤ ((4 * L : ℕ) : ℝ) ^ r := by
      -- Since 4*L ≥ 8 and r ≥ 6, r + 1 ≤ 2^r ≤ 8^r ≤ (4*L)^r
      have h1 : r + 1 ≤ 2 ^ r := by
        clear * -
        induction r with
        | zero => simp
        | succ k ih =>
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          rw [pow_succ]; omega
      have h2 : (2 : ℝ) ^ r ≤ ((4 * L : ℕ) : ℝ) ^ r := by
        gcongr; linarith
      exact le_trans (by exact_mod_cast h1) h2
    have hdenom_le : denomR ≤ ((4 * L : ℕ) : ℝ) ^ (2 * r + 1) := by
      dsimp [denomR]
      calc ((4 * L : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((4 * L : ℕ) : ℝ) ^ r
          ≤ ((4 * L : ℕ) : ℝ) * ((4 * L : ℕ) : ℝ) ^ r * ((4 * L : ℕ) : ℝ) ^ r := by gcongr
        _ = ((4 * L : ℕ) : ℝ) ^ (2 * r + 1) := by ring
    have hlog_denom : Real.log denomR ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.log ((4 * L : ℕ) : ℝ) := by
      calc Real.log denomR ≤ Real.log (((4 * L : ℕ) : ℝ) ^ (2 * r + 1)) :=
            Real.log_le_log hdenom_pos hdenom_le
        _ = ((2 * r + 1 : ℕ) : ℝ) * Real.log ((4 * L : ℕ) : ℝ) := by rw [Real.log_pow]
    have hA_sq : A ^ 2 * Real.log ((4 * L : ℕ) : ℝ) = Real.log (n : ℝ) := by
      dsimp [A]
      rw [Real.sq_sqrt (div_nonneg hlogn_pos.le hlog4L_pos.le)]
      field_simp
    have hlog_n_div_denom : Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) / denomR) := by
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hdenom_pos)]
      -- 2*r + 1 ≤ 2*A + 1 ≤ (1/2) * A^2 since A > 6 (A^2 - 4A - 2 = (A-2)^2 - 6 > 10 > 0)
      have h2r1 : ((2 * r + 1 : ℕ) : ℝ) ≤ A ^ 2 / 2 := by
        push_cast
        nlinarith
      have hbd : Real.log denomR ≤ Real.log (n : ℝ) / 2 := by
        calc Real.log denomR ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.log ((4 * L : ℕ) : ℝ) := hlog_denom
          _ ≤ (A ^ 2 / 2) * Real.log ((4 * L : ℕ) : ℝ) := by gcongr
          _ = Real.log (n : ℝ) / 2 := by linarith
      linarith
    have hlogM_ge : Real.log 2 ≤ Real.log M := by
      dsimp [M]
      rw [Real.log_rpow (div_pos hn_pos hdenom_pos)]
      have hlog4L_ge2 : Real.log 2 ≤ Real.log ((4 * L : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h1 : (r : ℝ) + 2 ≤ A ^ 2 / 2 := by nlinarith
      have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      rw [one_div_mul_eq_div, le_div_iff₀ hr2_pos]
      calc Real.log 2 * ((r : ℝ) + 2)
          ≤ Real.log ((4 * L : ℕ) : ℝ) * (A ^ 2 / 2) := by gcongr
        _ = Real.log (n : ℝ) / 2 := by linarith
        _ ≤ Real.log ((n : ℝ) / denomR) := hlog_n_div_denom
    have hM_ge2 : 2 ≤ M := by
      have := Real.exp_le_exp.mpr hlogM_ge
      rwa [Real.exp_log (by norm_num), Real.exp_log hM_pos] at this
    -- Define d := ⌊M⌋₊ ≥ 2
    let d : ℕ := ⌊M⌋₊
    have hd_ge2 : 2 ≤ d := Nat.le_floor hM_ge2
    have hd_ge1 : 1 ≤ d := by omega
    have hd_le_M : (d : ℝ) ≤ M := Nat.floor_le hM_pos.le
    have hM_div2_le_d : M / 2 ≤ (d : ℝ) := by
      have hlt : M < (d : ℝ) + 1 := Nat.lt_floor_add_one M
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      linarith
    -- Verify the exact integer range inequality: 4 * L * ((r + 1) * d^2 * (4*L*d)^r) ≤ n
    have hrange_nat : 4 * L * ((r + 1) * d ^ 2 * (digitBase L d) ^ r) ≤ n := by
      have hreal : ((4 * L * ((r + 1) * d ^ 2 * (digitBase L d) ^ r) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hlhs : ((4 * L * ((r + 1) * d ^ 2 * (digitBase L d) ^ r) : ℕ) : ℝ) =
            denomR * (d : ℝ) ^ (r + 2) := by
          unfold digitBase
          dsimp [denomR]
          push_cast
          ring
        rw [hlhs]
        have hdpow : (d : ℝ) ^ (r + 2) ≤ M ^ (r + 2) := pow_le_pow_left₀ (by positivity) hd_le_M _
        have hMpow : M ^ (r + 2) = (n : ℝ) / denomR := by
          dsimp [M]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hn_pos.le hdenom_pos.le)]
          have hr2 : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
          rw [hr2, one_div_mul_cancel (by positivity), Real.rpow_one]
        calc denomR * (d : ℝ) ^ (r + 2)
            ≤ denomR * M ^ (r + 2) := by gcongr
          _ = denomR * ((n : ℝ) / denomR) := by rw [hMpow]
          _ = (n : ℝ) := mul_div_cancel₀ _ (ne_of_gt hdenom_pos)
      exact_mod_cast hreal
    -- Take T := digitFamily L d r!
    refine ⟨digitFamily L d r, digitFamily_range_bound hL1 hd_ge1 hrange_nat,
      digitFamily_noRel hL1 hd_ge1 r, ?_⟩
    rw [digitFamily_card hL1 hd_ge1 r]
    -- Show: (n / L) * exp(-12 * sqrt(log n * log L)) ≤ d^r
    -- Using d ≥ M / 2 = ((n / denomR) ^ (1 / (r + 2))) / 2, take logs!
    have hcard_pos : (0 : ℝ) < ((d ^ r : ℕ) : ℝ) := by positivity
    have hlhs_pos : (0 : ℝ) < (n : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) / (L : ℝ) := by
      positivity
    rw [← Real.log_le_log_iff hlhs_pos hcard_pos]
    rw [Real.log_div (by positivity) (ne_of_gt hL_pos), Real.log_mul (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp]
    have hlog_dr : (r : ℝ) * Real.log (M / 2) ≤ Real.log ((d ^ r : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hM_div2_le_d) (Nat.cast_nonneg r)
    have hlog_M2 : Real.log (M / 2) = Real.log ((n : ℝ) / denomR) / ((r : ℝ) + 2) - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hM_pos) (by norm_num)]
      dsimp [M]
      rw [Real.log_rpow (div_pos hn_pos hdenom_pos), one_div_mul_eq_div]
    -- Compute lower bound on r * log (M / 2):
    -- r/(r+2) * (log n - log denomR) - r * log 2
    -- = log n - (2/(r+2)) * log n - (r/(r+2)) * log denomR - r * log 2
    -- Bound each loss term via A * log (4*L) ≤ sqrt(3 * log n * log L) ≤ 2 * sqrt(log n * log L)!
    have hS_bound : A * Real.log ((4 * L : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ)) := by
      have h1 : (A * Real.log ((4 * L : ℕ) : ℝ)) ^ 2 = Real.log (n : ℝ) * Real.log ((4 * L : ℕ) : ℝ) := by
        rw [mul_pow]
        have : A ^ 2 * Real.log ((4 * L : ℕ) : ℝ) ^ 2 =
            (A ^ 2 * Real.log ((4 * L : ℕ) : ℝ)) * Real.log ((4 * L : ℕ) : ℝ) := by ring
        rw [this, hA_sq]
      have h2 : Real.log (n : ℝ) * Real.log ((4 * L : ℕ) : ℝ) ≤
          (2 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hlogn_pos.le hlogL_pos.le)]
        nlinarith only [hlog4L_le, hlogn_pos, hlogL_pos]
      have hnn1 : 0 ≤ A * Real.log ((4 * L : ℕ) : ℝ) :=
        mul_nonneg (by linarith only [hA_gt6]) hlog4L_pos.le
      have hnn2 : 0 ≤ 2 * Real.sqrt (Real.log (n : ℝ) * Real.log (L : ℝ)) :=
        mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      nlinarith only [h1, h2, hnn1, hnn2]
    have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have hloss1 : (2 : ℝ) / ((r : ℝ) + 2) * Real.log (n : ℝ) ≤ 2 * A * Real.log ((4 * L : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr2_pos]
      have h2eq : (2 : ℝ) * Real.log (n : ℝ) = 2 * A * (A * Real.log ((4 * L : ℕ) : ℝ)) := by
        nlinarith only [hA_sq]
      have hnn : 0 ≤ 2 * A * Real.log ((4 * L : ℕ) : ℝ) :=
        mul_nonneg (by linarith only [hA_gt6]) hlog4L_pos.le
      nlinarith only [h2eq, hA_lt_r1, hnn]
    have hloss2 : ((r : ℝ) / ((r : ℝ) + 2)) * Real.log denomR ≤ 3 * A * Real.log ((4 * L : ℕ) : ℝ) := by
      have hfrac : (r : ℝ) / ((r : ℝ) + 2) ≤ 1 := (div_le_one hr2_pos).mpr (by linarith only [])
      have h2r1 : ((2 * r + 1 : ℕ) : ℝ) ≤ 3 * A := by push_cast; linarith only [hr_le_A, hA_gt6]
      have hlogd_nn : 0 ≤ Real.log denomR := by
        apply Real.log_nonneg
        dsimp [denomR]
        have h1 : (1 : ℝ) ≤ ((4 * L : ℕ) : ℝ) := by linarith only [h4L_ge8]
        have h2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos r)
        have h3 : (1 : ℝ) ≤ ((4 * L : ℕ) : ℝ) ^ r := one_le_pow₀ h1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
      calc ((r : ℝ) / ((r : ℝ) + 2)) * Real.log denomR
          ≤ 1 * Real.log denomR := mul_le_mul_of_nonneg_right hfrac hlogd_nn
        _ = Real.log denomR := one_mul _
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.log ((4 * L : ℕ) : ℝ) := hlog_denom
        _ ≤ (3 * A) * Real.log ((4 * L : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h2r1 hlog4L_pos.le
    have hloss3 : (r : ℝ) * Real.log 2 ≤ A * Real.log ((4 * L : ℕ) : ℝ) := by
      have hlog2_le : Real.log 2 ≤ Real.log ((4 * L : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by linarith only [h4L_ge8])
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc (r : ℝ) * Real.log 2 ≤ A * Real.log 2 := mul_le_mul_of_nonneg_right hr_le_A hlog2_nn
        _ ≤ A * Real.log ((4 * L : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlog2_le (by linarith only [hA_gt6])
    have halg : (r : ℝ) * Real.log (M / 2) =
        Real.log (n : ℝ) - (2 / ((r : ℝ) + 2)) * Real.log (n : ℝ) -
          ((r : ℝ) / ((r : ℝ) + 2)) * Real.log denomR - (r : ℝ) * Real.log 2 := by
      rw [hlog_M2, Real.log_div (ne_of_gt hn_pos) (ne_of_gt hdenom_pos)]
      have hr2_ne : (r : ℝ) + 2 ≠ 0 := ne_of_gt hr2_pos
      field_simp
      ring
    linarith only [hlog_dr, halg, hloss1, hloss2, hloss3, hS_bound, hlogL_pos]

/-- **Existential Archive-Compatible Wrapper (`HostThickExists` shape):**
    Directly instantiates `C = 12` from `sphereFree_hostThickExists_const_twelve`. -/
theorem sphereFree_hostThickExists :
    ∃ C : ℝ, 0 < C ∧ ∀ n L : ℕ, 2 ≤ L →
      ∃ T : Finset ℕ,
        (∀ s ∈ T, 4 * L * s < n) ∧
        NoRel T L ∧
        (n : ℝ) * Real.exp (-C * Real.sqrt (Real.log n * Real.log L)) / (L : ℝ) ≤ (T.card : ℝ) :=
  ⟨12, by norm_num, sphereFree_hostThickExists_const_twelve⟩

end AlpogeSphereFreeBehrend

#print axioms AlpogeSphereFreeBehrend.balanced_base_unique
#print axioms AlpogeSphereFreeBehrend.digitMap_injective
#print axioms AlpogeSphereFreeBehrend.digitFamily_card
#print axioms AlpogeSphereFreeBehrend.digitFamily_noRel
#print axioms AlpogeSphereFreeBehrend.digitFamily_threeAPFree
#print axioms AlpogeSphereFreeBehrend.digitFamily_max_lt
#print axioms AlpogeSphereFreeBehrend.digitFamily_range_bound
#print axioms AlpogeSphereFreeBehrend.digitFamily_erase_zero
#print axioms AlpogeSphereFreeBehrend.sphereFree_hostThickExists_const_twelve
#print axioms AlpogeSphereFreeBehrend.sphereFree_hostThickExists
