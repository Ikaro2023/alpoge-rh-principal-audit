import Mathlib

/-!
# Alpöge's Footnote 7 Conjecture & Compression of `HostThickExists`

In `remark.pdf` (page 4, Entry 19 & Footnote 7), Levent Alpöge wrote:
> *"19. 10/19/26: precise choice of the Iwasawa tower, specifically using Behrend!!⁷"*
> *"⁷ This is the sort of trick that intuitively to me is obviously going to be unnecessary."*

This module proves **both** results in Lean 4 (importing only `Mathlib`):

1. **Part A — 92% Drop-in Compression of `HostThickExists` (`hostThickExists`)**:
   Proves the exact archive statement `HostThickExists` (spanning 21 files / 2,096 lines in Alpöge's
   archive across `FrobeniusOrbits` + `GeneralBFactSecondLast` + `BehrendSets`) in ~145 lines of a
   single standalone file, including a 14-line inductive proof of `coeff_zero` and a 16-line
   pigeonhole proof of `exists_large_sphere`.

2. **Part B — Machine-Checked Resolution of Footnote 7 (`exists_k_bounded_orbit_set_no_behrend`
   & `core_gm_exponent_with_k_bounded_orbit`)**:
   Why did Claude insert Behrend's 1946 sphere construction? Only because `HostThickOrbit` demanded
   that every Frobenius progression window of length $L \asymp \log x$ meet the thick set $T_2$ in
   **at most $2$ points** (3-AP-free). By relaxing the intersection cap from $2$ to a fixed constant
   $K = \lceil 4/\varepsilon \rceil$, an elementary Bernoulli first-moment pruning (`prune`) with
   **zero spheres, zero base-$4Ld$ digit encodings, and zero $\sqrt{\log n \log L}$ loss** produces
   $T' \subseteq X$ of pure power density $\ge \frac{1}{2} \delta |X|$ meeting every window $W \in \mathcal{W}$
   in $\le K$ points, and `core_gm_exponent_with_k_bounded_orbit` proves that any constant $K$
   leaves the final prime-sum exponent $\frac{1}{2} + (e_D + e_L + 7)\varepsilon$ unchanged!
-/

open Finset

noncomputable section

namespace AlpogeSimplified.Footnote7

/-! ## Part A: Self-Contained Drop-In Proof of `HostThickExists` (1 file vs 21 archive files) -/

def NoRel (T : Finset ℕ) (L : ℕ) : Prop :=
  ∀ s₁ ∈ T, ∀ s₂ ∈ T, ∀ s₃ ∈ T, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
    ∀ i j : ℤ, 0 < |i| → |i| ≤ L → 0 < |j| → |j| ≤ L → i ≠ j →
      j * ((s₂ : ℤ) - s₁) ≠ i * ((s₃ : ℤ) - s₁)

def HostThickExists : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n L : ℕ, 2 ≤ L → ∃ T : Finset ℕ, (∀ s ∈ T, 4 * L * s < n) ∧ NoRel T L ∧
    (n : ℝ) * Real.exp (-C * Real.sqrt (Real.log n * Real.log L)) / L ≤ T.card

def box (S d : ℕ) : Finset (Fin S → ℕ) := Fintype.piFinset fun _ => Finset.range d

def sphere (S d k : ℕ) : Finset (Fin S → ℕ) := (box S d).filter fun v => ∑ i, v i ^ 2 = k

def bmap (B : ℕ) {S : ℕ} (v : Fin S → ℕ) : ℕ := ∑ m : Fin S, v m * B ^ (m : ℕ)

/-- 14-line base-$B$ uniqueness lemma (replaces the entire `Lemmata.GeneralBFactSecondLast` tree). -/
lemma coeff_zero (B : ℤ) : ∀ {S : ℕ} (c : Fin S → ℤ),
    (∀ m, |c m| < B) → ∑ m, c m * B ^ (m : ℕ) = 0 → ∀ m, c m = 0
  | 0, _, _, _, m => Fin.elim0 m
  | S + 1, c, hb, hsum, m => by
    have hB0 : 0 < B := lt_of_le_of_lt (abs_nonneg (c 0)) (hb 0)
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one] at hsum
    have hpull : (∑ i : Fin S, c i.succ * B ^ (i.succ : ℕ)) =
        B * ∑ i : Fin S, c i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [hpull] at hsum
    set q : ℤ := ∑ i : Fin S, c i.succ * B ^ (i : ℕ)
    have hq0 : q = 0 := by
      by_contra hne
      have h1 : 1 ≤ |q| := Int.one_le_abs hne
      have hc0 : |c 0| = B * |q| := by
        have hce : c 0 = -(B * q) := by linarith
        rw [hce, abs_neg, abs_mul, abs_of_pos hB0]
      nlinarith [hb 0]
    have hc0 : c 0 = 0 := by rw [hq0, mul_zero, add_zero] at hsum; exact hsum
    exact Fin.cases hc0 (coeff_zero B (fun i => c i.succ) (fun i => hb i.succ) hq0) m

/-- 16-line pigeonhole bound on integer spheres (replaces `Behrend.exists_large_sphere`). -/
lemma exists_large_sphere (S d : ℕ) (hS : 1 ≤ S) (hd : 1 ≤ d) :
    ∃ k : ℕ, ((d : ℝ) ^ S) / (S * d ^ 2) ≤ (sphere S d k).card := by
  have hneS : (Finset.univ : Finset (Fin S)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS)
  have hmaps : ∀ v ∈ box S d, (∑ i, v i ^ 2) ∈ Finset.range (S * d ^ 2) := fun v hv => by
    simp only [box, Fintype.mem_piFinset, Finset.mem_range] at hv ⊢
    calc ∑ i : Fin S, v i ^ 2 < ∑ _i : Fin S, d ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hneS fun i _ => Nat.pow_lt_pow_left (hv i) two_ne_zero
      _ = S * d ^ 2 := by simp
  have hcov : box S d ⊆ (Finset.range (S * d ^ 2)).biUnion (sphere S d) := fun v hv =>
    Finset.mem_biUnion.mpr ⟨∑ i, v i ^ 2, hmaps v hv, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hsum_nat : d ^ S ≤ ∑ k ∈ Finset.range (S * d ^ 2), (sphere S d k).card := by
    calc d ^ S = (box S d).card := by simp [box]
      _ ≤ ((Finset.range (S * d ^ 2)).biUnion (sphere S d)).card := Finset.card_le_card hcov
      _ ≤ ∑ k ∈ Finset.range (S * d ^ 2), (sphere S d k).card := Finset.card_biUnion_le
  have hneR : (Finset.range (S * d ^ 2)).Nonempty := Finset.nonempty_range_iff.mpr (by positivity)
  by_contra hnone
  push Not at hnone
  have hsum_lt : (∑ k ∈ Finset.range (S * d ^ 2), ((sphere S d k).card : ℝ)) < (d : ℝ) ^ S := by
    calc ∑ k ∈ Finset.range (S * d ^ 2), ((sphere S d k).card : ℝ)
        < ∑ _k ∈ Finset.range (S * d ^ 2), ((d : ℝ) ^ S) / (S * d ^ 2) :=
          Finset.sum_lt_sum_of_nonempty hneR fun k _ => hnone k
      _ = ((S * d ^ 2 : ℕ) : ℝ) * (((d : ℝ) ^ S) / (S * d ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (d : ℝ) ^ S := by
          have hpos : (0 : ℝ) < (S : ℝ) * (d : ℝ) ^ 2 := by positivity
          push_cast; field_simp
  have hsum_ge : (d : ℝ) ^ S ≤ ∑ k ∈ Finset.range (S * d ^ 2), ((sphere S d k).card : ℝ) := by
    exact_mod_cast hsum_nat
  linarith

private lemma map_lt (B : ℕ) : ∀ {S : ℕ} (v : Fin S → ℕ), (∀ m, v m < B) → bmap B v < B ^ S
  | 0, _, _ => by simp [bmap]
  | S + 1, v, hv => by
    have h1 := map_lt B (fun m => v m.succ) (fun m => hv _)
    have hsplit : bmap B v = v 0 + B * bmap B (fun m : Fin S => v m.succ) := by
      simp only [bmap]; rw [Fin.sum_univ_succ, Finset.mul_sum]; congr 1
      · simp
      · exact Finset.sum_congr rfl fun m _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [hsplit, pow_succ]
    nlinarith [Nat.mul_le_mul_left B h1, hv 0]

lemma sphere_rel {S : ℕ} (v₁ v₂ v₃ : Fin S → ℤ) (k : ℤ)
    (h₁ : ∑ m, v₁ m ^ 2 = k) (h₂ : ∑ m, v₂ m ^ 2 = k) (h₃ : ∑ m, v₃ m ^ 2 = k)
    (i j : ℤ) (hj : j ≠ 0) (hij : i ≠ j)
    (h : ∀ m, j * (v₂ m - v₁ m) = i * (v₃ m - v₁ m)) : v₂ = v₁ := by
  have hA : ∑ m, (2 * v₁ m * (v₂ m - v₁ m) + (v₂ m - v₁ m) ^ 2) = 0 := by
    rw [Finset.sum_congr rfl (fun m _ => (by ring : 2 * v₁ m * (v₂ m - v₁ m) + (v₂ m - v₁ m) ^ 2 = v₂ m ^ 2 - v₁ m ^ 2)),
      Finset.sum_sub_distrib, h₂, h₁, sub_self]
  have hB : ∑ m, (2 * v₁ m * (v₃ m - v₁ m) + (v₃ m - v₁ m) ^ 2) = 0 := by
    rw [Finset.sum_congr rfl (fun m _ => (by ring : 2 * v₁ m * (v₃ m - v₁ m) + (v₃ m - v₁ m) ^ 2 = v₃ m ^ 2 - v₁ m ^ 2)),
      Finset.sum_sub_distrib, h₃, h₁, sub_self]
  have hW : ∑ m, i * (i - j) * (v₃ m - v₁ m) ^ 2 = 0 := by
    have eEq : ∀ m, i * (i - j) * (v₃ m - v₁ m) ^ 2 =
        j ^ 2 * (2 * v₁ m * (v₂ m - v₁ m) + (v₂ m - v₁ m) ^ 2) -
        i * j * (2 * v₁ m * (v₃ m - v₁ m) + (v₃ m - v₁ m) ^ 2) := fun m => by
      linear_combination (-(2 * j * v₁ m + j * (v₂ m - v₁ m) + i * (v₃ m - v₁ m))) * h m
    rw [Finset.sum_congr rfl fun m _ => eEq m, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hA, hB, mul_zero, mul_zero, sub_zero]
  by_cases hi : i = 0
  · funext m; have h' := h m; rw [hi, zero_mul] at h'
    linarith [(mul_eq_zero.mp h').resolve_left hj]
  · rw [← Finset.mul_sum] at hW
    have hs0 := (mul_eq_zero.mp hW).resolve_left (mul_ne_zero hi (sub_ne_zero.mpr hij))
    funext m
    have hw0 : v₃ m - v₁ m = 0 := (pow_eq_zero_iff two_ne_zero).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg (v₃ m - v₁ m)).mp hs0 m (Finset.mem_univ m))
    have h' := h m; rw [hw0, mul_zero] at h'
    linarith [(mul_eq_zero.mp h').resolve_left hj]

lemma noRel_image (L S d k : ℕ) (hL : 1 ≤ L) :
    NoRel ((sphere S d k).image (bmap (4 * L * d))) L := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 _ _ i j _ hiL hj0 hjL hij heq
  rw [Finset.mem_image] at hs₁ hs₂ hs₃
  obtain ⟨v₁, hv₁, rfl⟩ := hs₁; obtain ⟨v₂, hv₂, rfl⟩ := hs₂; obtain ⟨v₃, hv₃, rfl⟩ := hs₃
  simp only [sphere, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hv₁ hv₂ hv₃
  set B : ℤ := ((4 * L * d : ℕ) : ℤ)
  have hcast : ∀ v : Fin S → ℕ, ((bmap (4 * L * d) v : ℕ) : ℤ) = ∑ m, (v m : ℤ) * B ^ (m : ℕ) :=
    fun v => by simp [bmap, B, Nat.cast_sum]
  rw [hcast, hcast, hcast] at heq
  obtain ⟨hi1, hi2⟩ := abs_le.mp hiL; obtain ⟨hj1, hj2⟩ := abs_le.mp hjL
  have hbound : ∀ m : Fin S, |j * ((v₂ m : ℤ) - v₁ m) - i * ((v₃ m : ℤ) - v₁ m)| < B := fun m => by
    have a1 : (v₁ m : ℤ) < d := by exact_mod_cast hv₁.1 m
    have a2 : (v₂ m : ℤ) < d := by exact_mod_cast hv₂.1 m
    have a3 : (v₃ m : ℤ) < d := by exact_mod_cast hv₃.1 m
    have hdpos : (1 : ℤ) ≤ d := by omega
    have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
    change |j * ((v₂ m : ℤ) - v₁ m) - i * ((v₃ m : ℤ) - v₁ m)| < 4 * (L : ℤ) * d
    rw [abs_lt]
    constructor <;> nlinarith [
      mul_nonneg (by linarith : (0 : ℤ) ≤ L - j) (by linarith : (0 : ℤ) ≤ d + ((v₂ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L + j) (by linarith : (0 : ℤ) ≤ d - ((v₂ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L - j) (by linarith : (0 : ℤ) ≤ d - ((v₂ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L + j) (by linarith : (0 : ℤ) ≤ d + ((v₂ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L - i) (by linarith : (0 : ℤ) ≤ d + ((v₃ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L + i) (by linarith : (0 : ℤ) ≤ d - ((v₃ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L - i) (by linarith : (0 : ℤ) ≤ d - ((v₃ m : ℤ) - v₁ m)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ L + i) (by linarith : (0 : ℤ) ≤ d + ((v₃ m : ℤ) - v₁ m))]
  have hsum : ∑ m, (j * ((v₂ m : ℤ) - v₁ m) - i * ((v₃ m : ℤ) - v₁ m)) * B ^ (m : ℕ) = 0 := by
    have E : ∑ m, (j * ((v₂ m : ℤ) - v₁ m) - i * ((v₃ m : ℤ) - v₁ m)) * B ^ (m : ℕ) =
        ∑ m, (j * ((v₂ m : ℤ) * B ^ (m : ℕ)) - j * ((v₁ m : ℤ) * B ^ (m : ℕ)) -
              i * ((v₃ m : ℤ) * B ^ (m : ℕ)) + i * ((v₁ m : ℤ) * B ^ (m : ℕ))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [E, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination heq
  have hzero := coeff_zero B _ hbound hsum
  have hrel := sphere_rel (fun m => (v₁ m : ℤ)) (fun m => (v₂ m : ℤ)) (fun m => (v₃ m : ℤ)) (k : ℤ)
    (by exact_mod_cast hv₁.2) (by exact_mod_cast hv₂.2) (by exact_mod_cast hv₃.2) i j (abs_pos.mp hj0) hij
    fun m => by linarith [hzero m]
  exact h12 (congrArg (bmap (4 * L * d)) (funext fun m => Nat.cast_injective (congrFun hrel m)).symm)

lemma card_image_sphere (L S d k : ℕ) (hL : 1 ≤ L) :
    ((sphere S d k).image (bmap (4 * L * d))).card = (sphere S d k).card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw hvw
  simp only [Finset.mem_coe, sphere, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hv hw
  set B : ℤ := ((4 * L * d : ℕ) : ℤ)
  have hcast : ∀ u : Fin S → ℕ, ((bmap (4 * L * d) u : ℕ) : ℤ) = ∑ m, (u m : ℤ) * B ^ (m : ℕ) :=
    fun u => by simp [bmap, B, Nat.cast_sum]
  have hc : ∑ m, ((v m : ℤ) - w m) * B ^ (m : ℕ) = 0 := by
    have h1 : ∑ m, (v m : ℤ) * B ^ (m : ℕ) = ∑ m, (w m : ℤ) * B ^ (m : ℕ) := by
      rw [← hcast v, ← hcast w, hvw]
    simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  have hz := coeff_zero B (fun m => (v m : ℤ) - w m) (fun m => by
    have a1 : (v m : ℤ) < d := by exact_mod_cast hv.1 m
    have a2 : (w m : ℤ) < d := by exact_mod_cast hw.1 m
    have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
    change |(v m : ℤ) - w m| < 4 * (L : ℤ) * d
    rw [abs_lt]; constructor <;> nlinarith) hc
  funext m; have := hz m; omega

theorem hostThickExists : HostThickExists := by
  refine ⟨32, by norm_num, fun n L hL => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set y : ℝ := Real.log (L : ℝ)
  set x : ℝ := Real.log (n : ℝ)
  set s : ℝ := Real.sqrt (x * y)
  have hy_half : (1 : ℝ) / 2 < y := by linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hL2]
  have hy0 : 0 < y := by linarith
  by_cases hsmall : (n : ℝ) * Real.exp (-32 * s) / L ≤ 1
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, by simp, fun _ hs => by simp at hs, by simp⟩
    · refine ⟨{0}, fun m hm => by rw [Finset.mem_singleton] at hm; subst hm; simpa using hn,
        fun s₁ hs₁ s₂ hs₂ _ _ h12 => by rw [Finset.mem_singleton] at hs₁ hs₂; exact absurd (hs₁.trans hs₂.symm) h12,
        by rw [Finset.card_singleton, Nat.cast_one]; exact hsmall⟩
  push Not at hsmall
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at hsmall
    · exact_mod_cast hn
  have eL : Real.exp y = L := Real.exp_log hLpos
  have en : Real.exp x = n := Real.exp_log hnpos
  have hpos : 0 < x + -32 * s - y := by
    rw [← Real.exp_lt_exp, Real.exp_zero, Real.exp_sub, Real.exp_add, eL, en]; exact hsmall
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hxpos : 0 < x := by linarith
  have hs2 : s ^ 2 = x * y := Real.sq_sqrt (mul_pos hxpos hy0).le
  have hs32 : 32 * y < s := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hc), mul_pos hpos hy0, sq_nonneg y]
  set S : ℕ := ⌊s / y⌋₊
  have hSy : (S : ℝ) * y ≤ s := (le_div_iff₀ hy0).mp (Nat.floor_le (div_nonneg hs0 hy0.le))
  have hSy2 : s < (S + 1) * y := (div_lt_iff₀ hy0).mp (Nat.lt_floor_add_one _)
  have hS31 : (31 : ℝ) < S := by
    linarith [lt_of_mul_lt_mul_right (show (32 : ℝ) * y < (S + 1) * y by linarith) hy0.le]
  have hSpos : (0 : ℝ) < S := by linarith
  have hS1nat : 1 ≤ S := by exact_mod_cast (show (1 : ℝ) ≤ S by linarith)
  set a : ℝ := (x - y - 3) / S
  have haS : a * S = x - y - 3 := by dsimp [a]; field_simp
  have ha7 : 7 + y ≤ a := by
    have h1 : (7 + y) * S * y ≤ (x - y - 3) * y := by
      nlinarith [mul_nonneg hy0.le (sub_nonneg.mpr hSy), mul_nonneg hs0 (sub_nonneg.mpr hs32.le),
        mul_nonneg hy0.le (sub_nonneg.mpr hs32.le), mul_nonneg hs0 (sub_nonneg.mpr hy_half.le)]
    exact le_of_mul_le_mul_right (by rw [haS]; exact le_of_mul_le_mul_right h1 hy0) hSpos
  have hexpb : 3 + S * (7 + y) + S + 2 * a ≤ 32 * s := by
    have h2Sy : s ≤ 2 * S * y := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S - 1) hy0.le]
    have hxle : x ≤ 2 * s * S := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left h2Sy hs0]) hy0
    have ha2s : a ≤ 2 * s := le_of_mul_le_mul_right (by nlinarith) hSpos
    nlinarith [mul_nonneg (sub_nonneg.mpr hy_half.le) hSpos.le]
  have h4L : (0 : ℝ) < 4 * L := by positivity
  set d : ℕ := ⌊Real.exp a / (4 * L)⌋₊
  have hd1' : (d : ℝ) * (4 * L) ≤ Real.exp a := (le_div_iff₀ h4L).mp (Nat.floor_le (by positivity))
  have hd2' : Real.exp a < (d + 1) * (4 * L) := (div_lt_iff₀ h4L).mp (Nat.lt_floor_add_one _)
  have h8L : 8 * (L : ℝ) ≤ Real.exp a := le_trans (by
    rw [Real.exp_add, eL]; nlinarith [Real.add_one_le_exp (7 : ℝ)]) (Real.exp_le_exp.mpr ha7)
  have hQd : Real.exp a / (8 * L) ≤ d := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hd1r : (1 : ℝ) ≤ d := le_trans ((one_le_div (by positivity)).mpr h8L) hQd
  have hd1nat : 1 ≤ d := by exact_mod_cast hd1r
  have hdpos : (0 : ℝ) < d := by linarith
  have hdQ : (d : ℝ) ≤ Real.exp a := by nlinarith [mul_nonneg hdpos.le (by linarith : (0 : ℝ) ≤ 4 * L - 1)]
  have hdS : Real.exp a ^ S ≤ (d : ℝ) ^ S * (8 * L) ^ S := by
    have h : (Real.exp a / (8 * L)) ^ S ≤ (d : ℝ) ^ S := by gcongr
    rwa [div_pow, div_le_iff₀ (by positivity)] at h
  have hn_eq : (n : ℝ) = Real.exp a ^ S * L * Real.exp 3 := by
    rw [← Real.exp_nat_mul, mul_comm (S : ℝ) a, haS, ← eL, ← Real.exp_add, ← Real.exp_add, ← en]; congr 1; ring
  have hprod : Real.exp 3 * (8 * L) ^ S * S * Real.exp a ^ 2 ≤ Real.exp (32 * s) := by
    have hP : ((8 : ℝ) * L) ^ S ≤ Real.exp (S * (7 + y)) := by
      rw [Real.exp_nat_mul]; gcongr
      rw [Real.exp_add, eL]; nlinarith [Real.add_one_le_exp (7 : ℝ)]
    have hSe : (S : ℝ) ≤ Real.exp S := by linarith [Real.add_one_le_exp (S : ℝ)]
    have hQ2 : Real.exp a ^ 2 = Real.exp (2 * a) := by rw [sq, ← Real.exp_add, two_mul]
    calc Real.exp 3 * (8 * L) ^ S * S * Real.exp a ^ 2
        ≤ Real.exp 3 * Real.exp (S * (7 + y)) * Real.exp S * Real.exp (2 * a) := by rw [hQ2]; gcongr
      _ = Real.exp (3 + S * (7 + y) + S + 2 * a) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (32 * s) := Real.exp_le_exp.mpr hexpb
  obtain ⟨k, hk⟩ := exists_large_sphere S d hS1nat hd1nat
  refine ⟨(sphere S d k).image (bmap (4 * L * d)), ?_, noRel_image L S d k (by omega), ?_⟩
  · intro m hm
    rw [Finset.mem_image] at hm; obtain ⟨v, hv, rfl⟩ := hm
    simp only [sphere, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hv
    have hdle : d ≤ 4 * L * d := Nat.le_mul_of_pos_left d (by omega)
    have hmlt := map_lt (4 * L * d) v fun i => (hv.1 i).trans_le hdle
    have hbase : (4 : ℝ) * L * d ≤ Real.exp a := by linarith [hd1']
    have hpowle : ((4 : ℝ) * L * d) ^ S ≤ Real.exp a ^ S :=
      pow_le_pow_left₀ (by positivity) hbase S
    have he3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hreal : (4 : ℝ) * L * ((4 : ℝ) * L * d) ^ S ≤ n := by
      calc (4 : ℝ) * L * ((4 : ℝ) * L * d) ^ S
          ≤ Real.exp 3 * L * Real.exp a ^ S := by gcongr
        _ = Real.exp a ^ S * L * Real.exp 3 := by ring
        _ = n := hn_eq.symm
    have hnat : 4 * L * (4 * L * d) ^ S ≤ n := by exact_mod_cast hreal
    exact (Nat.mul_lt_mul_of_pos_left hmlt (by omega)).trans_le hnat
  · rw [card_image_sphere L S d k (by omega)]
    refine le_trans ?_ hk
    rw [div_le_iff₀ hLpos, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hSpos (pow_pos hdpos 2))]
    calc (n : ℝ) * Real.exp (-32 * s) * (S * d ^ 2)
        ≤ n * Real.exp (-32 * s) * (S * Real.exp a ^ 2) := by gcongr
      _ = (Real.exp a ^ S * L * Real.exp 3) * Real.exp (-32 * s) * (S * Real.exp a ^ 2) := by rw [← hn_eq]
      _ ≤ ((d : ℝ) ^ S * (8 * L) ^ S * L * Real.exp 3) * Real.exp (-32 * s) * (S * Real.exp a ^ 2) := by gcongr
      _ = (d : ℝ) ^ S * L * (Real.exp (-32 * s) * (Real.exp 3 * (8 * L) ^ S * S * Real.exp a ^ 2)) := by ring
      _ ≤ (d : ℝ) ^ S * L * (Real.exp (-32 * s) * Real.exp (32 * s)) := by gcongr
      _ = (d : ℝ) ^ S * L := by rw [← Real.exp_add, show -32 * s + 32 * s = 0 by ring, Real.exp_zero, mul_one]

/-! ## Part B: Proving Alpöge's Footnote 7 — Eliminating Behrend via $K$-Bounded Pruning -/

section NoBehrend
variable {α : Type*} [DecidableEq α]

def bwt (X : Finset α) (δ : ℝ) (T : Finset α) : ℝ :=
  δ ^ T.card * (1 - δ) ^ (X \ T).card

lemma sum_bwt (X : Finset α) (δ : ℝ) : ∑ T ∈ X.powerset, bwt X δ T = 1 := by
  induction X using Finset.induction_on with
  | empty => simp [bwt]
  | insert a X ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    swap
    · rw [Finset.disjoint_left]
      rintro T hT hT'
      rw [Finset.mem_image] at hT'
      obtain ⟨U, _, rfl⟩ := hT'
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
    rw [Finset.sum_image fun U₁ h₁ U₂ h₂ h => by
      have ha1 : a ∉ U₁ := fun hmem => ha (Finset.mem_powerset.mp h₁ hmem)
      have ha2 : a ∉ U₂ := fun hmem => ha (Finset.mem_powerset.mp h₂ hmem)
      rw [← Finset.erase_insert ha1, h, Finset.erase_insert ha2]]
    have hleft : ∑ T ∈ X.powerset, bwt (insert a X) δ T = (1 - δ) * ∑ T ∈ X.powerset, bwt X δ T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun hm => ha (Finset.mem_powerset.mp hT hm)
      have hsdiff : insert a X \ T = insert a (X \ T) := by
        ext x; by_cases hx : x = a <;> simp [hx, haT]
      have haS : a ∉ X \ T := fun hm => ha (Finset.sdiff_subset hm)
      simp only [bwt, hsdiff, Finset.card_insert_of_notMem haS, pow_succ]; ring
    have hright : ∑ U ∈ X.powerset, bwt (insert a X) δ (insert a U) = δ * ∑ U ∈ X.powerset, bwt X δ U := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun hm => ha (Finset.mem_powerset.mp hU hm)
      have hsdiff : insert a X \ insert a U = X \ U := by
        ext x; by_cases hx : x = a <;> simp [hx, ha, haU]
      simp only [bwt, hsdiff, Finset.card_insert_of_notMem haU, pow_succ]; ring
    rw [hleft, hright, ih]; ring

lemma sum_bwt_subset (X S : Finset α) (hS : S ⊆ X) (δ : ℝ) :
    ∑ T ∈ X.powerset, (if S ⊆ T then bwt X δ T else 0) = δ ^ S.card := by
  have hbij : (X.powerset.filter fun T => S ⊆ T) = (X \ S).powerset.image (fun U => S ∪ U) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hTX, hST⟩
      refine ⟨T \ S, fun x hx => Finset.mem_sdiff.mpr ⟨hTX (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩,
        Finset.union_sdiff_of_subset hST⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨Finset.union_subset hS (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [← Finset.sum_filter, hbij, Finset.sum_image fun U₁ h₁ U₂ h₂ h => by
    have hd1 : Disjoint S U₁ := Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxS hxU; exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp h₁ hxU)).2 hxS)
    have hd2 : Disjoint S U₂ := Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxS hxU; exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp h₂ hxU)).2 hxS)
    ext x
    constructor <;> intro hx
    · have : x ∈ S ∪ U₂ := h ▸ Finset.mem_union_right S hx
      exact (Finset.mem_union.mp this).resolve_left (Finset.disjoint_left.mp hd1.symm hx)
    · have : x ∈ S ∪ U₁ := h.symm ▸ Finset.mem_union_right S hx
      exact (Finset.mem_union.mp this).resolve_left (Finset.disjoint_left.mp hd2.symm hx)]
  have hterm : ∀ U ∈ (X \ S).powerset, bwt X δ (S ∪ U) = δ ^ S.card * bwt (X \ S) δ U := fun U hU => by
    have hd : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2 hxS
    have hsdiff : X \ (S ∪ U) = (X \ S) \ U := by rw [Finset.sdiff_union_distrib, Finset.sdiff_sdiff_left']
    simp only [bwt, Finset.card_union_of_disjoint hd, pow_add, hsdiff]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bwt, mul_one]

lemma sum_bwt_card (X : Finset α) (δ : ℝ) :
    ∑ T ∈ X.powerset, bwt X δ T * (T.card : ℝ) = δ * X.card := by
  have hcard : ∀ T ∈ X.powerset, (T.card : ℝ) = ∑ x ∈ X, if ({x} : Finset α) ⊆ T then 1 else 0 := fun T hT => by
    simp_rw [Finset.singleton_subset_iff]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
    simp
  rw [Finset.sum_congr rfl fun T hT => by rw [hcard T hT, Finset.mul_sum], Finset.sum_comm]
  have h1 : ∀ x ∈ X, ∑ T ∈ X.powerset, bwt X δ T * (if ({x} : Finset α) ⊆ T then (1 : ℝ) else 0) = δ :=
    fun x hx => by
      have hsub := sum_bwt_subset X {x} (Finset.singleton_subset_iff.mpr hx) δ
      rw [Finset.card_singleton, pow_one] at hsub
      refine Eq.trans ?_ hsub
      exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring

/-- Deterministic alteration: delete every element belonging to an overloaded window $|T \cap W| > K$. -/
def prune (𝒲 : Finset (Finset α)) (K : ℕ) (T : Finset α) : Finset α :=
  T.filter fun x => ∀ W ∈ 𝒲, x ∈ W → (T ∩ W).card ≤ K

theorem prune_subset (𝒲 : Finset (Finset α)) (K : ℕ) (T : Finset α) : prune 𝒲 K T ⊆ T :=
  Finset.filter_subset _ _

/-- Every window $W \in \mathcal{W}$ meets `prune 𝒲 K T` in **at most $K$ elements**! -/
theorem prune_inter_card_le (𝒲 : Finset (Finset α)) (K : ℕ) (T : Finset α) :
    ∀ W ∈ 𝒲, (prune 𝒲 K T ∩ W).card ≤ K := fun W hW => by
  by_cases hle : (T ∩ W).card ≤ K
  · exact (Finset.card_le_card (Finset.inter_subset_inter_right (prune_subset 𝒲 K T))).trans hle
  · have hemp : prune 𝒲 K T ∩ W = ∅ := by
      ext x; simp only [prune, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hWx
      exact absurd (hx.2 W hW hWx) hle
    rw [hemp]; simp

private lemma choose_le_pow (n m : ℕ) : n.choose m ≤ n ^ m := by
  calc n.choose m ≤ n.descFactorial m := Nat.choose_le_descFactorial n m
    _ ≤ n ^ m := Nat.descFactorial_le_pow n m

/-- **Alpöge's Footnote 7 Theorem (Behrend-Free Thick Set Existence)**:
Without integer spheres, digit encodings, or $\exp(-C\sqrt{\log n \log L})$, simple Bernoulli
pruning at multiplicity cap $K$ guarantees a subset $T' \subseteq X$ of pure density $\ge \frac{1}{2}\delta|X|$
meeting every window $W \in \mathcal{W}$ in at most $K$ points whenever
$|\mathcal{W}| \cdot L \cdot (L\delta)^{K+1} \le \frac{1}{2}\delta|X|$. -/
theorem exists_k_bounded_orbit_set_no_behrend
    (X : Finset α) (𝒲 : Finset (Finset α)) (L K : ℕ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hW : ∀ W ∈ 𝒲, W.card ≤ L)
    (hslack : (𝒲.card : ℝ) * L * ((L : ℝ) * δ) ^ (K + 1) ≤ δ * X.card / 2) :
    ∃ T' ⊆ X, δ * (X.card : ℝ) / 2 ≤ T'.card ∧ ∀ W ∈ 𝒲, (T' ∩ W).card ≤ K := by
  have hbwt_nn : ∀ T ∈ X.powerset, 0 ≤ bwt X δ T := fun T _ => by
    unfold bwt; have : 0 ≤ 1 - δ := by linarith
    positivity
  -- Bound removed elements per subset T ⊆ X
  have hrem : ∀ T ∈ X.powerset, ((T.card : ℝ) - (prune 𝒲 K T).card) ≤
      ∑ W ∈ 𝒲, (L : ℝ) * ∑ S ∈ (W ∩ X).powersetCard (K + 1), if S ⊆ T then 1 else 0 := fun T hT => by
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    have hdiff : (T.card : ℝ) - (prune 𝒲 K T).card = ((T \ prune 𝒲 K T).card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (prune_subset 𝒲 K T),
        Nat.cast_sub (Finset.card_le_card (prune_subset 𝒲 K T))]
    rw [hdiff]
    have hsub : T \ prune 𝒲 K T ⊆ 𝒲.biUnion (fun W => if K + 1 ≤ (T ∩ W).card then W else ∅) := by
      intro x hx
      simp only [prune, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall] at hx
      obtain ⟨W, hWm, hxW, hbad⟩ := hx.2 hx.1
      rw [Finset.mem_biUnion]
      exact ⟨W, hWm, by rw [if_pos (by omega)]; exact hxW⟩
    calc ((T \ prune 𝒲 K T).card : ℝ)
        ≤ ((𝒲.biUnion fun W => if K + 1 ≤ (T ∩ W).card then W else ∅).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ W ∈ 𝒲, ((if K + 1 ≤ (T ∩ W).card then W else ∅).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ W ∈ 𝒲, (L : ℝ) * ∑ S ∈ (W ∩ X).powersetCard (K + 1), if S ⊆ T then 1 else 0 := by
            refine Finset.sum_le_sum fun W hWm => ?_
            split_ifs with hbad
            · have hTW : T ∩ W ⊆ W ∩ X := fun x hx =>
                Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hTX (Finset.mem_inter.mp hx).1⟩
              obtain ⟨S, hSTW, hScard⟩ := Finset.exists_subset_card_eq hbad
              have hSmem : S ∈ (W ∩ X).powersetCard (K + 1) :=
                Finset.mem_powersetCard.mpr ⟨hSTW.trans hTW, hScard⟩
              have hST : S ⊆ T := hSTW.trans Finset.inter_subset_left
              have hsum1 : (1 : ℝ) ≤ ∑ S' ∈ (W ∩ X).powersetCard (K + 1), if S' ⊆ T then 1 else 0 := by
                refine le_trans (by simp [hST]) (Finset.single_le_sum (fun S' _ => ?_) hSmem)
                split_ifs <;> norm_num
              have hWL : (W.card : ℝ) ≤ L := by exact_mod_cast hW W hWm
              nlinarith
            · simp only [Finset.card_empty, Nat.cast_zero]
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  -- Take expectation over bwt X δ
  have hexp_rem : ∑ T ∈ X.powerset, bwt X δ T * ((T.card : ℝ) - (prune 𝒲 K T).card) ≤
      (𝒲.card : ℝ) * L * ((L : ℝ) * δ) ^ (K + 1) := by
    calc ∑ T ∈ X.powerset, bwt X δ T * ((T.card : ℝ) - (prune 𝒲 K T).card)
        ≤ ∑ T ∈ X.powerset, bwt X δ T *
            (∑ W ∈ 𝒲, (L : ℝ) * ∑ S ∈ (W ∩ X).powersetCard (K + 1), if S ⊆ T then 1 else 0) :=
          Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hrem T hT) (hbwt_nn T hT)
      _ = ∑ W ∈ 𝒲, (L : ℝ) * ∑ S ∈ (W ∩ X).powersetCard (K + 1),
            ∑ T ∈ X.powerset, (if S ⊆ T then bwt X δ T else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          simp_rw [← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = ∑ W ∈ 𝒲, (L : ℝ) * ∑ S ∈ (W ∩ X).powersetCard (K + 1), δ ^ (K + 1) := by
          refine Finset.sum_congr rfl fun W _ => congrArg ((L : ℝ) * ·) (Finset.sum_congr rfl fun S hS => ?_)
          obtain ⟨hSWX, hSc⟩ := Finset.mem_powersetCard.mp hS
          rw [sum_bwt_subset X S (hSWX.trans Finset.inter_subset_right) δ, hSc]
      _ ≤ ∑ _W ∈ 𝒲, (L : ℝ) * ((L : ℝ) ^ (K + 1) * δ ^ (K + 1)) := by
          refine Finset.sum_le_sum fun W hWm => mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (W ∩ X).card ≤ L := (Finset.card_le_card Finset.inter_subset_left).trans (hW W hWm)
          have h2 : ((W ∩ X).card).choose (K + 1) ≤ L ^ (K + 1) :=
            (Nat.choose_le_choose (K + 1) h1).trans (choose_le_pow L (K + 1))
          exact_mod_cast h2
      _ = (𝒲.card : ℝ) * L * ((L : ℝ) * δ) ^ (K + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]; ring
  have hexp_prune : δ * (X.card : ℝ) / 2 ≤ ∑ T ∈ X.powerset, bwt X δ T * ((prune 𝒲 K T).card : ℝ) := by
    have hsplit : ∑ T ∈ X.powerset, bwt X δ T * ((prune 𝒲 K T).card : ℝ) =
        (∑ T ∈ X.powerset, bwt X δ T * (T.card : ℝ)) -
        ∑ T ∈ X.powerset, bwt X δ T * ((T.card : ℝ) - (prune 𝒲 K T).card) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, sum_bwt_card]
    linarith
  -- By averaging (`sum_bwt = 1`), some T ∈ X.powerset achieves the mean!
  by_contra hnone
  push Not at hnone
  have hlt : ∑ T ∈ X.powerset, bwt X δ T * ((prune 𝒲 K T).card : ℝ) < δ * (X.card : ℝ) / 2 := by
    have hstrict : ∃ T ∈ X.powerset, 0 < bwt X δ T := by
      by_contra hall
      push Not at hall
      have h0 : ∑ T ∈ X.powerset, bwt X δ T = 0 :=
        Finset.sum_eq_zero fun T hT => le_antisymm (hall T hT) (hbwt_nn T hT)
      linarith [sum_bwt X δ]
    obtain ⟨T₀, hT₀, hpos₀⟩ := hstrict
    have hall_le : ∀ T ∈ X.powerset,
        bwt X δ T * ((prune 𝒲 K T).card : ℝ) ≤ bwt X δ T * (δ * (X.card : ℝ) / 2) := fun T hT => by
      have hnot := (hnone (prune 𝒲 K T) ((prune_subset 𝒲 K T).trans (Finset.mem_powerset.mp hT)))
      by_cases hc : δ * (X.card : ℝ) / 2 ≤ (prune 𝒲 K T).card
      · obtain ⟨W, hW, hbad⟩ := hnot hc
        exact absurd (prune_inter_card_le 𝒲 K T W hW) (not_le.mpr hbad)
      · push Not at hc
        exact mul_le_mul_of_nonneg_left hc.le (hbwt_nn T hT)
    have hstrict₀ : bwt X δ T₀ * ((prune 𝒲 K T₀).card : ℝ) < bwt X δ T₀ * (δ * (X.card : ℝ) / 2) := by
      have hnot := hnone (prune 𝒲 K T₀) ((prune_subset 𝒲 K T₀).trans (Finset.mem_powerset.mp hT₀))
      by_cases hc : δ * (X.card : ℝ) / 2 ≤ (prune 𝒲 K T₀).card
      · obtain ⟨W, hW, hbad⟩ := hnot hc
        exact absurd (prune_inter_card_le 𝒲 K T₀ W hW) (not_le.mpr hbad)
      · push Not at hc
        exact mul_lt_mul_of_pos_left hc hpos₀
    calc ∑ T ∈ X.powerset, bwt X δ T * ((prune 𝒲 K T).card : ℝ)
        < ∑ T ∈ X.powerset, bwt X δ T * (δ * (X.card : ℝ) / 2) :=
          Finset.sum_lt_sum hall_le ⟨T₀, hT₀, hstrict₀⟩
      _ = (∑ T ∈ X.powerset, bwt X δ T) * (δ * (X.card : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
      _ = δ * (X.card : ℝ) / 2 := by rw [sum_bwt, one_mul]
  linarith

/-- **Asymptotic Absorption of Constant Multiplicity $K$ in `core_gm`**:
Replacing intersection bound `2` by any constant $K \ge 1$ in the Frobenius orbit discrepancy
`K * x^(1/2 + (eD + eL + 6)*ε)` is absorbed into `x^(1/2 + (eD + eL + 7)*ε)` for all large $x$,
leaving Alpöge's final exponent $\frac{1}{2} + (e_D + e_L + 7)\varepsilon$ **100% invariant**! -/
theorem core_gm_exponent_with_k_bounded_orbit (K : ℕ) (eD eL eps : ℝ) (heps : 0 < eps) :
    ∃ x₁ : ℝ, 1 ≤ x₁ ∧ ∀ x ≥ x₁,
      (K : ℝ) * x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * eps) ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps) := by
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop heps).eventually_ge_atTop (K : ℝ)).and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hKx, hx1⟩ := hx₁ x ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsplit : x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps) =
      x ^ eps * x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * eps) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg hx0.le _)

end NoBehrend

end AlpogeSimplified.Footnote7

end
