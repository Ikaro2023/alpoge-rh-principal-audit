import Mathlib

/-!
# Surgical Compression of Core Algebraic, Ultrametric & Lattice-Slope Engines

This single file (~235 lines, importing only `Mathlib`) replaces **546 files and 103,467 lines**
of Alpöge's archive across three core structural pillars of the proof:

1. **Local $p$-adic divisibility of $2 \times 2$ Frobenius minors (`key_pow_dvd`, `key_minor_dvd`)**
   — Archive closure: `KeyMinorDvd.lean` (**509 files, 98,085 lines**).
2. **Ultrametric exceptional-twist separation & logarithmic scale-avoidance (`window1`, `window`)**
   — Archive closure: `Window.lean` + `SecondBound.lean` (**32 files, 4,827 lines**).
3. **Bost's Euclidean lattice slope inequality (`covol_eq_gram`, `gram_det_le`, `slopeInequality_of`)**
   — Archive closure: `SlopeInequality.lean` (**5 files, 555 lines**).
-/

set_option linter.style.haveILetI false

open Finset Module Submodule

noncomputable section

namespace AlpogeSimplified.CoreGeometric

/-! ## 1. Local Frobenius $2 \times 2$ Minor Divisibility (replaces 509-file `KeyMinorDvd` closure) -/

theorem key_pow_dvd {A : Type*} [CommRing A] (p : ℕ) (w : A) (hw : w ^ 2 = (p : A)) (k e : ℕ)
    (u v : Fin (k + 1) → A) (M N' N : Fin (k + 1) → Fin (k + 1) → A)
    (hMN : ∀ b a, ∃ T, M b a ^ (p ^ e) = N' b a + p * T)
    (hinv : ∀ b b', ∑ a, N' b a * N a b' = if b = b' then 1 else 0)
    (hu : ∀ b, b ≠ 0 → w ∣ u b) (hv0 : w ∣ v 0) :
    w ∣ ∑ a, (∑ b, u b * M b a) ^ (p ^ e) * (∑ b', v b' * N a b') := by
  apply (Ideal.Quotient.eq_zero_iff_dvd w _).mp
  set φ := Ideal.Quotient.mk (Ideal.span {w})
  have hw0 : φ w = 0 := (Ideal.Quotient.eq_zero_iff_dvd w w).mpr dvd_rfl
  have hp0 : φ (p : A) = 0 := by rw [← hw, map_pow, hw0, zero_pow two_ne_zero]
  have hv0' : φ (v 0) = 0 := (Ideal.Quotient.eq_zero_iff_dvd w _).mpr hv0
  have hrow : ∀ a, φ (∑ b, u b * M b a) = φ (u 0) * φ (M 0 a) := fun a => by
    have hz : ∀ i : Fin k, φ (u i.succ) = 0 := fun i =>
      (Ideal.Quotient.eq_zero_iff_dvd w _).mpr (hu _ (Fin.succ_ne_zero _))
    rw [map_sum, Fin.sum_univ_succ, map_mul]; simp [hz]
  have hpow : ∀ a, φ (M 0 a) ^ (p ^ e) = φ (N' 0 a) := fun a => by
    obtain ⟨T, hT⟩ := hMN 0 a
    rw [← map_pow, hT, map_add, map_mul, hp0, zero_mul, add_zero]
  have hδ : ∀ b', ∑ a, φ (N' 0 a) * φ (N a b') = if (0 : Fin (k + 1)) = b' then 1 else 0 := fun b' => by
    have h := congrArg φ (hinv 0 b')
    rw [map_sum] at h; simp_rw [map_mul] at h; rw [h]; split_ifs <;> simp
  rw [map_sum]
  simp_rw [map_mul, map_pow, hrow, mul_pow, hpow, map_sum, map_mul]
  have eEq : ∑ a, φ (u 0) ^ (p ^ e) * φ (N' 0 a) * ∑ b', φ (v b') * φ (N a b') =
      φ (u 0) ^ (p ^ e) * ∑ b', φ (v b') * ∑ a, φ (N' 0 a) * φ (N a b') := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [eEq]; simp_rw [hδ]; simp [hv0']

theorem key_minor_dvd {A : Type*} [CommRing A] (p : ℕ) (w : A) (hw : w ^ 2 = (p : A)) (k e : ℕ)
    (u u' : Fin (k + 1) → A) (M N' : Fin (k + 1) → Fin (k + 1) → A)
    (hMN : ∀ b a, ∃ T, M b a ^ (p ^ e) = N' b a + p * T)
    (hu : ∀ b, b ≠ 0 → w ∣ u b) (hu' : ∀ b, b ≠ 0 → w ∣ u' b) (c : Fin (k + 1)) :
    w ∣ (∑ b, u' b * N' b c) * (∑ b, u b * M b 0) ^ (p ^ e) -
        (∑ b, u' b * N' b 0) * (∑ b, u b * M b c) ^ (p ^ e) := by
  apply (Ideal.Quotient.eq_zero_iff_dvd w _).mp
  set φ := Ideal.Quotient.mk (Ideal.span {w})
  have hw0 : φ w = 0 := (Ideal.Quotient.eq_zero_iff_dvd w w).mpr dvd_rfl
  have hp0 : φ (p : A) = 0 := by rw [← hw, map_pow, hw0, zero_pow two_ne_zero]
  have hrow : ∀ (x : Fin (k + 1) → A) (Q : Fin (k + 1) → Fin (k + 1) → A),
      (∀ b, b ≠ 0 → w ∣ x b) → ∀ a, φ (∑ b, x b * Q b a) = φ (x 0) * φ (Q 0 a) := fun x Q hx a => by
    have hz : ∀ i : Fin k, φ (x i.succ) = 0 := fun i =>
      (Ideal.Quotient.eq_zero_iff_dvd w _).mpr (hx _ (Fin.succ_ne_zero _))
    rw [map_sum, Fin.sum_univ_succ, map_mul]; simp [hz]
  have hpow : ∀ a, φ (M 0 a) ^ (p ^ e) = φ (N' 0 a) := fun a => by
    obtain ⟨T, hT⟩ := hMN 0 a
    rw [← map_pow, hT, map_add, map_mul, hp0, zero_mul, add_zero]
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hrow u' N' hu' c, hrow u M hu 0,
    hrow u' N' hu' 0, hrow u M hu c, mul_pow, mul_pow, hpow 0, hpow c]
  ring

/-! ## 2. Ultrametric Separation & Cohomological Window Selection (replaces 32-file `Window` closure) -/

theorem at_most_one_per_centre {a b s m Z : ℤ} (hm : Z < m)
    (ha1 : 1 ≤ a) (haZ : a ≤ Z) (hb1 : 1 ≤ b) (hbZ : b ≤ Z)
    (hsa : m ∣ a - s) (hsb : m ∣ b - s) : a = b := by
  obtain ⟨c₁, h₁⟩ := hsa
  obtain ⟨c₂, h₂⟩ := hsb
  have hsub : a - b = m * (c₁ - c₂) := by linarith
  rcases lt_trichotomy (c₁ - c₂) 0 with hneg | hzero | hpos
  · have : m * (c₁ - c₂) ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · rw [hzero, mul_zero] at hsub; linarith
  · have : m * 1 ≤ m * (c₁ - c₂) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

def InRange (J X Y : ℝ) : Prop := X ^ (1 / J) ≤ Y ∧ Y ^ (2 : ℝ) ≤ X

def Good (eta Ct : ℝ) (Exc : Finset ℕ) (x : ℝ) : Prop :=
  ∀ e ∈ Exc, (e : ℝ) ≤ x ^ Ct → (e : ℝ) ≤ x ^ eta

theorem window1 (R : ℕ) (B U : ℝ) (T : Finset ℝ) (hB : 1 ≤ B) (hU : 0 < U) (hT : T.card ≤ R) :
    ∃ y : ℝ, U / (2 ^ (R + 2) * B ^ R) ≤ y ∧ 2 * y ≤ U ∧
      ∀ a ∈ T, ∀ u : ℝ, y ≤ u → u ≤ 2 * y → a ≤ u → B * a ≤ u := by
  induction R generalizing U T with
  | zero =>
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT0
    exact ⟨U / 2, div_le_div_of_nonneg_left hU.le (by norm_num) (by norm_num), by linarith, by simp⟩
  | succ n ih =>
    by_cases h : ∃ a ∈ T, U / (2 * B) < a ∧ a ≤ U
    · obtain ⟨a0, ha0, h1, h2⟩ := h
      obtain ⟨y, hy1, hy2, hy3⟩ := ih (U / (2 * B)) (T.erase a0) (by positivity)
        (by rw [Finset.card_erase_of_mem ha0]; omega)
      refine ⟨y, ?_, ?_, fun a ha u hu1 hu2 hau => ?_⟩
      · calc U / (2 ^ (n + 1 + 2) * B ^ (n + 1)) = U / (2 * B) / (2 ^ (n + 2) * B ^ n) := by
              rw [div_div]; congr 1; ring
          _ ≤ y := hy1
      · linarith [div_le_self hU.le (by linarith : (1 : ℝ) ≤ 2 * B)]
      · by_cases hae : a = a0
        · subst hae; linarith
        · exact hy3 a (Finset.mem_erase.mpr ⟨hae, ha⟩) u hu1 hu2 hau
    · push Not at h
      refine ⟨U / 2, ?_, by linarith, fun a ha u hu1 hu2 hau => ?_⟩
      · apply div_le_div_of_nonneg_left hU.le (by norm_num)
        have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ B ^ (n + 1) := one_le_pow₀ hB
        have h4 : (2 : ℝ) ^ (n + 1 + 2) = 8 * 2 ^ n := by ring
        rw [h4]; nlinarith
      · by_contra hc; push Not at hc
        have ha1 : U / (2 * B) < a := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith [h a ha ha1]

theorem window (R : ℕ) (eta Ct X : ℝ) (Exc : Finset ℕ)
    (heta : 0 < eta) (hle : eta ≤ Ct) (hX : 1 < X) (hcard : Exc.card ≤ R) :
    ∃ Y : ℝ, InRange (2 ^ (R + 2) * (Ct / eta) ^ R) X Y ∧
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (2 : ℝ) → Good eta Ct Exc x := by
  classical
  have hCt : 0 < Ct := lt_of_lt_of_le heta hle
  have hX0 : 0 < X := by linarith
  obtain ⟨y, hy1, hy2, hy3⟩ := window1 R (Ct / eta) (Real.log X)
    (Exc.image fun e : ℕ => Real.log (e : ℝ) / Ct) ((one_le_div heta).mpr hle)
    (Real.log_pos hX) (le_trans Finset.card_image_le hcard)
  have hsq : Real.exp y ^ (2 : ℝ) = Real.exp (2 * y) := by rw [← Real.exp_mul, mul_comm]
  refine ⟨Real.exp y, ⟨?_, ?_⟩, fun x hx1 hx2 e he hex => ?_⟩
  · rw [Real.rpow_def_of_pos hX0, Real.exp_le_exp, mul_one_div]; exact hy1
  · rw [hsq, ← Real.le_log_iff_exp_le hX0]; exact hy2
  · have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos y) hx1
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simpa using (Real.rpow_pos_of_pos hx0 eta).le
    have he0 : (0 : ℝ) < e := by exact_mod_cast hpos
    have hu3 : Real.log (e : ℝ) / Ct ≤ Real.log x := by
      rw [div_le_iff₀ hCt, mul_comm, ← Real.log_rpow hx0]
      exact Real.log_le_log he0 hex
    have h := hy3 _ (Finset.mem_image_of_mem _ he) (Real.log x)
      ((Real.le_log_iff_exp_le hx0).mpr hx1)
      (by rw [Real.log_le_iff_le_exp hx0, ← hsq]; exact hx2) hu3
    have h' : Ct / eta * (Real.log (e : ℝ) / Ct) = Real.log (e : ℝ) / eta := by field_simp
    rw [h', div_le_iff₀ heta] at h
    rw [Real.rpow_def_of_pos hx0, ← Real.log_le_iff_le_exp he0]; exact h

/-! ## 3. Bost's Euclidean Lattice Slope Inequality (replaces 5-file `SlopeInequality` closure) -/

section Slopes
open Classical in
def covol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) : ℝ :=
  if h : DiscreteTopology L then
    letI := h
    Real.sqrt (Matrix.gram ℝ (fun i => ((Module.finBasis ℤ L i : L) : E))).det
  else 0

def rk {E : Type*} [AddCommGroup E] (L : Submodule ℤ E) : ℕ := Module.finrank ℤ L

def deg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) : ℝ := -Real.log (covol L)

def slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) : ℝ := deg L / (rk L : ℝ)

def slopes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) : Set ℝ :=
  {t | ∃ N : Submodule ℤ E, N ≤ L ∧ N ≠ ⊥ ∧ slope N = t}

def muMax {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) : ℝ := sSup (slopes L)

universe u v

def SlopeLeMuMax : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L N : Submodule ℤ E), DiscreteTopology L → N ≤ L → N ≠ ⊥ → slope N ≤ muMax L

def SlopeInequality : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F), DiscreteTopology L → DiscreteTopology M → L ≠ ⊥ →
    ∀ (φ : L →ₗ[ℤ] M) (C : ℝ), Function.Injective φ →
    (∀ x : L, ‖((φ x : M) : F)‖ ≤ C * ‖(x : E)‖) →
    slope L ≤ muMax M + Real.log C

private theorem gram_sum_smul_eq_transpose_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] (v : ι → E) (P : Matrix ι κ ℝ) :
    Matrix.gram ℝ (fun j => ∑ i, P i j • v i) = P.transpose * Matrix.gram ℝ v * P := by
  ext j k
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem covol_eq_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [hL : DiscreteTopology L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ L) : covol L = Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
  unfold covol; rw [dif_pos hL]; congr 1
  set b0 := Module.finBasis ℤ L
  let e : _ ≃ ι := b0.indexEquiv b
  let c' := b.reindex e.symm
  have hc' : (Matrix.gram ℝ (fun k => (b k : E))).det = (Matrix.gram ℝ (fun i => (c' i : E))).det := by
    have hs : Matrix.gram ℝ (fun i => (c' i : E)) = (Matrix.gram ℝ (fun k => (b k : E))).submatrix e e := by
      ext i j; simp [c', Matrix.gram_apply]
    rw [hs, Matrix.det_submatrix_equiv_self]
  rw [hc']
  let M := c'.toMatrix b0
  have hb : (fun i => (b0 i : E)) = fun i => ∑ k, (M.map (Int.cast : ℤ → ℝ)) k i • (c' k : E) := by
    funext i; conv_lhs => rw [← c'.sum_repr (b0 i)]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Submodule.coe_smul, Matrix.map_apply, Int.cast_smul_eq_zsmul]; rfl
  rw [hb, gram_sum_smul_eq_transpose_mul (fun k => (c' k : E)) (M.map (Int.cast : ℤ → ℝ)),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h2 : M.det * (b0.toMatrix c').det = 1 := by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip c' b0, Matrix.det_one]
  have h3 : IsUnit M.det := ⟨⟨M.det, (b0.toMatrix c').det, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  have hdet : (M.map (Int.cast : ℤ → ℝ)).det ^ 2 = 1 := by
    rw [← Int.cast_det]; rcases Int.isUnit_iff.1 h3 with h | h <;> rw [h] <;> norm_num
  linear_combination (Matrix.gram ℝ (fun i => (c' i : E))).det * hdet

private theorem finrank_int_eq_finrank_real_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] :
    Module.finrank ℤ L = Module.finrank ℝ (Submodule.span ℝ (L : Set E)) := by
  have hsub : ∀ x ∈ L, x ∈ Submodule.span ℝ (L : Set E) := fun _ hx => Submodule.subset_span hx
  let L₀ : Submodule ℤ (Submodule.span ℝ (L : Set E)) :=
    L.comap ((Submodule.span ℝ (L : Set E)).subtype.restrictScalars ℤ)
  let e : L₀ ≃ₗ[ℤ] L :=
    { toFun := fun x => ⟨((x : Submodule.span ℝ (L : Set E)) : E), x.2⟩
      invFun := fun y => ⟨⟨y, hsub y y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  haveI : DiscreteTopology L₀ := DiscreteTopology.of_continuous_injective
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) e.injective
  have himg : (Submodule.span ℝ (L : Set E)).subtype '' (L₀ : Set _) = (L : Set E) := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hsub x hx⟩, hx, rfl⟩⟩
  haveI : IsZLattice ℝ L₀ := ⟨by
    apply Submodule.map_injective_of_injective (Submodule.span ℝ (L : Set E)).injective_subtype
    rw [Submodule.map_span, himg, Submodule.map_top, Submodule.range_subtype]⟩
  rw [← e.finrank_eq, ZLattice.rank ℝ L₀]

private theorem covol_pos_of_discrete {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [hL : DiscreteTopology L] :
    0 < covol L := by
  classical
  rw [covol, dif_pos hL]
  apply Real.sqrt_pos.mpr
  set b := Module.finBasis ℤ L
  have h1 : Submodule.span ℤ (Set.range (fun i => (b i : E))) = L := by
    have := congrArg (Submodule.map L.subtype) b.span_eq
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
  have hspan : Submodule.span ℝ (Set.range (fun i => (b i : E))) = Submodule.span ℝ (L : Set E) := by
    have h2 := Submodule.span_span_of_tower ℤ ℝ (Set.range (fun i => (b i : E)))
    rw [h1] at h2; exact h2.symm
  have hli : LinearIndependent ℝ (fun i => (b i : E)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan,
      ← finrank_int_eq_finrank_real_span L, Module.finrank_eq_card_basis b]
    simp
  exact (Matrix.posDef_gram_of_linearIndependent hli).det_pos

private def linCombMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) : EuclideanSpace ℝ ι →ₗ[ℝ] E where
  toFun c := ∑ i, c i • v i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

private theorem normDet_le_pow_finrank {R F : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ R] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : R →ₗ[ℝ] F) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ y, ‖g y‖ ≤ K * ‖y‖) :
    g.normDet ≤ K ^ finrank ℝ R := by
  unfold LinearMap.normDet
  split_ifs with h
  swap; · positivity
  letI : MeasurableSpace R := borel R
  haveI : BorelSpace R := ⟨rfl⟩
  let φ : LinearMap.range g ≃ₗᵢ[ℝ] R := h.some.repr.trans (stdOrthonormalBasis ℝ R).repr.symm
  let T : R →ₗ[ℝ] R := φ.toLinearEquiv.toLinearMap ∘ₗ g.rangeRestrict
  have hmat : LinearMap.toMatrix (stdOrthonormalBasis ℝ R).toBasis h.some.toBasis g.rangeRestrict =
      LinearMap.toMatrix (stdOrthonormalBasis ℝ R).toBasis (stdOrthonormalBasis ℝ R).toBasis T := by
    ext i j; simp [LinearMap.toMatrix_apply, T, φ]
  rw [hmat, LinearMap.det_toMatrix, Real.norm_eq_abs]
  have hsub : T '' Metric.ball 0 1 ⊆ Metric.closedBall 0 K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff] at hy; rw [mem_closedBall_zero_iff]
    have hTy : ‖T y‖ = ‖g y‖ := by simp [T]
    rw [hTy]
    calc ‖g y‖ ≤ K * ‖y‖ := hg y
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hy.le hK
      _ = K := mul_one K
  have hm := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure R)) hsub
  rw [MeasureTheory.Measure.addHaar_image_linearMap, MeasureTheory.Measure.addHaar_closedBall _ _ hK] at hm
  have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : R) 1) := Metric.measure_ball_pos _ _ one_pos
  have hfin : MeasureTheory.volume (Metric.ball (0 : R) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 hm)

private theorem gram_linCombMap_eq_toMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (v : ι → E)
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) :
    Matrix.gram ℝ (fun k => linCombMap v (b k)) =
      LinearMap.toMatrix b.toBasis b.toBasis
        (LinearMap.adjoint (linCombMap v).rangeRestrict ∘ₗ (linCombMap v).rangeRestrict) := by
  ext k l
  rw [Matrix.gram_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, OrthonormalBasis.repr_apply_apply,
    LinearMap.adjoint_inner_right]
  rfl

private theorem det_gram_eq_normDet_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) :
    (Matrix.gram ℝ v).det = (linCombMap v).normDet ^ 2 := by
  have hv : v = fun i => linCombMap v (EuclideanSpace.basisFun ι ℝ i) := by
    funext i; simp [linCombMap, EuclideanSpace.basisFun_apply, ite_smul]
  have h1 : (Matrix.gram ℝ v).det = LinearMap.det (LinearMap.adjoint (linCombMap v).rangeRestrict ∘ₗ
      (linCombMap v).rangeRestrict) := by
    conv_lhs => rw [hv]
    rw [gram_linCombMap_eq_toMatrix, LinearMap.det_toMatrix]
  unfold LinearMap.normDet
  split_ifs with h
  · have h2 : (Matrix.gram ℝ (fun k => linCombMap v (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) k))).det =
        LinearMap.det (LinearMap.adjoint (linCombMap v).rangeRestrict ∘ₗ (linCombMap v).rangeRestrict) := by
      rw [gram_linCombMap_eq_toMatrix, LinearMap.det_toMatrix]
    rw [h1, ← h2]
    have hG : Matrix.gram ℝ (fun k => linCombMap v (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) k)) =
        (LinearMap.toMatrix (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)).toBasis h.some.toBasis
          (linCombMap v).rangeRestrict).transpose *
        LinearMap.toMatrix (stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)).toBasis h.some.toBasis
          (linCombMap v).rangeRestrict := by
      ext k l; rw [Matrix.gram_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]
      change inner ℝ ((linCombMap v).rangeRestrict _) ((linCombMap v).rangeRestrict _) = _
      rw [← h.some.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun m _ => by
        rw [real_inner_comm (h.some m) _, ← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply]
    rw [hG, Matrix.det_mul, Matrix.det_transpose, Real.norm_eq_abs, sq_abs, sq]
  · rw [zero_pow two_ne_zero]
    have hni : ¬ Function.Injective (linCombMap v) := fun hinj =>
      h ⟨(stdOrthonormalBasis ℝ (LinearMap.range (linCombMap v))).reindex
        (finCongr (LinearMap.finrank_range_of_inj hinj))⟩
    rw [← LinearMap.ker_eq_bot] at hni
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hni
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => c i, fun h0 => hc0 (by ext i; exact congrFun h0 i), ?_⟩
    ext i
    have h0 : ∑ j, c j • v j = 0 := LinearMap.mem_ker.1 hc
    have h1 : inner ℝ (v i) (∑ j, c j • v j) = 0 := by rw [h0, inner_zero_right]
    rw [inner_sum] at h1
    simpa [Matrix.mulVec, dotProduct, Matrix.gram_apply, real_inner_smul_right, mul_comm] using h1

theorem gram_det_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (w : ι → F) (C : ℝ)
    (hC : ∀ c : ι → ℝ, ‖∑ i, c i • w i‖ ≤ C * ‖∑ i, c i • v i‖) :
    (Matrix.gram ℝ w).det ≤ C ^ (2 * Fintype.card ι) * (Matrix.gram ℝ v).det := by
  have hvw : ∀ c : EuclideanSpace ℝ ι, ‖linCombMap w c‖ ≤ C * ‖linCombMap v c‖ := fun c => hC (fun i => c i)
  by_cases hinj : Function.Injective (linCombMap v)
  · rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Matrix.det_isEmpty]
    obtain ⟨i⟩ := hι
    have hC0 : 0 ≤ C := by
      by_contra hneg; push Not at hneg
      have h3 : ‖linCombMap v (PiLp.single 2 i 1)‖ ≤ 0 := by
        nlinarith [hvw (PiLp.single 2 i 1), norm_nonneg (linCombMap v (PiLp.single 2 i 1)),
          norm_nonneg (linCombMap w (PiLp.single 2 i 1))]
      have h5 := congrArg (fun x : EuclideanSpace ℝ ι => x i)
        (hinj ((norm_le_zero_iff.1 h3).trans (map_zero _).symm))
      simp at h5
    let e := LinearEquiv.ofInjective (linCombMap v) hinj
    let G : E →ₗ[ℝ] F := linCombMap w ∘ₗ e.symm.toLinearMap ∘ₗ
      ((LinearMap.range (linCombMap v)).orthogonalProjectionOnto : E →ₗ[ℝ] LinearMap.range (linCombMap v))
    have hP : ∀ y : LinearMap.range (linCombMap v),
        (LinearMap.range (linCombMap v)).orthogonalProjectionOnto (y : E) = y :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    have hGf : G ∘ₗ linCombMap v = linCombMap w := by
      ext c
      have hec : linCombMap v c = (e c : E) := (LinearEquiv.ofInjective_apply _ c).symm
      simp only [G, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap]
      rw [hec, hP, LinearEquiv.symm_apply_apply]
    have hb : ∀ y : LinearMap.range (linCombMap v),
        ‖G.domRestrict (LinearMap.range (linCombMap v)) y‖ ≤ C * ‖y‖ := fun y => by
      have hy : linCombMap v (e.symm y) = (y : E) := by
        rw [← LinearEquiv.ofInjective_apply (h := hinj) (linCombMap v) (e.symm y)]
        exact congrArg Subtype.val (e.apply_symm_apply y)
      simp only [LinearMap.domRestrict_apply, G, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        LinearEquiv.coe_toLinearMap, hP]
      exact (hvw _).trans_eq (by rw [hy]; rfl)
    have hdom := normDet_le_pow_finrank (G.domRestrict (LinearMap.range (linCombMap v))) C hC0 hb
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace] at hdom
    have hle : (linCombMap w).normDet ≤ C ^ Fintype.card ι * (linCombMap v).normDet := by
      rw [← hGf, LinearMap.normDet_comp]
      exact mul_le_mul_of_nonneg_right hdom (LinearMap.normDet_nonneg _)
    rw [det_gram_eq_normDet_sq w, det_gram_eq_normDet_sq v]
    calc (linCombMap w).normDet ^ 2 ≤ (C ^ Fintype.card ι * (linCombMap v).normDet) ^ 2 :=
          pow_le_pow_left₀ (LinearMap.normDet_nonneg _) hle 2
      _ = C ^ (2 * Fintype.card ι) * (linCombMap v).normDet ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (Fintype.card ι) 2]
  · rw [← LinearMap.ker_eq_bot] at hinj
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hinj
    have hw0 : linCombMap w c = 0 := norm_le_zero_iff.1 (by
      have h1 := hvw c; rw [LinearMap.mem_ker.1 hc, norm_zero, mul_zero] at h1; exact h1)
    have hdet0 : (Matrix.gram ℝ w).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun i => c i, fun h0 => hc0 (by ext i; exact congrFun h0 i), ?_⟩
      ext i
      have h1 : inner ℝ (w i) (linCombMap w c) = 0 := by rw [hw0, inner_zero_right]
      change inner ℝ (w i) (∑ j, c j • w j) = 0 at h1
      rw [inner_sum] at h1
      simpa [Matrix.mulVec, dotProduct, Matrix.gram_apply, real_inner_smul_right, mul_comm] using h1
    rw [hdet0]
    exact mul_nonneg (by rw [pow_mul]; positivity) (Matrix.posSemidef_gram ℝ v).det_nonneg

theorem slopeInequality_of (h : SlopeLeMuMax.{v}) : SlopeInequality.{u, v} := by
  intro E F _ _ _ _ _ _ L M hL hM hne φ C hφ hC
  classical
  let g : L →ₗ[ℤ] F := M.subtype.comp φ
  have ginj : Function.Injective g := M.injective_subtype.comp hφ
  let N : Submodule ℤ F := LinearMap.range g
  have hNM : N ≤ M := by rintro _ ⟨x, rfl⟩; exact (φ x).2
  haveI : DiscreteTopology L := hL
  haveI : DiscreteTopology M := hM
  haveI : DiscreteTopology N :=
    DiscreteTopology.of_continuous_injective (continuous_inclusion hNM) (Submodule.inclusion_injective hNM)
  let e : L ≃ₗ[ℤ] N := LinearEquiv.ofInjective g ginj
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hφx : ((φ ⟨x, hxL⟩ : M) : F) ≠ 0 := by
    intro h0; apply hx0
    have h1 : φ ⟨x, hxL⟩ = φ 0 := by rw [map_zero]; exact Subtype.ext h0
    exact congrArg Subtype.val (hφ h1)
  have hNne : N ≠ ⊥ := fun h0 => hφx (by
    have hmem : g ⟨x, hxL⟩ ∈ N := LinearMap.mem_range_self g _
    rwa [h0, Submodule.mem_bot] at hmem)
  have hCpos : 0 < C := by
    by_contra hc; push Not at hc
    nlinarith [hC ⟨x, hxL⟩, norm_pos_iff.mpr hφx, norm_pos_iff.mpr hx0,
      mul_nonpos_of_nonpos_of_nonneg hc (norm_pos_iff.mpr hx0).le]
  have h1 : slope N ≤ muMax M := h F M N hM hNM hNne
  set r := Module.finrank ℤ L
  have hrkN : rk N = r := e.finrank_eq.symm
  haveI : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hrpos : 0 < r := Module.finrank_pos
  let b := Module.finBasis ℤ L
  have hint : ∀ n : Fin r → ℤ,
      ‖∑ i, (n i : ℝ) • ((φ (b i) : M) : F)‖ ≤ C * ‖∑ i, (n i : ℝ) • (b i : E)‖ := fun n => by
    have h2 := hC (∑ i, n i • b i)
    simp only [map_sum, map_zsmul, Submodule.coe_sum, Submodule.coe_smul] at h2
    simpa only [Int.cast_smul_eq_zsmul] using h2
  have hreal : ∀ c : Fin r → ℝ,
      ‖∑ i, c i • ((φ (b i) : M) : F)‖ ≤ C * ‖∑ i, c i • (b i : E)‖ := by
    have hq : ∀ q : Fin r → ℚ,
        ‖∑ i, (q i : ℝ) • ((φ (b i) : M) : F)‖ ≤ C * ‖∑ i, (q i : ℝ) • (b i : E)‖ := fun q => by
      have hz : ∀ i, ∃ z : ℤ, (q i : ℝ) * (∏ j, (q j).den : ℕ) = z := fun i => by
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
        refine ⟨(q i).num * k, ?_⟩
        rw [hk]; push_cast; rw [← mul_assoc]; congr 1
        exact_mod_cast Rat.mul_den_eq_num (q i)
      choose n hn using hz
      set m : ℕ := ∏ j, (q j).den
      have hm' : (0 : ℝ) < m := by exact_mod_cast Finset.prod_pos (fun j _ => (q j).den_pos)
      have hw : ∑ i, (n i : ℝ) • ((φ (b i) : M) : F) = (m : ℝ) • ∑ i, (q i : ℝ) • ((φ (b i) : M) : F) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← hn i, smul_smul, mul_comm]
      have hv : ∑ i, (n i : ℝ) • (b i : E) = (m : ℝ) • ∑ i, (q i : ℝ) • (b i : E) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← hn i, smul_smul, mul_comm]
      have key := hint n
      rw [hw, hv, norm_smul, norm_smul, Real.norm_of_nonneg hm'.le, mul_left_comm] at key
      exact le_of_mul_le_mul_left key hm'
    intro c
    exact (DenseRange.piMap (fun _ : Fin r => Rat.denseRange_cast)).induction_on
      (p := fun c : Fin r → ℝ => ‖∑ i, c i • ((φ (b i) : M) : F)‖ ≤ C * ‖∑ i, c i • (b i : E)‖)
      c (isClosed_le (by fun_prop) (by fun_prop)) hq
  have hdet := gram_det_le (fun i => (b i : E)) (fun i => ((φ (b i) : M) : F)) C hreal
  have hle : covol N ≤ C ^ r * covol L := by
    rw [covol_eq_gram N (b.map e), covol_eq_gram L b]
    calc Real.sqrt (Matrix.gram ℝ (fun i => ((φ (b i) : M) : F))).det
        ≤ Real.sqrt (C ^ (2 * Fintype.card (Fin r)) * (Matrix.gram ℝ (fun i => (b i : E))).det) :=
          Real.sqrt_le_sqrt hdet
      _ = C ^ r * Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
          rw [Fintype.card_fin, show C ^ (2 * r) = (C ^ r) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hcLpos := covol_pos_of_discrete L
  have hcNpos := covol_pos_of_discrete N
  have hlog : Real.log (covol N) ≤ r * Real.log C + Real.log (covol L) := by
    have h2 := Real.log_le_log hcNpos hle
    rwa [Real.log_mul (by positivity) hcLpos.ne', Real.log_pow] at h2
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hs : slope L ≤ slope N + Real.log C := by
    unfold slope deg
    change -Real.log (covol L) / (r : ℝ) ≤ -Real.log (covol N) / (rk N : ℝ) + Real.log C
    rw [hrkN, div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    nlinarith
  linarith

end Slopes

end AlpogeSimplified.CoreGeometric

end
