import AlpogeSimplified.CoreGeometricLemmas
import AlpogeSimplified.ZetaCharacterCollapse
import AlpogeSimplified.Footnote7NoBehrend
import AlpogeSimplified.ZetaAnalyticEngine
import AlpogeSimplified.ArchitectureSimplified

/-!
# `AlpogeSimplified` — Root Solution Module for Dual-Kernel Verification

Exports the 12 canonical simplified theorems with pure `Mathlib` signatures matching `Challenge.lean`
1-to-1 for `lean4export`, `leanchecker-paranoid`, and `nanoda_bin` verification.
-/

theorem simplified_cut_I_riemannHypothesis
    (hWin : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∃ C : ℝ, ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
      ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n) * (y / n - 1)) -
          y * Real.log y + (1 + Real.eulerMascheroniConstant) * y ≤ C * y ^ θ) :
    RiemannHypothesis :=
  AlpogeSimplified.ZetaEngine.riemannHypothesis_of_geometric_windows hWin

theorem simplified_cut_I_riemannZeta_eq_zero_re
    (hWin : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∃ C : ℝ, ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
      ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n) * (y / n - 1)) -
          y * Real.log y + (1 + Real.eulerMascheroniConstant) * y ≤ C * y ^ θ) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  AlpogeSimplified.ZetaEngine.riemannZetaZerosOnLine_of_geometric_windows hWin

theorem simplified_gz_eq_deduction_g (y : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n) * (y / n - 1)) -
      y * Real.log y + (1 + Real.eulerMascheroniConstant) * y =
    (∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n) * max (y / n - 1) 0) -
      y * Real.log y + (1 + Real.eulerMascheroniConstant) * y :=
  AlpogeSimplified.ZetaEngine.Gz_eq_DeductionG y

theorem simplified_footnote7_no_behrend {α : Type*} [DecidableEq α]
    (X : Finset α) (𝒲 : Finset (Finset α)) (L K : ℕ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hW : ∀ W ∈ 𝒲, W.card ≤ L)
    (hslack : (𝒲.card : ℝ) * L * ((L : ℝ) * δ) ^ (K + 1) ≤ δ * X.card / 2) :
    ∃ T' ⊆ X, δ * (X.card : ℝ) / 2 ≤ T'.card ∧ ∀ W ∈ 𝒲, (T' ∩ W).card ≤ K :=
  AlpogeSimplified.Footnote7.exists_k_bounded_orbit_set_no_behrend X 𝒲 L K δ hδ0 hδ1 hW hslack

theorem simplified_footnote7_exponent_invariance (K : ℕ) (eD eL eps : ℝ) (heps : 0 < eps) :
    ∃ x₁ : ℝ, 1 ≤ x₁ ∧ ∀ x ≥ x₁,
      (K : ℝ) * x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * eps) ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps) :=
  AlpogeSimplified.Footnote7.core_gm_exponent_with_k_bounded_orbit K eD eL eps heps

theorem simplified_host_thick_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ n L : ℕ, 2 ≤ L → ∃ T : Finset ℕ, (∀ s ∈ T, 4 * L * s < n) ∧
      (∀ s₁ ∈ T, ∀ s₂ ∈ T, ∀ s₃ ∈ T, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∀ i j : ℤ, 0 < |i| → |i| ≤ L → 0 < |j| → |j| ≤ L → i ≠ j →
          j * ((s₂ : ℤ) - s₁) ≠ i * ((s₃ : ℤ) - s₁)) ∧
      (n : ℝ) * Real.exp (-C * Real.sqrt (Real.log n * Real.log L)) / L ≤ T.card :=
  AlpogeSimplified.Footnote7.hostThickExists

theorem simplified_zeta_singleton_top_collapse {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (GPsi : AddChar ((ZMod 2 × ZMod 2) × H) ℂ → ℂ) {B Q : ℝ}
    (htwist : ∀ ψ ∈ (Finset.univ.filter fun ψ : AddChar ((ZMod 2 × ZMod 2) × H) ℂ =>
        ∀ h : H, ψ (0, h) = 1).erase 0, ‖GPsi ψ‖ ≤ Q)
    (hbal : (∑ ψ ∈ Finset.univ.filter fun ψ : AddChar ((ZMod 2 × ZMod 2) × H) ℂ =>
        ∀ h : H, ψ (0, h) = 1, (ψ ((1, 0), 0) * GPsi ψ).re) ≤ B) :
    (GPsi 0).re ≤ B + 3 * Q :=
  AlpogeSimplified.ZetaCollapse.zeta_singleton_top_bound GPsi htwist hbal

theorem simplified_exponent_staircase {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    x ^ ((2 : ℝ) / 3) ≤ x / m + m ^ 2 ∧
    2 * Real.sqrt x ≤ x / m + m ∧
    (m = Real.sqrt x → x / m + m = 2 * Real.sqrt x) :=
  ⟨AlpogeSimplified.ZetaCollapse.unglued_quadratic_barrier_two_thirds hx hm,
   (AlpogeSimplified.ZetaCollapse.glued_chain_sqrt_optimal hx.le hm).1,
   (AlpogeSimplified.ZetaCollapse.glued_chain_sqrt_optimal hx.le hm).2 hx⟩

theorem simplified_key_minor_dvd {A : Type*} [CommRing A] (p : ℕ) (w : A) (hw : w ^ 2 = (p : A))
    (k e : ℕ) (u u' : Fin (k + 1) → A) (M N' : Fin (k + 1) → Fin (k + 1) → A)
    (hMN : ∀ b a, ∃ T, M b a ^ (p ^ e) = N' b a + p * T)
    (hu : ∀ b, b ≠ 0 → w ∣ u b) (hu' : ∀ b, b ≠ 0 → w ∣ u' b) (c : Fin (k + 1)) :
    w ∣ (∑ b, u' b * N' b c) * (∑ b, u b * M b 0) ^ (p ^ e) -
        (∑ b, u' b * N' b 0) * (∑ b, u b * M b c) ^ (p ^ e) :=
  AlpogeSimplified.CoreGeometric.key_minor_dvd p w hw k e u u' M N' hMN hu hu' c

theorem simplified_cohomological_window (R : ℕ) (eta Ct X : ℝ) (Exc : Finset ℕ)
    (heta : 0 < eta) (hle : eta ≤ Ct) (hX : 1 < X) (hcard : Exc.card ≤ R) :
    ∃ Y : ℝ, (X ^ (1 / (2 ^ (R + 2) * (Ct / eta) ^ R)) ≤ Y ∧ Y ^ (2 : ℝ) ≤ X) ∧
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (2 : ℝ) →
        ∀ e ∈ Exc, (e : ℝ) ≤ x ^ Ct → (e : ℝ) ≤ x ^ eta :=
  AlpogeSimplified.CoreGeometric.window R eta Ct X Exc heta hle hX hcard

theorem simplified_gram_det_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (w : ι → F) (C : ℝ)
    (hC : ∀ c : ι → ℝ, ‖∑ i, c i • w i‖ ≤ C * ‖∑ i, c i • v i‖) :
    (Matrix.gram ℝ w).det ≤ C ^ (2 * Fintype.card ι) * (Matrix.gram ℝ v).det :=
  AlpogeSimplified.CoreGeometric.gram_det_le v w C hC

theorem simplified_end_to_end_riemannHypothesis
    (hSup : ∀ eps : ℝ, 0 < eps →
      ∃ (R K : ℕ) (Ct C_bal C_tw : ℝ),
        eps ≤ Ct ∧ 0 ≤ C_bal ∧ 0 ≤ C_tw ∧
        ∀ X₀ : ℝ, 1 < X₀ →
          ∃ (X : ℝ) (Exc : Finset ℕ) (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
            (GPsi : ℝ → AddChar ((ZMod 2 × ZMod 2) × H) ℂ → ℂ),
            X₀ ≤ X ∧ Exc.card ≤ R ∧
            ∀ y : ℝ, 1 ≤ y → y ≤ X →
              (∀ e ∈ Exc, (e : ℝ) ≤ y ^ Ct → (e : ℝ) ≤ y ^ eps) →
              (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n) * (y / n - 1)) -
                y * Real.log y + (1 + Real.eulerMascheroniConstant) * y = (GPsi y 0).re ∧
              (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar ((ZMod 2 × ZMod 2) × H) ℂ => ∀ h : H, ψ (0, h) = 1),
                (ψ ((1, 0), 0) * GPsi y ψ).re) ≤
                C_bal * (K : ℝ) * y ^ ((1 : ℝ) / 2 + 8 * eps) ∧
              (∀ ψ ∈ (Finset.univ.filter (fun ψ : AddChar ((ZMod 2 × ZMod 2) × H) ℂ => ∀ h : H, ψ (0, h) = 1)).erase 0,
                ‖GPsi y ψ‖ ≤ C_tw * y ^ ((1 : ℝ) / 2 + 9 * eps))) :
    RiemannHypothesis :=
  AlpogeSimplified.Architecture.riemannHypothesis_of_simplified_alpoge hSup
