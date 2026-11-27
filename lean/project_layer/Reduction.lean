import ArchivePrincipal
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.ChCore
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.ChTop
import Development.AutomorphicArithmetic.PrimitiveCosets.CardPsiA
import Development.AutomorphicArithmetic.PrimitiveCosets.ChrBij
import Development.AutomorphicArithmetic.PrimitiveCosets.CoreAtH
import Development.AutomorphicArithmetic.PrimitiveCosets.PrimInj
import Development.AutomorphicArithmetic.PrimitiveCosets.PrimRead
import Development.AutomorphicArithmetic.PrimitiveCosets.SigALe
import Development.AutomorphicArithmetic.PrimitiveCosets.hostFactsS

open UpperTheory.Comparison₂ Deduction.CH Formalism Formalism.HC Formalism.D5
  Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds
  Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LHost
noncomputable section
namespace AlpogePrincipalArithmetic

theorem principal_keptA (φ : Frame) (H : HostAx φ) :
    keptA (Level.cyc PChar.one) H.toHostRaw = {0} := by
  classical
  obtain ⟨hchr, hzero, -⟩ := chr_bij φ
  obtain ⟨hinj, hone⟩ := prim_inj φ H
  ext ψ
  simp only [keptA, Finset.mem_filter, Finset.mem_univ, true_and, HostRaw.kept_iff, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨χ, _, hχ⟩ := (Level.mem_ofSub _ _).mp h
    have htriv : χ = 1 := DirichletCharacter.level_one χ
    rw [htriv, PChar.of_one] at hχ
    apply hchr.1
    rw [hzero]
    exact hinj (hχ.symm.trans hone.symm)
  · rintro rfl
    rw [hzero, hone]
    exact (Level.cyc PChar.one).one_mem

/-- At conductor one the character sum contains only its principal term. -/
theorem principal_gmA (φ : Frame) (H : HostAx φ)
    (ell : AddChar (E0 × φ.A) ℂ → ℂ) (c y : ℝ) :
    GmA (arith H.toHostRaw) ell (keptA (Level.cyc PChar.one) H.toHostRaw) c y =
    AlpogeSimplified.ZetaEngine.Gz y := by
  rw [principal_keptA, GmA, Finset.sum_singleton]
  simp only [wtA, AddChar.zero_apply, implies_true, if_true, GPsi, Complex.ofReal_re, one_mul]
  rfl
end AlpogePrincipalArithmetic

namespace AlpogePrincipalArithmetic

theorem principal_chars (φ : Frame) (H : HostAx φ) (TT : Finset φ.A) (x eps C : ℝ)
    (ell : AddChar (E0 × φ.A) ℂ → ℂ)
    (hE : EAtH (Level.cyc PChar.one) H.toHostRaw TT x eps C)
    (hL : HostAddCharCompatible H.toHostRaw ell) :
    CharsA ell φ.A0 (keptA (Level.cyc PChar.one) H.toHostRaw) TT
      (3 * ((Level.cyc PChar.one).o : ℝ) + 1)⁻¹ (4 * ((Level.cyc PChar.one).o : ℝ))
      0 C eps x := by
  classical
  rw [principal_keptA]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PsiA]
  · rw [card_PsiA, hE.o_eq]
    push_cast
    exact le_rfl
  · simp
  · simp
  · intro ψ hP hk
    have hne : ψ ≠ 0 := by simpa using hk
    rw [(prim_read φ H ell hL ψ).1 hne]
    have hT := ((chr_bij φ).2.2.2.2.2.1 ψ).1 hP
    have hk' : ¬ H.toHostRaw.Kept (Level.cyc PChar.one).KEPT (chr φ ψ) := by
      intro h
      exact hk (principal_keptA φ H ▸ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩ :
        ψ ∈ keptA (Level.cyc PChar.one) H.toHostRaw))
    have hsq : (chr φ ψ φ.iod : ℂ) * (chr φ ψ φ.iod : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul]
      have e : φ.iod * φ.iod = 1 := by simp [Frame.iod]
      rw [e, map_one, Units.val_one]
    have hb : chr φ ψ ∈ H.Bounded (Level.cyc PChar.one).KEPT := by
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exact Or.inl ⟨⟨hT, Units.ext h⟩, hk'⟩
      · exact Or.inr ⟨hT, Units.ext h⟩
    haveI := (H.toHostRaw.prim (chr φ ψ)).ne
    exact hE.bdL _ hb _ _ (H.toHostRaw.isPrimOf_prim _)
end AlpogePrincipalArithmetic

namespace AlpogePrincipalArithmetic

theorem principal_core_gm :
    ∀ (eD eL K cHH eK C eps : ℝ), 0 < eps → ∃ x1 : ℝ, ∀ x ≥ x1, ∀ (φ : Frame) (H : HostAx φ) (TT : Finset φ.A),
      EAtH (Level.cyc PChar.one) H.toHostRaw TT x eps C → CoreAtH H.toHostRaw TT eD eL K cHH eK eps x →
        AlpogeSimplified.ZetaEngine.Gz x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps) := by
  intro eD eL K cHH eK C eps heps
  let Λ := Level.cyc PChar.one
  have ho : (0 : ℝ) ≤ Λ.o := Nat.cast_nonneg _
  have hc : |(3 * (Λ.o : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨x₁, hx₁⟩ := Deduction.ch_core (max (eD + eL) 0 + 3) eps C 0 (3 * (Λ.o : ℝ) + 1)⁻¹ (4 * (Λ.o : ℝ))
    (by positivity) heps hc
  obtain ⟨x₂, hx₂⟩ := large_x_eventually eps K cHH eK heps
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop heps).eventually_ge_atTop (1 + 4 * (Λ.o : ℝ)))
  refine ⟨max x₁ (max x₂ x₃), fun x hx φ H TT hE hCore => ?_⟩
  have g1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have g2 : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have g3 : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨U0, i0, tr, W, i4, i5, Top, i6, m, f, Dd, Cc, Xpp, ell, N, T2, a, w, eT, eP, η, X', θ,
    hell, hxx, hε, heD, heL, hcHH, hcov, hId, hLed, hWin, hBN, hSz, hThin, hCost, hRest, hT2⟩ := hCore
  subst hxx hε
  have hLX := hx₂ _ g2
  have hWin' := hWin
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
    w23, w24, w25, w26, w27, wC⟩, wEta⟩ := hWin'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := wC
  have hLX' : LargeX Dd.x Dd.ε K Cc.cHH eK := by
    refine ⟨hLX.1, le_trans ?_ hLX.2⟩
    unfold KBig
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
  have hb : 0 < Dd.b := by linarith
  have hx0 : 0 < Dd.x := by linarith
  have hk : 0 < Dd.k := by linarith
  have ha : 0 ≤ Dd.a := le_trans (by positivity) w5
  have hE0 : 0 ≤ eD + eL := by linarith
  rw [max_eq_left hE0] at hx₁
  have hBr : 0 ≤ errorBracketSizeWindows Dd.x Dd.ε (Fintype.card φ.A) TT.card T2.card m Dd.b Dd.k Dd.a := by
    unfold errorBracketSizeWindows
    positivity
  have hExp : Dd.x ^ (CErr Cc * Dd.ε) ≤ Dd.x ^ ((eD + eL + 3) * Dd.ε) := by
    refine Real.rpow_le_rpow_of_exponent_le w1 (mul_le_mul_of_nonneg_right ?_ w2.le)
    unfold CErr
    linarith
  have hmain := hx₁ _ g1 φ.A m (arith H.toHostRaw) _ ell N TT T2 a w Dd.b Dd.b' Dd.k Dd.a η X' θ φ.A0
    (keptA Λ H.toHostRaw) (hostFactsS φ H) hb ha hk w7 w8 hSz hThin hCost hRest hT2
    (principal_chars φ H TT _ _ C ell hE hell) (fun u hu => by
      obtain ⟨v, rfl⟩ := hcov u hu
      exact le_trans (Deduction.ch_top Dd tr Cc Xpp eK K _ ell N TT T2 a w eT eP hId hLed hWin hBN hLX' v)
        (mul_le_mul_of_nonneg_right hExp hBr))
  rw [principal_gmA] at hmain
  have hs := sigA_le Λ φ H TT _ _ C ell hx0 hE hell
  have h1 : Dd.x ^ ((1 : ℝ) / 2 + Dd.ε) ≤ Dd.x ^ ((1 : ℝ) / 2 + (eD + eL + 3 + 3) * Dd.ε) :=
    Real.rpow_le_rpow_of_exponent_le w1 (by nlinarith)
  have h2 : Dd.x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * Dd.ε)
      = Dd.x ^ Dd.ε * Dd.x ^ ((1 : ℝ) / 2 + (eD + eL + 3 + 3) * Dd.ε) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_right (hx₃ _ g3)
    (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2 + (eD + eL + 3 + 3) * Dd.ε))
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (Λ.o : ℝ) by positivity)
  rw [h2]
  linarith

end AlpogePrincipalArithmetic
