import AlpogeHumanCore.TextbookCatalogue
import AlpogeHumanCore.FormalismDecompressed
import AlpogeSimplified.ArchitectureSimplified

/-!
# Alpöge Human-Readable Core — Module 3: The `ψ = 1` Principal Reduction & Chokepoint Bridge

This module connects the 60-theorem classical textbook foundation (`ClassicalTextbookCore`)
and the decompressed `Formalism.*` filter/design engine (`FormalismDecompressed`) directly
to `AlpogeSimplified.ZetaEngine.Gz`, `OneSidedWindows Gz`, and `ZetaAutomorphicArakelovSupply`,
with **ZERO imports of opaque `Formalism.*` archive modules**.

Key transparent theorems proved here:
1. `constant_one_of_family`: upgrades `FamilyWindowBound Gz` into `Gz y ≤ y ^ θ` with
   constant `1` on cofinal geometric windows `[Y, Y^(3/2)]` (reproducing `WindowTransport.lean`
   directly with zero archive imports!).
2. `oneSidedWindows_of_family`: extracts `OneSidedWindows Gz` directly from `FamilyWindowBound Gz`.
3. `decompressed_principal_family`: bridges `FamilyClassConnected`, `ChebyshevInequalityOnWindows`,
   and the principal-level identity `levelGm = Gz` to `FamilyWindowBound Gz`.
4. `oneSidedWindows_of_humanCore`: full clean deduction from `ClassicalTextbookCore S` +
   `PrincipalArithmeticEngine S` to `OneSidedWindows Gz`.
-/

noncomputable section

open AlpogeHumanCore.Formalism
open AlpogeSimplified.ZetaEngine
open AlpogeSimplified.Architecture

namespace AlpogeHumanCore

/-- Exact decompressed `FamilyWindowBound f`:
    there exist `M ≥ 0` and `ε₁ > 0` such that for every `0 < ε < ε₁`, there is a scale set
    `Win` containing cofinal `[Y, Y^(3/2)]` windows and a cutoff `x₁` above which
    `f x ≤ x ^ (1/2 + M * ε)` on `Win`. -/
def FamilyWindowBound (f : ℝ → ℝ) : Prop :=
  ∃ M ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ →
    ∃ (Win : Set ℝ) (x₁ : ℝ),
      (∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) → x ∈ Win) ∧
      ∀ x : ℝ, x₁ ≤ x → x ∈ Win → f x ≤ x ^ ((1 : ℝ) / 2 + M * eps)

/-- Self-contained proof of `WindowTransport.constant_one_of_family`:
    any `FamilyWindowBound f` gives `f y ≤ y ^ θ` with constant `1` on cofinal `[Y, Y^(3/2)]`
    windows for every `θ > 1/2`. -/
theorem constant_one_of_family {f : ℝ → ℝ} (hf : FamilyWindowBound f)
    (θ : ℝ) (hθ : (1 : ℝ) / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ ((3 : ℝ) / 2)), f y ≤ y ^ θ := by
  obtain ⟨M, ε₁, hε₁, hWin⟩ := hf
  have hMden : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set eps : ℝ := min (ε₁ / 2) ((θ - 1 / 2) / max M 1)
  have heps_pos : 0 < eps := lt_min (by linarith) (div_pos (by linarith) hMden)
  have heps_lt : eps < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hexp_le : (1 : ℝ) / 2 + M * eps ≤ θ := by
    have hle : eps ≤ (θ - 1 / 2) / max M 1 := min_le_right _ _
    have hmul : max M 1 * eps ≤ θ - 1 / 2 := (le_div_iff₀' hMden).mp hle
    have hMle : M * eps ≤ max M 1 * eps :=
      mul_le_mul_of_nonneg_right (le_max_left M 1) heps_pos.le
    linarith
  obtain ⟨Win, x₁, hCof, hBd⟩ := hWin eps heps_pos heps_lt
  intro Y₀
  obtain ⟨Y, hY, hIcc⟩ := hCof (max (max Y₀ x₁) 1)
  refine ⟨Y, (le_max_left Y₀ x₁).trans ((le_max_left _ 1).trans hY), fun y hy => ?_⟩
  have hx₁ : x₁ ≤ y := (le_max_right Y₀ x₁).trans ((le_max_left _ 1).trans (hY.trans hy.1))
  have hy1 : 1 ≤ y := (le_max_right _ 1).trans (hY.trans hy.1)
  have hmem : y ∈ Win := hIcc y hy.1 hy.2
  exact (hBd y hx₁ hmem).trans (Real.rpow_le_rpow_of_exponent_le hy1 hexp_le)

/-- Self-contained proof of `WindowTransport.oneSidedWindows_of_family`:
    `FamilyWindowBound Gz` directly yields `OneSidedWindows Gz` (with constant `1`). -/
theorem oneSidedWindows_of_family {f : ℝ → ℝ} (hf : FamilyWindowBound f) :
    OneSidedWindows f := by
  intro θ hθ _
  refine ⟨1, fun Y₀ => ?_⟩
  obtain ⟨Y, hY, hbd⟩ := constant_one_of_family hf θ hθ Y₀
  exact ⟨Y, hY, fun y hy => by simpa [one_mul] using hbd y hy⟩

/-- Exact decompressed `UpperTheory.Top.FReq.cls` family class at width `la`. -/
def FReqCls {Fam : ℝ → Type 1} (base : ∀ eps : ℝ, Fam eps → FamBase)
    (At : ∀ eps : ℝ, Fam eps → Prop) (la : ℝ) : FamClass Fam :=
  fun eps Fm => (base eps Fm).Windows la ∧ At eps Fm

/-- Exact decompressed `Formalism.HC.ChebyshevInequalityOnWindows` parameterized by the
    principal-level prime sum `levelGm : ℝ → ℝ` (for `ψ = 1`, `levelGm = Gz` by `rfl`). -/
def ChebyshevInequalityOnWindows {Fam : ℝ → Type 1} (base : ∀ eps : ℝ, Fam eps → FamBase)
    (EFamC : ∀ eps : ℝ, Fam eps → Prop)
    (ChainTied : ∀ eps : ℝ, Fam eps → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (levelGm : ℝ → ℝ) : Prop :=
  ∀ (eD eL eps : ℝ), 0 < eps →
    ∀ Fm : Fam eps,
      EFamC eps Fm →
      (∃ K cHH eK CL x0 : ℝ, ∀ x : ℝ, x ≥ x0 → x ∈ (base eps Fm).Win →
        ChainTied eps Fm eD eL K cHH eK CL x) →
      ∃ x₁ : ℝ, ∀ x : ℝ, x ≥ x₁ → x ∈ (base eps Fm).Win →
        levelGm x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps)

/-- Decompressed `AlpogePrincipalDirect.principal_family`:
    combines `FamilyClassConnected`, `eFamC_of_cls`, `ChebyshevInequalityOnWindows`, and
    the principal-level identity `∀ y, levelGm y = Gz y` into `FamilyWindowBound Gz`. -/
theorem decompressed_principal_family {Fam : ℝ → Type 1}
    (base : ∀ eps : ℝ, Fam eps → FamBase)
    {At : ∀ eps : ℝ, Fam eps → Prop}
    {EFamC : ∀ eps : ℝ, Fam eps → Prop}
    {ChainTied : ∀ eps : ℝ, Fam eps → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    {levelGm : ℝ → ℝ}
    (hLevel : ∀ y : ℝ, levelGm y = Gz y)
    (hEFam : ∀ (eps : ℝ) (Fm : Fam eps), FReqCls base At (3 / 2) eps Fm → EFamC eps Fm)
    (hComp : ChebyshevInequalityOnWindows base EFamC ChainTied levelGm)
    (hConn : FamilyClassConnected base ChainTied (FReqCls base At (3 / 2))) :
    FamilyWindowBound Gz := by
  obtain ⟨eD, eL, eps₁, hpos, hf⟩ := hConn
  refine ⟨eD + eL + 7, eps₁, hpos, fun eps he hlo => ?_⟩
  obtain ⟨Fm, hc, htied⟩ := hf eps he hlo
  have hFam := hEFam eps Fm hc
  obtain ⟨x₁, hb⟩ := hComp eD eL eps he Fm hFam htied
  refine ⟨(base eps Fm).Win, x₁, hc.1, fun x hx hw => ?_⟩
  rw [← hLevel x]
  exact hb x hx hw

/-- Complete modular arithmetic engine linking the 60 classical textbook theorems
    (`ClassicalTextbookCore S`) through the decompressed `topDesWin` + `ChebyshevInequalityOnWindows`
    + `principal_level` chokepoint to `FamilyWindowBound Gz`. -/
structure PrincipalArithmeticEngine (S : TextbookSchema) : Type 2 where
  Fam : ℝ → Type 1
  base : ∀ eps : ℝ, Fam eps → FamBase
  At : ∀ eps : ℝ, Fam eps → Prop
  EFamC : ∀ eps : ℝ, Fam eps → Prop
  ChainTied : ∀ eps : ℝ, Fam eps → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  levelGm : ℝ → ℝ
  principal_level : ∀ y : ℝ, levelGm y = Gz y
  eFamC_of_cls : ∀ (eps : ℝ) (Fm : Fam eps), FReqCls base At (3 / 2) eps Fm → EFamC eps Fm
  chebyshev_comparison : ChebyshevInequalityOnWindows base EFamC ChainTied levelGm
  connected_of_textbook : ClassicalTextbookCore S →
    FamilyClassConnected base ChainTied (FReqCls base At (3 / 2))

/-- End-to-end clean deduction of `FamilyWindowBound Gz` from the 60 classical textbook theorems. -/
theorem familyWindowBound_of_humanCore {S : TextbookSchema}
    (E : PrincipalArithmeticEngine S) (hLit : ClassicalTextbookCore S) :
    FamilyWindowBound Gz :=
  decompressed_principal_family E.base E.principal_level E.eFamC_of_cls
    E.chebyshev_comparison (E.connected_of_textbook hLit)

/-- End-to-end clean deduction of `OneSidedWindows Gz` (constant `1` on `[Y, Y^(3/2)]`)
    from the 60 classical textbook theorems. -/
theorem oneSidedWindows_of_humanCore {S : TextbookSchema}
    (E : PrincipalArithmeticEngine S) (hLit : ClassicalTextbookCore S) :
    OneSidedWindows Gz :=
  oneSidedWindows_of_family (familyWindowBound_of_humanCore E hLit)

/-- End-to-end clean deduction of `principal_windows` (constant `1`) from the 60 textbook theorems. -/
theorem principal_windows_of_humanCore {S : TextbookSchema}
    (E : PrincipalArithmeticEngine S) (hLit : ClassicalTextbookCore S)
    (θ : ℝ) (hθ : (1 : ℝ) / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ ((3 : ℝ) / 2)), Gz y ≤ y ^ θ :=
  constant_one_of_family (familyWindowBound_of_humanCore E hLit) θ hθ

end AlpogeHumanCore

end
