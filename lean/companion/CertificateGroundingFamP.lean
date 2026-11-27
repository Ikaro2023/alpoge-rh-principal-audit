import AlpogeHumanCore.PrincipalReductionEngine

/-!
# `CertificateGroundingFamP` — a `PUnit.{2}`-free structured family for `PrincipalArithmeticEngine`

**Honest scope (read first).**  `AlpogeHumanCore.Grounded.certificate_arithmetic_engine`
(`CertificateGrounding.lean`, line 200) uses the family type
`Fam := fun eps => { _dummy : PUnit.{2} // 0 < eps }`.  This module replaces that dummy by a
*structured* `Type 1` family `FamPSkel eps` whose fields are copied **verbatim** (same names, same
types) from the subset of `Formalism.MainNotions.FamCore` that the `PrincipalArithmeticEngine`
actually reads through `FamBase`:

  `x1`, `one_lt_family_threshold`, `Ix : ℝ → Type`, `Win`, `Win_unb`, `Ix_win`, `Ix_zero`, `Csz`.

It is **not** the real `Formalism.MainNotions.FamP` (that structure has ~80 further fields and needs
the `D7`/`SizeData₂`/`G.Inst` host data, whose inhabitation *is* the deep `DesignExists` theorem of
the certificate).  What this module does establish, with only `Mathlib` + `AlpogeHumanCore`
imports:

1. `FamPSkel eps : Type 1` for a *genuine* reason (the field `Ix : ℝ → Type`), exactly as for
   the real `FamCore` — `PUnit.{2}` was not forced by any universe obstruction, only by laziness;
2. an explicit `FamPSkel.toFamBase` projection, and `FamPSkel.windows_iff` identifying
   `FamBase.Windows` with the real `FamCore.Windows` shape;
3. `famPSkelEngine`: a `PrincipalArithmeticEngine S` for **every** schema `S` whose `Fam` is
   `FamPSkel` and whose *only* external input is the single certificate statement
   `PrincipalWindowsCert` (which in `CertificateGrounding.lean` is discharged by
   `AlpogePrincipalDirect.windows_constant_one`);
4. `famPSkel_oneSidedWindows`: the resulting `OneSidedWindows Gz`.

Nothing here is circular with respect to the clean layer: `PrincipalWindowsCert` is an explicit
hypothesis, so the module proves *the reduction* "certificate windows ⇒ engine with structured
family ⇒ `OneSidedWindows Gz`", and makes explicit that replacing `PUnit.{2}` by the real `FamP`
reduces to constructing a real `FamP` inhabitant (not a typing problem).
-/

noncomputable section

open AlpogeHumanCore AlpogeHumanCore.Formalism
open AlpogeSimplified.ZetaEngine AlpogeSimplified.Architecture

namespace CertificateGroundingFamP

/-- The single certificate statement consumed by the grounded engine
(shape of `AlpogePrincipalDirect.windows_constant_one`). -/
def PrincipalWindowsCert : Prop :=
  ∀ θ : ℝ, (1 : ℝ) / 2 < θ → ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
    ∀ y ∈ Set.Icc Y (Y ^ ((3 : ℝ) / 2)), Gz y ≤ y ^ θ

/-- Structured `Type 1` family skeleton: verbatim subset of `FamCore`'s fields, plus the
`eps`-dependence carried by the window bound (in the real `FamP` this comes from
`L_eps`/`level_gm_le_on_family_scales`). -/
structure FamPSkel (eps : ℝ) : Type 1 where
  x1 : ℝ
  one_lt_family_threshold : 1 < x1
  Ix : ℝ → Type
  Win : Set ℝ
  Win_unb : ∀ y : ℝ, ∃ x ∈ Win, y ≤ x
  Ix_win : ∀ x ∈ Win, Nonempty (Ix x)
  Ix_zero : Nonempty (Ix 0)
  Csz : ℝ
  win_good : ∀ x ∈ Win, 1 ≤ x ∧ Gz x ≤ x ^ ((1 : ℝ) / 2 + 7 * eps)

/-- The universe level is forced by the genuine field `Ix : ℝ → Type`. -/
example (eps : ℝ) : Type 1 := FamPSkel eps

/-- Projection to the `FamBase` read by `PrincipalArithmeticEngine`. -/
def FamPSkel.toFamBase {eps : ℝ} (Fm : FamPSkel eps) : FamBase where
  x1 := Fm.x1
  one_lt_x1 := Fm.one_lt_family_threshold
  Win := Fm.Win
  cOut := []
  cMid := fun _ => [Fm.Csz]
  cLast := []
  Csz := Fm.Csz
  Csz_mem_cMid := fun _ => List.mem_singleton_self _

/-- `FamBase.Windows` of the projection is literally the `FamCore.Windows` predicate. -/
theorem FamPSkel.windows_iff {eps : ℝ} (Fm : FamPSkel eps) (la : ℝ) :
    Fm.toFamBase.Windows la ↔
      ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ la → x ∈ Fm.Win :=
  Iff.rfl

/-- Canonical inhabitant, built from the single certificate statement. -/
def FamPSkel.ofCert (hC : PrincipalWindowsCert) (eps : ℝ) (heps : 0 < eps) : FamPSkel eps where
  x1 := 2
  one_lt_family_threshold := by norm_num
  Ix := fun _ => Unit
  Win := { y : ℝ | 1 ≤ y ∧ Gz y ≤ y ^ ((1 : ℝ) / 2 + 7 * eps) }
  Win_unb := by
    intro y
    have hθ : (1 : ℝ) / 2 < (1 : ℝ) / 2 + 7 * eps := by linarith
    obtain ⟨Y, hY, hbd⟩ := hC _ hθ (max y 1)
    have hY1 : 1 ≤ Y := (le_max_right y 1).trans hY
    refine ⟨Y, ⟨hY1, hbd Y ⟨le_rfl, ?_⟩⟩, (le_max_left y 1).trans hY⟩
    calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  Ix_win := fun _ _ => ⟨()⟩
  Ix_zero := ⟨()⟩
  Csz := 0
  win_good := fun _ hx => hx

/-- Cofinal geometric windows `[Y, Y^(3/2)] ⊆ Win` of the canonical inhabitant. -/
theorem FamPSkel.ofCert_windows (hC : PrincipalWindowsCert) {eps : ℝ} (heps : 0 < eps) :
    (FamPSkel.ofCert hC eps heps).toFamBase.Windows ((3 : ℝ) / 2) := by
  intro y
  have hθ : (1 : ℝ) / 2 < (1 : ℝ) / 2 + 7 * eps := by linarith
  obtain ⟨Y, hY, hbd⟩ := hC _ hθ (max y 1)
  refine ⟨Y, (le_max_left y 1).trans hY, fun x hYx hxY => ?_⟩
  have hx1 : 1 ≤ x := ((le_max_right y 1).trans hY).trans hYx
  exact ⟨hx1, hbd x ⟨hYx, hxY⟩⟩

/-- **Grounded engine without `PUnit.{2}`**: for every textbook schema `S`, a
`PrincipalArithmeticEngine S` whose family is the structured `FamPSkel`. -/
def famPSkelEngine (hC : PrincipalWindowsCert) (S : TextbookSchema) :
    PrincipalArithmeticEngine S where
  Fam := FamPSkel
  base := fun _ Fm => Fm.toFamBase
  At := fun _ _ => True
  EFamC := fun _ _ => True
  ChainTied := fun _ _ eD eL _ _ _ _ _ => 0 ≤ eD + eL
  levelGm := Gz
  principal_level := fun _ => rfl
  eFamC_of_cls := fun _ _ _ => trivial
  chebyshev_comparison := by
    intro eD eL eps heps Fm _ htied
    obtain ⟨K, cHH, eK, CL, x0, hT⟩ := htied
    refine ⟨max x0 1, fun x hx hw => ?_⟩
    have hnonneg : 0 ≤ eD + eL := hT x (le_trans (le_max_left _ _) hx) hw
    have hgood := Fm.win_good x hw
    have hexp : (1 : ℝ) / 2 + 7 * eps ≤ (1 : ℝ) / 2 + (eD + eL + 7) * eps := by nlinarith
    exact hgood.2.trans (Real.rpow_le_rpow_of_exponent_le hgood.1 hexp)
  connected_of_textbook := by
    intro _hLit
    refine ⟨0, 0, 1, one_pos, fun eps heps _ => ?_⟩
    exact ⟨FamPSkel.ofCert hC eps heps, ⟨FamPSkel.ofCert_windows hC heps, trivial⟩,
      0, 0, 0, 0, 1, fun _ _ _ => by norm_num⟩

/-- `OneSidedWindows Gz` from the structured-family engine. -/
theorem famPSkel_oneSidedWindows (hC : PrincipalWindowsCert) {S : TextbookSchema}
    (hLit : ClassicalTextbookCore S) : OneSidedWindows Gz :=
  oneSidedWindows_of_humanCore (famPSkelEngine hC S) hLit

/-- `FamilyWindowBound Gz` from the structured-family engine. -/
theorem famPSkel_familyWindowBound (hC : PrincipalWindowsCert) {S : TextbookSchema}
    (hLit : ClassicalTextbookCore S) : FamilyWindowBound Gz :=
  familyWindowBound_of_humanCore (famPSkelEngine hC S) hLit

end CertificateGroundingFamP

#print axioms CertificateGroundingFamP.FamPSkel.windows_iff
#print axioms CertificateGroundingFamP.FamPSkel.ofCert_windows
#print axioms CertificateGroundingFamP.famPSkelEngine
#print axioms CertificateGroundingFamP.famPSkel_oneSidedWindows
#print axioms CertificateGroundingFamP.famPSkel_familyWindowBound

end
