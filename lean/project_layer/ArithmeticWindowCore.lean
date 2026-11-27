import ArchivePrincipal
import WindowTransport
import Development.AutomorphicArithmetic.CharacterBoxes.ZeroFreeAllOfTopG

noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX
open UpperTheory.Top
open AlpogeSimplified.ZetaEngine

namespace AlpogeArchive

/-- Only the principal character and a single width of windows are used. -/
theorem family_of_top_and_host (hTop : TopG)
    (hHost : HostExW (3 / 2) (GChi PChar.one).req) : FamilyWindowBound Gz := by
  let la : ℝ := 3 / 2
  obtain ⟨eD, eL, eps₁, hpos, hf⟩ :=
    hTop la (GChi PChar.one) (by norm_num [la]) hHost (hypV_of_cls PChar.one la)
  refine ⟨eD + eL + 7, eps₁, hpos, ?_⟩
  intro eps he hlo
  obtain ⟨Fm, hc, htied⟩ := hf eps he hlo
  have hFam := eFamC_of_cls PChar.one la Fm hc
  obtain ⟨x₁, hb⟩ := UpperTheory.Comparison₂.level_gm_le_on_family_scales
    (Level.cyc PChar.one) eD eL eps he Fm hFam htied
  refine ⟨Fm.toFamCore.Win, x₁, hc.1, ?_⟩
  intro x hx hs
  rw [← principal_level]
  exact hb x hx hs

end AlpogeArchive

#print axioms AlpogeArchive.family_of_top_and_host
