import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.TopCovolSlim2Use
import Development.WeilBound.CoreStatements.ResolutionCharZero.PlugResK

/-!
# A1: the Hironaka leaves 1 and 2 can be removed at the `principal_connected` interface

`topCovolSlim2_use_without_res` is `SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt`
(the `hX` input of `AlpogePrincipalDirect.principal_connected`, PrincipalDirect.lean:453-468) with its
first two arguments -- `ResolutionCharZero` and `PrincipalisationCharZero` -- deleted.
The body is the archive's own body with `deep_slim_use h₁ h₂ …` replaced by a call that feeds
`PositivityTheory.ResPlug.FromRes.resK` directly.
-/

set_option synthInstance.maxHeartbeats 200000

section
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Indef.Tree Formalism.IndefR.Obj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] GlobalTheory.CompHt.fintypePsi

namespace ClaudeAutopsy

open PositivityTheory.HtPt.Ah in
theorem deep_slim_use_of_resK'
    (hPL : GlobalTheory.CompanionTheory.Hypotheses₂.PoincareLelongInv)
    (hU : PositivityTheory.MbHsUse.HSUse)
    (hBig : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement)
    (hF : HT.FarguesExact) (hZ : GR.ZarhinStatement) (hN : Pub.NefRR) : Plug.DeepStR :=
  Plug.deepStR_of_use
    (Pub.arithIntersectionSystem_of_poincareLelong_resK
      (Tw.Main.poincareLelong_of_inv PositivityTheory.ResPlug.FromRes.resK hPL)
      PositivityTheory.ResPlug.FromRes.resK)
    hU hBig PositivityTheory.ResPlug.FromRes.resK
    GlobalTheory.CompanionTheory.SAH.semiAbelianHomExtension
    (GlobalTheory.CompanionTheory.Relay.hodge_tate_of_fargues_exact hF)
    GlobalTheory.CompanionTheory.Gaga.gagaSections quot hZ hN

set_option maxHeartbeats 1000000 in
theorem topCovolSlim2_use_without_res : GlobalTheory.CompanionTheory.Hypotheses₂.PoincareLelongInv → PositivityTheory.MbHsUse.HSUse → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → HT.FarguesExact → GR.ZarhinStatement → Pub.NefRR → GlobalTheory.Published.SiegelToroidalIntegral → GlobalTheory.Published.ToroidalForFanKS → GlobalTheory.Published.SemiAbelianLieSeminegative → GlobalTheory.Published.PointSeparationPair → GlobalTheory.Published.ArDegree → _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → GlobalTheory.Published.GrothendieckDeformation → _root_.GlobalTheory.CovTop.CovolumeBoundOfX :=
  fun hPL hU hBig hFar hZar hRR hS hK hN hSep hDeg hP hGD =>
    have hX : GlobalTheory.CovTop.HypothesesX := ⟨hK, hN, GlobalTheory.GreenBridge.green_of_regular GlobalTheory.greenRegularCharacters_holds, hSep, _root_.FubiniStudyChowHeightFormula₂.fubiniStudy_chowHeight_formula hP⟩
    have hF := PositivityTheory.Prw.toroidalChartsForFan_of hK
    have hH : GlobalTheory.CovHt.HypothesesH := ⟨hS, hF, GlobalTheory.Published.toroidalCharts_of_siegel_of_forFan hS hF, hDeg⟩
    _root_.SelfIntersectionVolumeEstimates.topCovolG_alt_alt ⟨_root_.ChowFormHeightComparison₂.chow_form_height_comparison, _root_.PositivityTheory.Xj7N.small_sections_injective (GlobalTheory.CompanionTheory.Ar.Rec.exists_nonvanishing_of_toroidal hH.sieg hX.ks)⟩ hX hP hH hGD ⟨hP.q6, hP.q8, hP.q13, hP.q7, hP.q10, GlobalTheory.Published.chowFormIntExists_holds, ChowFormCompatibility.chow_form_hyperplane_section, hP.q12⟩
      (deep_slim_use_of_resK' hPL hU hBig hFar hZar hRR)

end ClaudeAutopsy
end

#print axioms ClaudeAutopsy.topCovolSlim2_use_without_res
