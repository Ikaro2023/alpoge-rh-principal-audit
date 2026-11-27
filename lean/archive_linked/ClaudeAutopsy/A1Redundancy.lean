import Development.WeilBound.CoreStatements.AutomorphicKernels.MoriwakiBigness.HilbertSamuelApplications.AhSlimU
import Development.WeilBound.CoreStatements.ResolutionCharZero.PlugResK

/-!
# Machine-checked companion to the A1 (Hironaka) autopsy

Two of the four Hironaka entry leaves of `PrincipalDirect.principal_connected`,

* `PositivityTheory.Resplug.ResolutionBlowup.resolutionCharZero`        (`ResolutionCharZero`)
* `PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_closed`
                                                                         (`PrincipalisationCharZero`)

are consumed ONLY to re-derive `ResKStatement` (`PositivityTheory.HtPt.Ah.resK`), which the archive
proves independently as `PositivityTheory.ResPlug.FromRes.resK` (the fourth leaf).
`deep_slim_use_of_resK` re-proves the conclusion of `PositivityTheory.HtPt.Ah.deep_slim_use`
with both hypotheses removed.  (The Hironaka core itself stays: `FromRes.resK` needs it.)
-/

namespace ClaudeAutopsy

open GlobalTheory.CompanionTheory.Ar PositivityTheory.HtPt.Ah

/-- `deep_slim_use` without `ResolutionCharZero` and `PrincipalisationCharZero`. -/
theorem deep_slim_use_of_resK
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

/-- The two statements are the same Prop, so the swap is type-exact. -/
example (h₁ : GlobalTheory.CompanionTheory.Hypotheses₂.ResolutionCharZero)
    (h₂ : GlobalTheory.CompanionTheory.Hypotheses₂.PrincipalisationCharZero) :
    ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement := PositivityTheory.HtPt.Ah.resK h₁ h₂

example : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement :=
  PositivityTheory.ResPlug.FromRes.resK

end ClaudeAutopsy

#check @PositivityTheory.HtPt.Ah.deep_slim_use
#check @ClaudeAutopsy.deep_slim_use_of_resK
#print axioms ClaudeAutopsy.deep_slim_use_of_resK
