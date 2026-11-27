import PrincipalHost
import PrincipalCountWindow
import PrincipalSp4II
import Reduction
import ArchivePrincipal
import WindowTransport
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TopMainZj
import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.GaloisRepresentationsOfThetaLift
import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.ThetaParseval.ThetaKernels.TLiftK
import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.SiegelEisensteinSecondTermHypotheses
import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.TopCovolSlim2Use
import Development.WeilBound.CoreStatements.ResolutionCharZero.PlugResK

noncomputable section
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC UpperTheory.Top
open AlpogeSimplified.ZetaEngine AlpogeArchive

namespace AlpogePrincipalDirect

private theorem principal_row : UpperTheory.GalStar.Row0b UpperTheory.Gal.Int.recT :=
  UpperTheory.Gal.Int.galoisRepresentations_of_thetaLift UpperTheory.TP.K.tLiftK

private theorem siegel_klingen_deligne_ribet_of_literature : GlobalTheory.Published.SiegelKlingenDeligneRibet :=
  PositivityTheory.Prw.siegelKlingenDeligneRibet_of PositivityTheory.Prw.siegelKlingen_holds (_root_.PositivityTheory.PfDRL.deligneRibet)

private theorem join_out_of_literature : GlobalTheory.Mem.LiteralAutomorphy.JoinOut :=
  GlobalTheory.JoinFun.joinOut_of_five (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.ellipticMainTheoremCM) (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.hilbertClassFieldJ) (siegel_klingen_deligne_ribet_of_literature) (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.partialZetaFunctionalEquation) (_root_.GlobalTheory.CompanionTheory.HeckeFE.heckeTateFunctionalEquation)

private theorem ar_calc_of_literature : GlobalTheory.Published.ArCalc :=
  GlobalTheory.ArithmeticHeightTower.ArakelovDirectHeights.arCalc_direct PositivityTheory.Tls2.Pl.poincareLelong PositivityTheory.ResPlug.FromRes.resK

private theorem ar_degree_of_literature : GlobalTheory.Published.ArDegree :=
  PositivityTheory.Prw.arDegree_of (GlobalTheory.Published.CycleHeights.heightProjection (GlobalTheory.ArithmeticHeightTower.ArakelovDirectHeights.cycleHeights_direct PositivityTheory.Tls2.Pl.poincareLelong PositivityTheory.ResPlug.FromRes.resK)) PositivityTheory.Tls2.Chern2.chernDegreeComplex

private theorem arith_hilbert_samuel_of_literature : GlobalTheory.Published.ArithHilbertSamuel :=
  GlobalTheory.arithHilbertSamuel_of_principalisation (_root_.PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed)

private theorem base_change_isobaric : GlobalTheory.Published.BaseChangeIsobaricTransfer :=
  UpperTheory.BaseChangeIdentities.baseChangeN

private theorem base_change_definite_unitary_group_of_literature : GlobalTheory.Published.BaseChangeDefiniteUnitaryGroup :=
  UpperTheory.BaseChangeIdentities.definiteN_of (base_change_isobaric)

private theorem bhatt_scholze_crystalline_lattices_of_literature : GlobalTheory.Published.BhattScholzeCrystallineLattices :=
  (GlobalTheory.bhattScholze_coeff (_root_.GlobalTheory.BSP.bhattScholzeIntegral))

private theorem ess_square_integrable_segments_of_literature : GlobalTheory.Published.EssSquareIntegrableSegments :=
  PositivityTheory.Exh.essSquareIntegrableSegments_of_seg (PositivityTheory.RgGu.segmentRepresentation)

private theorem pair_u_of_literature : _root_.UpperTheory.GalS.PairUAlt :=
  _root_.UpperTheory.GalS.field_of_starFull_alt (_root_.UpperTheory.Zero.LLC.recTExists) (_root_.DiscreteGroups.sglob.LConv.localConverseGL) (PositivityTheory.Exh.langlandsExhaustionGL_of_seg (PositivityTheory.RgGu.segmentRepresentation)) principal_row

private theorem depth_zero_induction_of_literature : GlobalTheory.Published.DepthZeroInduction :=
  (GlobalTheory.DepthZeroPass.depthZeroInduction (GlobalTheory.CompanionTheory.GeoLink.geometricLemma) (GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness) (UpperTheory.Lit.Mix.polynomialRing))

private theorem tempered_product_of_square_integrable_of_literature : GlobalTheory.Published.TemperedProductOfSquareIntegrable :=
  UpperTheory.Lit.Cas.temperedProduct (GlobalTheory.CompanionTheory.GeoLink.geometricLemma) (GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness) (_root_.PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top) (_root_.PositivityTheory.Tls2.BZGL.standardFunctorsFiniteLength_top) (_root_.GlobalTheory.langlandsExhaustionGL_holds) (GlobalTheory.standardCosocleGL_holds) (_root_.GlobalTheory.langlandsMultisegments_outright) (ess_square_integrable_segments_of_literature)

private theorem cusp_trace_class_of_literature : GlobalTheory.Published.CuspTraceClass :=
  PositivityTheory.Prw.cuspTraceClass_of PositivityTheory.Prw.dixmierMalliavinFactorisation_holds

private theorem cycle_heights_of_literature : GlobalTheory.Published.CycleHeights :=
  GlobalTheory.ArithmeticHeightTower.ArakelovDirectHeights.cycleHeights_direct PositivityTheory.Tls2.Pl.poincareLelong PositivityTheory.ResPlug.FromRes.resK

private theorem doubling_method : GlobalTheory.Published.DoublingMethodLocalZetaIntegrals :=
  ResidueKilled.dm_of_two (GlobalTheory.RapidDecay.cuspRapidDecay) (_root_.PositivityTheory.RgEis.Sp.Hd.siegelEisensteinContinuation) trivial

private theorem flath_factorisation_of_literature : GlobalTheory.Published.FlathFactorisation :=
  PositivityTheory.Prw.flathFactorisation_of (_root_.CompanionTheory.Rg.Fl.B.flathTensorProduct) (_root_.CompanionTheory.Rg.Fl.B.unitaryIrreducibleAdmissible)

private theorem cusp_u_of_literature : _root_.UpperTheory.GalS.CuspUAlt :=
  (_root_.UpperTheory.GalS.bridgeStar_alt (_root_.UpperTheory.Gal.AbelianGaloisNormality.gk_holds)).2 (pair_u_of_literature)

private theorem green_series_st_of_literature : GlobalTheory.Published.GreenSeriesSt :=
  PositivityTheory.Prw.greenSeriesSt_of PositivityTheory.Stage1.PM.greenCuspidal

private theorem grothendieck_messing_of_literature : GlobalTheory.Published.GrothendieckMessing :=
  GlobalTheory.Published.GrothendieckDeformation.grothendieckMessing (_root_.GlobalTheory.HTFirstOrderIso.gd)

private theorem hecke_l_adic_parameter_above_of_literature : _root_.GlobalTheory.Published.HeckeLAdicParameterAboveAlt :=
  (_root_.GlobalTheory.heckeLAdicParameterAbove_of_algebraicCharacterWD_alt (_root_.UpperTheory.Gal.Int.Inp.alg))

private theorem kawamata_viehweg_of_literature : GlobalTheory.Published.KawamataViehweg :=
  GlobalTheory.KVFromPair.kawamataViehweg_of_nadelVanishingPair (GlobalTheory.nefNumerics_outright) (And.left (NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor))

private theorem landherr_st_of_literature : GlobalTheory.Published.LandherrSt :=
  (GlobalTheory.QNorm.landherr_and_landherrSt).2

private theorem carU_local_global_of_literature : _root_.UpperTheory.GalS.CarUAlt :=
  (_root_.UpperTheory.GalS.ofDual_star_alt (PositivityTheory.PRW.GKD.gelfandKazhdanDual_of_multiplicityOne (_root_.GlobalTheory.JSW.jacquetShalikaRigidity_holds) (_root_.UpperTheory.V.Af.cuspMultOneGL) GlobalTheory.CompanionTheory.CuspFinGL.cuspFormsBoundedGL) principal_row)

private theorem carU_above_l_of_literature : _root_.UpperTheory.GalS.CarUAlt :=
  (_root_.UpperTheory.GalS.carU_of_finite_gl_recT (UpperTheory.V.Af.formsFiniteGL) (_root_.UpperTheory.Zero.LLC.recTExists) (carU_local_global_of_literature))

private theorem rallis_inner_product_convergent_of_literature : GlobalTheory.Published.RallisInnerProductConvergent :=
  UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm (doubling_method) (UpperTheory.Lit.Sw47.convergent) (_root_.PositivityTheory.Rg.Sw.Glob.wtc)

private theorem ray_character_artin_of_literature : GlobalTheory.Published.RayCharacterArtin :=
  GlobalTheory.Published.GlobalArtinReciprocity.rayCharacterArtin (CompanionTheory.FamInh.globalArtin)

private theorem regular_algebraic_purity_of_literature : GlobalTheory.Published.RegularAlgebraicPurity :=
  (GlobalTheory.regularAlgebraicPurity_of_clozel (_root_.PositivityTheory.Lit1.ClozelPurity.clozelPurity) (PositivityTheory.Rg.Cz.clozelCohomological))

private theorem siegel_eisenstein_simple_pole : GlobalTheory.Published.UnusedSlot72 :=
  trivial

private theorem square_integrable_segment_of_literature : GlobalTheory.Published.SquareIntegrableSegment :=
  PositivityTheory.Prw.squareIntegrableSegment_of (ess_square_integrable_segments_of_literature)

private theorem totally_disjoint_product_irreducible_of_literature : GlobalTheory.Published.TotallyDisjointProductIrreducible :=
  PositivityTheory.SlGl.totallyDisjointProductIrreducible_of_parts (GlobalTheory.geometricLemma_of_filtration PositivityTheory.Prw.bernsteinZelevinskyFiniteness_holds PositivityTheory.Geo.geometricLemmaFiltration) (PositivityTheory.RgGu.segmentRepresentation) (PositivityTheory.Groth.grothendieckRingPolynomial_of_seg (PositivityTheory.RgGu.segmentRepresentation))

private theorem unlinked_product_irreducible_of_literature : GlobalTheory.Published.UnlinkedProductIrreducible :=
  (GlobalTheory.TotDisjUnlinked.main (totally_disjoint_product_irreducible_of_literature))

private theorem vol_ge_of_literature : GlobalTheory.Published.VolGe :=
  GlobalTheory.VolBr.volGe_of_hilbertSamuel (arith_hilbert_samuel_of_literature) (ar_calc_of_literature) (_root_.GlobalTheory.nefNumerics_outright)

private theorem vol_nef_of_literature : GlobalTheory.Published.VolNef :=
  GlobalTheory.Published.ArithHilbertSamuel.volNef (arith_hilbert_samuel_of_literature)

private theorem zarhin_statement : GlobalTheory.CompanionTheory.Ar.GR.ZarhinStatement :=
  PositivityTheory.HtPt.Narrow.zarhin (_root_.GlobalTheory.dualAbelianScheme)

private theorem theta_integrals_agree_and_local_matching_of_literature : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching :=
  PositivityTheory.ThKR.theoremK_head2 (_root_.PositivityTheory.RgEis.Hd.eisBL) (_root_.PositivityTheory.SiegelWeilFormula.Fin.siegelWeilStd)

private theorem greenberg_wiles_of_literature : ReciprocityTheory.Gal.GreenbergWiles :=
  UpperTheory.Lit.greenbergWiles (PositivityTheory.Lit1.PTN.poitouTateNormalised_holds) (PositivityTheory.Lit1.GEN.globalEulerChar_full) (GlobalTheory.LocalDualityAll.localTateDuality) (GlobalTheory.CompanionTheory.Hypotheses₂.LocalEuler.localEulerChar_holds) (GlobalTheory.CompanionTheory.Hypotheses₂.localFiniteness)

private theorem siegelWeilU_unitary_convergent_of_literature : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent :=
  GlobalTheory.CompanionTheory.SW.siegelWeilUnitaryConvergent

private theorem literature_local : _root_.GlobalTheory.Mem.LiteralAutomorphy.LocalRepresentationTheoryHypothesesAlt :=
  _root_.GlobalTheory.Mem.LiteralAutomorphy.LocalRepresentationTheoryHypothesesAlt.mk
    (bz := (GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness))
    (bern := (PositivityTheory.RgUd.All.bernsteinUnitaryProductIrreducible))
    (geo := (_root_.GlobalTheory.CompanionTheory.GeoLink.geometricLemma))
    (zel := (UpperTheory.Lit.Mix.polynomialRing))
    (disj := (totally_disjoint_product_irreducible_of_literature))
    (mp := (_root_.GlobalTheory.CompanionTheory.MoyPrasadTop.moyPrasadJacquetIso))
    (temp := (tempered_product_of_square_integrable_of_literature))
    (seg := (ess_square_integrable_segments_of_literature))
    (sq := (square_integrable_segment_of_literature))
    (gen := (_root_.GlobalTheory.RgGu.Holds.genericUnlinkedGL_holds))
    (multi := (GlobalTheory.langlandsMultisegments_outright))
    (exh := (GlobalTheory.langlandsExhaustionGL_holds))
    (cos := (GlobalTheory.standardCosocleGL_holds))
    (llc := (UpperTheory.Zero.LLC.recTExists))
    (conv := (DiscreteGroups.sglob.LConv.localConverseGL))
    (dzi := (depth_zero_induction_of_literature))
    (brauer := (_root_.GlobalTheory.BrauerZero.brauerDegreeZero))
    (chev := (_root_.GlobalTheory.Published.chevalleyUnits'))
    (green := (GlobalTheory.greenRegularCharacters_holds))

private theorem literature_automorphy : _root_.GlobalTheory.Mem.LiteralAutomorphy.GlobalAutomorphicGaloisHypotheses' :=
  _root_.GlobalTheory.Mem.LiteralAutomorphy.GlobalAutomorphicGaloisHypotheses'.mk
    (decay := (GlobalTheory.RapidDecay.cuspRapidDecay))
    (hc := (PositivityTheory.RgHf.harishChandraFinite))
    (fin := (UpperTheory.V.Af.formsFiniteGL))
    (js := (PositivityTheory.AdelicQuotientData.jacquetShalika))
    (cusp := (_root_.UpperTheory.V.Af.cuspSpectrumGL))
    (bc := (base_change_isobaric))
    (gk := (UpperTheory.Gal.AbelianGaloisNormality.gk_holds))
    (gal := (pair_u_of_literature))
    (car := principal_row)
    (pur := (PositivityTheory.Lit1.ClozelPurity.clozelPurity))
    (coh := (PositivityTheory.Rg.Cz.clozelCohomological))
    (art := (CompanionTheory.FamInh.globalArtin))
    (ray := (PositivityTheory.Stage1.PM.rayClassFieldSt))
    (chA := (UpperTheory.Gal.Int.Inp.hk))
    (chW := (UpperTheory.Gal.Int.Inp.alg))
    (berger := (GlobalTheory.deRham_potentiallySemistable))

private theorem literature_cohomology : GlobalTheory.Mem.LiteralAutomorphy.LitCoh :=
  GlobalTheory.Mem.LiteralAutomorphy.LitCoh.mk
    (pt := (_root_.PositivityTheory.Lit1.PTN.poitouTateNormalised_holds))
    (lf := (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.localFiniteness))
    (lt := (_root_.GlobalTheory.LocalDualityAll.localTateDuality))
    (le := (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.LocalEuler.localEulerChar_holds))
    (gf := (_root_.PositivityTheory.Lit1.GF.globalFiniteness))
    (ge := (_root_.PositivityTheory.Lit1.GEN.globalEulerChar_full))
    (uo := (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.unramifiedOrthogonality))
    (gw := (greenberg_wiles_of_literature))
    (lfK := (_root_.CompanionTheory.LocalTateOrthogonality.Gcoh.top_locfin))
    (ltK := (_root_.CompanionTheory.LocalTateOrthogonality.Gcoh.top_tate))
    (leK := (_root_.CompanionTheory.LocalTateOrthogonality.Gcoh.top_euler))
    (bk := (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.BK.blochKatoLocal))

private theorem literature_nonexistence : _root_.GlobalTheory.Mem.LiteralAutomorphy.NonEndoscopicHypothesesAlt :=
  _root_.GlobalTheory.Mem.LiteralAutomorphy.NonEndoscopicHypothesesAlt.mk
    (loc := (literature_local))
    (aut := (literature_automorphy))
    (coh := (literature_cohomology))
    (join := (join_out_of_literature))
    (fe := (GlobalTheory.CompanionTheory.HeckeFE.heckeTateFunctionalEquation))

private theorem published_results_analytic : GlobalTheory.NRows.GeometricGaloisRepCompatibility :=
  GlobalTheory.NRows.GeometricGaloisRepCompatibility.mk
    (weil := (GlobalTheory.weilRepresentationUnitaryPair))
    (ds := (CompanionTheory.RgDs.B.discreteSeriesExists))
    (ana := (GlobalTheory.CompanionTheory.Hypotheses₂.harishChandra_analyticity_density))
    (dsc := (CompanionTheory.RgExh.discreteSeriesClassification))
    (trc := (cusp_trace_class_of_literature))
    (dm := (CompanionTheory.DM.dixmierMalliavinFactorisation_holds))
    (flath := (flath_factorisation_of_literature))
    (sw := (UpperTheory.Lit.Sw47.weilUnitary))
    (dbl := (doubling_method))
    (udbl := (GlobalTheory.UnramDoublingProof.unramifiedDoublingGL))
    (hl := (_root_.GlobalTheory.Published.HeckeLPartialContinuation_holds))
    (ht := (_root_.GlobalTheory.HtCardProof.htCard))

private theorem published_results_local : GlobalTheory.NLink.Hypotheses₂ :=
  GlobalTheory.NLink.Hypotheses₂.mk
    (font := (_root_.GlobalTheory.MemLoc.fontaineBcris))
    (artin := (CompanionTheory.FamInh.globalArtin))
    (bk := (GlobalTheory.CompanionTheory.Hypotheses₂.BK.blochKatoLocal))
    (tate := (CompanionTheory.LocalTateOrthogonality.Gcoh.top_tate))
    (euler := (CompanionTheory.LocalTateOrthogonality.Gcoh.top_euler))
    (fin := (CompanionTheory.LocalTateOrthogonality.Gcoh.top_locfin))
    (bs := (GlobalTheory.BSP.bhattScholzeIntegral))

private theorem published_results_eigen : _root_.GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses :=
  _root_.GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses.mk
    (clozelCohomological := (_root_.PositivityTheory.Rg.Cz.clozelCohomological))
    (greenCuspidal := (_root_.PositivityTheory.GreenCharacters.greenCuspidal))
    (heckeLAdicCharacter := (_root_.PositivityTheory.Stage1.PM.heckeLAdicCharacter))
    (chebotarevDegreeOne := (_root_.GlobalTheory.Published.chebotarevDegreeOne'))
    (galoisRepOfPolarizedCuspidal := (cusp_u_of_literature))
    (baseChangeDefiniteUnitary := (base_change_definite_unitary_group_of_literature))
    (bhattScholzeCrystallineLattices := (bhatt_scholze_crystalline_lattices_of_literature))
    (heckeLAdicCharacterAbove := (_root_.UpperTheory.Gal.Int.Inp.hk))
    (cuspRapidDecay := (_root_.GlobalTheory.RapidDecay.cuspRapidDecay))
    (weilSiegelFormulaUnitary := (_root_.UpperTheory.Lit.Sw47.weilUnitary))
    (siegelWeilUnitaryConvergent := (_root_.UpperTheory.Lit.Sw47.convergent))
    (doublingMethod := (doubling_method))
    (unramifiedDoublingGL := (_root_.GlobalTheory.UnramDoublingProof.unramifiedDoublingGL))
    (bernsteinZelevinskyFiniteness := (_root_.GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness))
    (formalDegreeCompactDual := (_root_.PositivityTheory.RgFd.B.formalDegreeCompactDual))
    (geometricLemmaFiltration := (_root_.CompanionTheory.Geo.geometricLemmaFiltration))
    (globalArtinReciprocity := (_root_.CompanionTheory.FamInh.globalArtin))
    (harishChandraFinite := (_root_.PositivityTheory.RgHf.harishChandraFinite))
    (greenRegularCharacters := (_root_.GlobalTheory.greenRegularCharacters_holds))
    (zelevinskyPolynomialRing := (_root_.UpperTheory.Lit.Mix.polynomialRing))
    (rayClassFieldSt := (_root_.PositivityTheory.Stage1.PM.rayClassFieldSt))
    (discreteSeriesCover := (_root_.CompanionTheory.RgExh.discreteSeriesCover))
    (harishChandraModules := (_root_.GlobalTheory.HcPort.print_harishChandraModules))
    (casselmanWallach := (_root_.PositivityTheory.CWB.casselmanWallach))
    (weilRepresentationUnitaryPair := (_root_.GlobalTheory.weilRepresentationUnitaryPair))
    (discreteSeriesExists := (_root_.CompanionTheory.RgDs.B.discreteSeriesExists))
    (discreteSeriesClassification := (_root_.CompanionTheory.RgExh.discreteSeriesClassification))
    (strongApproxSU := (_root_.GlobalTheory.StrongApproxSUProof.strongApproxSU))
    (siegelWeilUnitaryConvergent2 := (siegelWeilU_unitary_convergent_of_literature))
    (harishChandraAnalyticity := (_root_.GlobalTheory.CompanionTheory.Hypotheses₂.harishChandra_analyticity_density))
    (cuspTraceClass := (cusp_trace_class_of_literature))
    (dixmierMalliavinFactorisation := (_root_.CompanionTheory.DM.dixmierMalliavinFactorisation_holds))
    (flathFactorisation := (flath_factorisation_of_literature))
    (cMCurveGoodOutsidePrimeSt := (_root_.GlobalTheory.Published.cmCurveGoodOutsidePrime))
    (weberRayFieldSt := (_root_.GlobalTheory.CompanionTheory.WeberRay.weberRayField))
    (discreteSeriesCoverExists := (_root_.CompanionTheory.RgDs.B.discreteSeriesCoverExists))
    (siegelWeilUnitarySchrodinger := (_root_.PositivityTheory.SiegelWeilCoefficients.field))
    (siegelEisensteinContinuation := (PositivityTheory.RgEis.Sp.Hd.siegelEisensteinContinuation))
    (schurOrthogonalitySquareIntegrable := (_root_.GlobalTheory.Published.schurOrthogonalitySquareIntegrable'))
    (litN := (literature_nonexistence))
    (toHypothesesX := (published_results_analytic))
    (nLink := (published_results_local))
    (depthZeroSupport' := (_root_.GlobalTheory.SmGL.depthZeroSupport))
    (localFiniteness := (GlobalTheory.CompanionTheory.Hypotheses₂.localFiniteness))
    (localTateDuality := (GlobalTheory.LocalDualityAll.localTateDuality))
    (localEulerChar := (GlobalTheory.CompanionTheory.Hypotheses₂.LocalEuler.localEulerChar_holds))

private theorem published_results_first : GlobalTheory.FunPr.ThetaLocalInputs :=
  GlobalTheory.FunPr.ThetaLocalInputs.mk
    (greenSeriesSt := (green_series_st_of_literature))
    (linnik := (_root_.UpperTheory.Lit.linnik))
    (complexMultiplicationJSt := (_root_.GlobalTheory.CompanionTheory.Published.complexMultiplicationJ))
    (cuspidalMirabolic := (_root_.CompanionTheory.Mirab.cuspidalMirabolic))
    (weylBranching := (_root_.GlobalTheory.Published.weylBranching_holds))
    (bernsteinUnitaryProductIrreducible := (PositivityTheory.RgUd.All.bernsteinUnitaryProductIrreducible))
    (zelevinskyPolynomialRing := (UpperTheory.Lit.Mix.polynomialRing))
    (bernsteinZelevinskyFiniteness := (GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness))
    (cuspTraceClass := (cusp_trace_class_of_literature))
    (flathFactorisation := (flath_factorisation_of_literature))
    (weilSiegelFormulaUnitary := (UpperTheory.Lit.Sw47.weilUnitary))
    (rallisInnerProductConvergent := (rallis_inner_product_convergent_of_literature))
    (doublingMethod := (doubling_method))
    (unramifiedDoublingGL := (GlobalTheory.UnramDoublingProof.unramifiedDoublingGL))
    (hermitianLocalGlobal := (_root_.GlobalTheory.Published.hermitianLocalGlobal_holds))
    (quadraticClassFieldTheory := (_root_.GlobalTheory.Published.quadraticClassFieldTheory_holds))
    (borelCasselman := (_root_.GlobalTheory.Published.BorelCasselman_holds))
    (radfordShufflePolynomial := (_root_.GlobalTheory.Published.radfordShufflePolynomial_holds))
    (dixmierMalliavinFactorisation := (CompanionTheory.DM.dixmierMalliavinFactorisation_holds))
    (schurOrthogonalitySquareIntegrable := (GlobalTheory.Published.schurOrthogonalitySquareIntegrable'))
    (heckeLPartialContinuation := (GlobalTheory.Published.HeckeLPartialContinuation_holds))
    (logDerOne := (_root_.GlobalTheory.LogDerOneProof.logDerOne_holds))
    (kFiniteVectorsUnitary := (_root_.GlobalTheory.KFinLinkPort.kFiniteVectors_irreducibleUnitary_unitaryGroupPQ))
    (discreteSeriesLowestKType := (_root_.GlobalTheory.CompanionTheory.Glob.discreteSeriesLowestKType))
    (holomorphicDiscreteSeries := (_root_.GlobalTheory.HolDS.holomorphicDiscreteSeries_holds))
    (gKGlobalisation := (_root_.GlobalTheory.gkGlobalisation_holds))
    (cuspBounded := (_root_.PositivityTheory.Stage1.PM.cuspBounded))
    (strongApproxSU := (GlobalTheory.StrongApproxSUProof.strongApproxSU))
    (heckeLEntireAndNonzeroAtOne := (_root_.GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne_holds))
    (realMetaplecticRepresentation := (_root_.CompanionTheory.ThKR.realMetaplecticRepresentation_holds))
    (cuspDecayBound := (_root_.GlobalTheory.CuspGeo.cuspDecayBound))
    (gLHoweDuality := (_root_.GlobalTheory.Published.glHoweDuality_holds))
    (kudlaSplittingSplitUnitary := (_root_.GlobalTheory.kudlaSplittingSplitUnitary))
    (metaplecticRepresentation := (_root_.GlobalTheory.metaplecticRepresentation_holds))
    (harishChandraModules := (GlobalTheory.HcPort.print_harishChandraModules))
    (discreteSeriesCover := (CompanionTheory.RgExh.discreteSeriesCover))
    (idealInvariantsOneOrbitSt := (_root_.GlobalTheory.CompanionTheory.CM.idealInvariantsOneOrbit))
    (hermitianHassePrinciple := (_root_.GlobalTheory.Published.hermitianHassePrinciple_holds))
    (stoneVonNeumann := (_root_.GlobalTheory.Published.StoneVonNeumann_holds))
    (discreteSeriesUpqExists := (_root_.CompanionTheory.RgDs.B.discreteSeriesUpqExists))
    (formalDegreeCompactDual := (PositivityTheory.RgFd.B.formalDegreeCompactDual))
    (thetaRationalInvariance := (_root_.GlobalTheory.Published.thetaRationalInvariance_holds))
    (discreteSeriesHermitianUnique := (_root_.GlobalTheory.CompanionTheory.Front.discreteSeriesHermitianUnique))
    (discreteSeriesExists := (CompanionTheory.RgDs.B.discreteSeriesExists))
    (harishChandraFinite := (PositivityTheory.RgHf.harishChandraFinite))
    (cuspRapidDecay := (GlobalTheory.RapidDecay.cuspRapidDecay))
    (weilRepresentationUnitaryPair := (GlobalTheory.weilRepresentationUnitaryPair))
    (discreteSeriesCoverExists := (CompanionTheory.RgDs.B.discreteSeriesCoverExists))
    (cuspDecaySobolev := (_root_.PositivityTheory.Stage1.PM.cuspDecaySobolev))
    (casselmanWallach := (PositivityTheory.CWB.casselmanWallach))
    (howeDualityReal := (_root_.GlobalTheory.howeDualityReal_holds))
    (siegelSetUnitary := (_root_.GlobalTheory.CompanionTheory.SiegelRed.siegelSetUnitary))
    (weilRepresentationExists := (_root_.UpperTheory.Lit.weilRepresentationExists_pair))

private theorem published_results_arithmetic : GlobalTheory.CovTop.PublishedHodgeBundleTheorems :=
  GlobalTheory.CovTop.PublishedHodgeBundleTheorems.mk
    (p1 := (_root_.GlobalTheory.toroidalCompactification_holds))
    (p2 := (vol_ge_of_literature))
    (p3 := (vol_nef_of_literature))
    (p4 := (ar_calc_of_literature))
    (p5 := (_root_.PositivityTheory.DualRT.abelianDeRham))
    (p8 := (PositivityTheory.Stage1.PM.rayClassFieldSt))
    (p12 := (_root_.GlobalTheory.SS.semistableReductionSt))
    (p13 := (GlobalTheory.StrongApproxSUProof.strongApproxSU))
    (p14 := (green_series_st_of_literature))
    (p16 := (_root_.GlobalTheory.GoodMetric.goodChernWeil))
    (p19 := (landherr_st_of_literature))
    (p20 := (_root_.GlobalTheory.QNorm.hasseNormSt))
    (p22 := (_root_.GlobalTheory.CompanionTheory.SAH.semiAbelianHomExtension))
    (p23 := (_root_.GlobalTheory.Alc.inducedSimpleLowestAlcove))
    (p25 := (_root_.GlobalTheory.AbLaw.principalPolarisation_unique_section))
    (p26 := (_root_.GlobalTheory.abMulN_holds))
    (q1 := (grothendieck_messing_of_literature))
    (q4 := (_root_.UpperTheory.Lit.prismaticDieudonneHodge))
    (q6 := (kawamata_viehweg_of_literature))
    (q7 := (GlobalTheory.nefNumerics_outright))
    (q8 := (_root_.GlobalTheory.l2ExtensionLogCanonical'))
    (q9 := (arith_hilbert_samuel_of_literature))
    (q10 := (_root_.GlobalTheory.Published.chowFormExists_holds))
    (q11 := (cycle_heights_of_literature))
    (q13 := (_root_.GlobalTheory.Published.serreHolomorphicSections_holds))
    (q15 := (_root_.NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor))
    (q16 := (PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed))
    (q18 := (_root_.PositivityTheory.FormalThickening.formalAlgebraisation))

/-- Principal-character specialization of the window bound for the auxiliary field. -/
private theorem principal_host_bound : UpperTheory.Top.VWinAt PChar.one 401 := by
  let O : UpperTheory.LiteratureTheorems.OpenImageCondition := ⟨principal_row⟩
  let hN : GlobalTheory.Mem.LiteralAutomorphy.LiteratureRankNHypothesis :=
    ⟨UpperTheory.One.Join.local_inputs_from_literature O,
     UpperTheory.One.Join.automorphic_inputs_from_literature O UpperTheory.BaseChangeIdentities.baseChangeN principal_row,
     UpperTheory.LiteratureTheorems.galois_cohomology_from_literature O,
     UpperTheory.One.Join.cm_abelian_inputs_from_literature O⟩
  let hH := UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt hN
    UpperTheory.V.Z.Tf.SR.descWeak
  let L := UpperTheory.V.Af.Hypotheses'.litN (UpperTheory.V.Af.HypothesesH'.toClassicalTheorems hH)
  have hK := UpperTheory.V.ZK.lemmaK_litN_alt L
  have ends := UpperTheory.V.Z.Win.Dn.ends0_alt hH
  have onlyII : UpperTheory.V.HV.CountII := by
    let hc := L
    obtain ⟨CK, hL⟩ := hK
    refine PrincipalSelmer.sp4CountII (UpperTheory.V.HV.DescentVanishingReductions.sp4In0_alt hH)
      (UpperTheory.V.HV.DescentVanishingReductions.adjoint_lift_of_prints hH).coh
      UpperTheory.V.Alg.M.main_holds UpperTheory.V.Alg.M.mprime_holds UpperTheory.V.Alg.lemmaP
      (UpperTheory.GalN.V.numberSp4_n_alt hH.toClassicalTheorems)
      (UpperTheory.V.Th.rigSp4_alt (UpperTheory.V.HV.DescentVanishingReductions.adjoint_lift_of_prints hH)
        (UpperTheory.V.HV.DescentVanishingReductions.adjoint_lifting_of_cohomology hH))
      (UpperTheory.V.X.corX UpperTheory.V.X.lemmaX UpperTheory.V.X.residual_bernoulli_nonvanishing)
      fun Ω _ _ _ l _ => ⟨?_, fun c => ?_⟩
    · exact UpperTheory.V.X.soBar CK hL (UpperTheory.V.HV.U.pt_s hc) hc.coh.lfK hc.coh.ltK ℚ Ω l
    · letI := c.dvr
      letI := c.fin
      exact UpperTheory.V.X.soFin CK hL (UpperTheory.V.HV.U.pt_s hc) hc.coh.lfK hc.coh.ltK ℚ Ω l c.O
  have first := UpperTheory.V.Z.J.count_i_of_printed_bound_k_kato_automorphy hH hK
    (UpperTheory.V.Z.Kato.WeilSphericalRecords.katoTwoW_of_printsH hH)
    (UpperTheory.V.HV.Core0.automorphyUnramified_of_litN_of_gdEnd L ends.1)
  have fifth := UpperTheory.V.Z.J.count_v_of_printed_bound_k_reduced_unitary_lift hH hK ends.2
  have duality := UpperTheory.V.HV.U.pt_s L
  let coh := GlobalTheory.Mem.LiteralAutomorphy.LiteratureRankNHypothesis.coh L
  obtain ⟨B, hB⟩ := UpperTheory.V.Win.thmBab_of_lemmaK duality coh.lfK coh.ltK
    UpperTheory.V.FW.ferreroWashington hK
  obtain ⟨CK, hL⟩ := hK
  apply PrincipalSelmer.window_of_principal_counts (hB 401 (by norm_num))
    (UpperTheory.V.HV.sumIn onlyII fifth (UpperTheory.V.HV.countVs duality coh.lfK coh.ltK CK hL) UpperTheory.V.HV.countIV)
    first (UpperTheory.V.HV.countZ UpperTheory.V.X.propZ) onlyII
  exact (UpperTheory.V.thmBc_iff (by norm_num)).2
    (UpperTheory.V.Odd.thmBcFree_of (UpperTheory.V.ML.iv duality coh.uo))

section
set_option maxHeartbeats 2000000 in
private theorem principal_shape (hH : _root_.GlobalTheory.EX.HostExW (3 / 2) (GChi PChar.one).req) : GlobalTheory.GLq.Green → _root_.GlobalTheory.Fc.TopShapeAlt True True (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) (FamilyClassConnected ((GChi PChar.one).cls (3 / 2))) := by
  intro hGreen 𝒜 cT hEx sel hduty selS selP selDH selC selB hRB hTw hPA hLamP hDivG hDcPtG hTu hn4 hLit hVC hWu hRF hTF c30 hc30 sTy sNG sM sLp sO h30 hInstR selJ jOn hMt rRows aPt0 aPtTw aPer0 aPerTw aP10 aAtG aC2 hServ nR nRest cIc hcI irrC zL tie hU hG
  let la : ℝ := 3 / 2
  let G := GChi PChar.one
  have hla : 1 < la := by norm_num [la]
  have hV {eps : ℝ} (Fm : FamP eps) (hc : G.cls la Fm) : HypV Fm.toFamCore :=
    hypV_of_cls PChar.one la Fm hc
  have hgl := GlobalTheory.Top.link_gl 𝒜 hduty tie hU hG
  have bRest := _root_.GlobalTheory.Top.link_brest_alt 𝒜 sel selS selP selDH selC selB hRB hPA hDivG hDcPtG rRows tie
  have hCsz : Closed (_root_.Formalism.L2.Top3.D3 3 𝒜) fun Fm _ => 0 ≤ Fm.Csz := Formalism.MainNotions.DIV.closed_Csz_ge_fn (_root_.Formalism.L2.Top3.D3 3 𝒜) fun _ => 0
  have oneMap : Closed (_root_.Formalism.L2.Top3.D3 3 𝒜) fun Fm _ => ∀ hc : _root_.Formalism.L2.Top3.D3 3 𝒜 Fm, _root_.Formalism.L2.Top4.EventuallyAlongSelection sel Fm (_root_.Formalism.L2.Top3.d3_a hc) ((_root_.Formalism.L2.Top4.SingleMapCondition selB) Fm (_root_.Formalism.L2.Top3.d3_a hc)) :=
    _root_.Formalism.MainNotions.Pk.Closed.of_class fun Fm _ _ hc => ⟨0, fun x hx h _ i j => (hRB Fm (_root_.Formalism.L2.Top3.d3_a hc) x hx h i).oneMap j⟩
  have hA2 := _root_.GlobalTheory.Top.closed_family_admissible_twist_link_alt 𝒜 sel aPt0 aPtTw aPer0 aPerTw aP10 aAtG hServ
  have hC5 := _root_.GlobalTheory.Top.selection_closed_of_wu_decay_alt 𝒜 sel selS selP selDH selC selB hWu hRF selJ jOn rRows
  have hBR : Closed (_root_.Formalism.L2.Top3.D3 3 𝒜) fun Fm CH => ∀ hc : _root_.Formalism.L2.Top3.D3 3 𝒜 Fm, TuSize Fm → DGamSize Fm →
      _root_.Formalism.L2.DIV.DivisionKernelConstantBounds Fm (_root_.Formalism.L2.Top4.RankOfDivisionKernel sel selS selP selDH selC (_root_.Formalism.L2.Top4.kernelChoiceOfSelection selB) (_root_.Formalism.L2.Top4.indefiniteRealisationChoiceOfSelection selB) hPA Fm hc) 2 CH :=
    (bRest.and ((_root_.Formalism.MainNotions.Pk.Closed.of_class fun Fm _ hc => _root_.Formalism.L2.Top4.cut_of_stable (hMt Fm (_root_.Formalism.L2.Top3.d3_a hc))).and (rRows.and (oneMap.and (hCsz.and (hA2.and (aC2.and hC5))))))).imp
      fun Fm CH _ ⟨r, o, rr, om, cz, a, c, c5⟩ hc hT hD =>
        (r hc hT hD).toRows_alt (fun hN => _root_.GlobalTheory.Top.wire_sel_alt 𝒜 sel selS selP selDH selC selB hTw hPA hDivG hDcPtG Fm hc CH cz hD (rr hc) (om hc) (r hc hT hD).bu hN) o a (_root_.Formalism.L2.Top3.complement_two_of_items c) c5
  have hDIV := _root_.Formalism.L2.DIV.closed_linkDIVt_of_closed_bridge_kernel (_root_.Formalism.L2.Top3.D3 3 𝒜) 2 (_root_.Formalism.L2.Top4.RankOfDivisionKernel sel selS selP selDH selC (_root_.Formalism.L2.Top4.kernelChoiceOfSelection selB) (_root_.Formalism.L2.Top4.indefiniteRealisationChoiceOfSelection selB) hPA) hBR
  have hsub : ∀ {eps : ℝ} (Fm : FamP eps), WithTw (WithSm (_root_.Formalism.L2.Top3.WithChN fun Fm => 𝒜 Fm ∧ G.cls la Fm)) Fm →
      WithTw (WithSm (_root_.Formalism.L2.Top3.WithChN 𝒜)) Fm := fun _ hc => ⟨⟨⟨hc.1.1.1.1, hc.1.1.2⟩, hc.1.2⟩, hc.2⟩
  have hE := _root_.GlobalTheory.Top.designExists_of_tuSize_aux4n_litThin (fun Fm => 𝒜 Fm ∧ G.cls la Fm) cT (fun hM => hEx hM la G hla hH) (fun Fm hc => sel Fm hc.1)
    (fun Fm hc => hduty Fm hc.1) (_root_.Formalism.MainNotions.Pk.Closed.sub hTu hsub) (_root_.Formalism.MainNotions.Pk.Closed.sub hn4 hsub) hLit
  exact UpperTheory.Top.topDesWin (_root_.Formalism.L2.Top3.WithChN 𝒜) (_root_.Formalism.L2.Top3.WithChN fun Fm => 𝒜 Fm ∧ G.cls la Fm) (G.cls la) 2 3 2 0 hE
    (fun _ hc => ⟨hc.1.1, hc.2⟩) (fun _ hc => hc.1.2) hV nRest (_root_.GlobalTheory.Top.closed_linkEta_of_duty 𝒜 sel hduty)
    (_root_.GlobalTheory.Top.Irr.closed_linkIRR_of_join_count hGreen 𝒜 sel cIc hcI irrC) (_root_.GlobalTheory.Top.link_alt_alt_alt 𝒜 sel selS selP selDH selC selB hPA hLamP hDivG zL) hDIV hgl.1 (_root_.GlobalTheory.Top.closed_linkG_of_duty 𝒜 sel hduty)
    (_root_.GlobalTheory.Top.link_alt_alt_bis 𝒜 sel selS hWu hRF hTF c30 hc30 sTy sNG sM sLp sO h30 hInstR) hgl.2
end


section HironakaRedundancyCut
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Indef.Tree Formalism.IndefR.Obj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] GlobalTheory.CompHt.fintypePsi

open PositivityTheory.HtPt.Ah in
private theorem deep_slim_use_of_resK_cut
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
private theorem topCovolSlim2_use_without_res_cut :
    GlobalTheory.CompanionTheory.Hypotheses₂.PoincareLelongInv →
    PositivityTheory.MbHsUse.HSUse →
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement →
    HT.FarguesExact → GR.ZarhinStatement → Pub.NefRR →
    GlobalTheory.Published.SiegelToroidalIntegral →
    GlobalTheory.Published.ToroidalForFanKS →
    GlobalTheory.Published.SemiAbelianLieSeminegative →
    GlobalTheory.Published.PointSeparationPair →
    GlobalTheory.Published.ArDegree →
    _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems →
    GlobalTheory.Published.GrothendieckDeformation →
    _root_.GlobalTheory.CovTop.CovolumeBoundOfX :=
  fun hPL hU hBig hFar hZar hRR hS hK hN hSep hDeg hP hGD =>
    have hX : GlobalTheory.CovTop.HypothesesX := ⟨hK, hN, GlobalTheory.GreenBridge.green_of_regular GlobalTheory.greenRegularCharacters_holds, hSep, _root_.FubiniStudyChowHeightFormula₂.fubiniStudy_chowHeight_formula hP⟩
    have hF := PositivityTheory.Prw.toroidalChartsForFan_of hK
    have hH : GlobalTheory.CovHt.HypothesesH := ⟨hS, hF, GlobalTheory.Published.toroidalCharts_of_siegel_of_forFan hS hF, hDeg⟩
    _root_.SelfIntersectionVolumeEstimates.topCovolG_alt_alt
      ⟨_root_.ChowFormHeightComparison₂.chow_form_height_comparison,
       _root_.PositivityTheory.Xj7N.small_sections_injective (GlobalTheory.CompanionTheory.Ar.Rec.exists_nonvanishing_of_toroidal hH.sieg hX.ks)⟩
      hX hP hH hGD
      ⟨hP.q6, hP.q8, hP.q13, hP.q7, hP.q10, GlobalTheory.Published.chowFormIntExists_holds, ChowFormCompatibility.chow_form_hyperplane_section, hP.q12⟩
      (deep_slim_use_of_resK_cut hPL hU hBig hFar hZar hRR)
end HironakaRedundancyCut

/-- The connected family is required only for the principal level and width 3/2. -/
private theorem principal_connected : FamilyClassConnected ((GChi PChar.one).cls (3 / 2)) := by
  let P := published_results_eigen
  let F := published_results_first
  have hAM := theta_integrals_agree_and_local_matching_of_literature
  have hX := topCovolSlim2_use_without_res_cut
    (_root_.PositivityTheory.Tls2.Pl.poincareLelongInv)
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.hsUse_outright
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.moriwakiBig_outright
    (_root_.UpperTheory.Lit.farguesExact)
    (zarhin_statement)
    (_root_.PositivityTheory.Tls2.Nef.nefRR)
    (_root_.GlobalTheory.siegelToroidalIntegral_holds)
    (_root_.GlobalTheory.TorKSField.toroidalForFanKS)
    (_root_.GlobalTheory.Nef.semiAbelianLieSeminegative)
    (_root_.NadelVanishingSeparation.NSI.pointSeparationPair)
    (ar_degree_of_literature)
    (published_results_arithmetic)
    (GlobalTheory.HTFirstOrderIso.gd)
  have hL := UpperTheory.Zero.LLC.recTExists
  refine Nonempty.elim (UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound P F hAM.1 hAM.2 hX hL
    (fun cDep => UpperTheory.N.boundAtTwoThree_linked_of_recT P.nLink
      (GlobalTheory.Mem.Top.Bl.parametersOfDependence hL cDep))) fun h => ?_
  exact GlobalTheory.Fc.goal_of_shape_of_hyps _ _ _ _
    (principal_shape (PrincipalArithmetic.hostOne principal_host_bound) PositivityTheory.GreenCharacters.green)
    trivial trivial h

private theorem principal_family : FamilyWindowBound Gz := by
  obtain ⟨eD, eL, eps₁, hpos, hf⟩ := principal_connected
  refine ⟨eD + eL + 7, eps₁, hpos, ?_⟩
  intro eps he hlo
  obtain ⟨Fm, hc, htied⟩ := hf eps he hlo
  have hFam := eFamC_of_cls PChar.one (3 / 2) Fm hc
  obtain ⟨C, xE, hE⟩ := hFam
  obtain ⟨K, cHH, eK, CL, x0, hT⟩ := htied
  obtain ⟨x1, hx1⟩ := AlpogePrincipalArithmetic.principal_core_gm eD eL K cHH eK C eps he
  refine ⟨Fm.toFamCore.Win, max x1 (max x0 xE), hc.1, ?_⟩
  intro x hx hw
  have hb := le_of_max_le_right hx
  obtain ⟨i, hi⟩ := UpperTheory.Comparison₂.tiedCore_of_chainTied Fm _ _ _ _ _ _ _
    (hT x (le_of_max_le_left hb) hw)
  exact hx1 x (le_of_max_le_left hx) _ ((Fm.toFamCore.D x i).host.toHostAx) _
    (hE x (le_of_max_le_right hb) i) hi

theorem windows_constant_one (θ : ℝ) (hθ : 1 / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), Gz y ≤ y ^ θ :=
  constant_one_of_family principal_family θ hθ

theorem oneSidedWindows : OneSidedWindows Gz := oneSidedWindows_of_family principal_family

end AlpogePrincipalDirect

