import ArithmeticWindowCore
import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.VwinOfRow
import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.RowSrc

/-! An arithmetic specialization before any use of the final zero-free theorem.
The proof of TopG extracts the pre-Landau part of the four archive interfaces
MainConclusion, EveryCharacterOfLiteratureOfVWin, SiegelEisensteinSecondTermHypotheses,
and TopPlug. The theorem on windows uses only geometric bounds on the family, on
the member of the family at the scale being estimated, and the trivial character. -/

noncomputable section

set_option synthInstance.maxHeartbeats 200000

open Formalism.BasicNotions Formalism.MainNotions Formalism.HC
open UpperTheory.Top
open AlpogeSimplified.ZetaEngine

namespace AlpogeArchive

private theorem top_arithmetic : UpperTheory.Top.TopG := by
  let O : UpperTheory.LiteratureTheorems.OpenLiteratureStatements :=
    ⟨UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter,
     UpperTheory.Zero.LLC.recTExists, UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter⟩
  let P := UpperTheory.LiteratureTheorems.published_results_eigen O
  let F := UpperTheory.LiteratureTheorems.published_results_first O
  have hAM := UpperTheory.LiteratureTheorems.theta_integrals_agree_and_local_matching_of_literature O
  have hX := SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt
    (UpperTheory.LiteratureTheorems.resolution_char_zero_of_literature O)
    (UpperTheory.LiteratureTheorems.principalisation_char_zero_of_literature O)
    (UpperTheory.LiteratureTheorems.poincare_lelong_inv_of_literature O)
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.hsUse_outright
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.moriwakiBig_outright
    (UpperTheory.LiteratureTheorems.fargues_exact_of_literature O)
    (UpperTheory.LiteratureTheorems.zarhin_statement O)
    (UpperTheory.LiteratureTheorems.nef_rr_of_literature O)
    (UpperTheory.LiteratureTheorems.siegel_toroidal_integral_of_literature O)
    (UpperTheory.LiteratureTheorems.toroidal_for_fan_ks_of_literature O)
    (UpperTheory.LiteratureTheorems.semi_abelian_lie_seminegative_of_literature O)
    (UpperTheory.LiteratureTheorems.point_separation_pair_of_literature O)
    (UpperTheory.LiteratureTheorems.ar_degree_of_literature O)
    (UpperTheory.LiteratureTheorems.published_results_arithmetic O)
    (UpperTheory.LiteratureTheorems.grothendieck_deformation_of_literature O)
  have hL := UpperTheory.LiteratureTheorems.local_langlands_gl_recT_exists_of_literature O
  refine Nonempty.elim (UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound P F hAM.1 hAM.2 hX hL
    (fun cDep => UpperTheory.N.boundAtTwoThree_linked_of_recT P.nLink
      (GlobalTheory.Mem.Top.Bl.parametersOfDependence hL cDep))) fun h => ?_
  exact GlobalTheory.Fc.forall_goal_of_shape_of_hyps _ _ _ _
    (UpperTheory.Top.shape_closed_link_n_of_green (GlobalTheory.GreenBridge.green_of_regular P.greenRegularCharacters))
    trivial trivial h

private theorem principal_family : FamilyWindowBound Gz :=
  family_of_top_and_host top_arithmetic (supplyChi PChar.one
    ((UpperTheory.One.vwin_of_row UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter) PChar.one))

/-- Constant one works on arbitrarily distant intervals [Y, Y^(3/2)]. -/
theorem windows_constant_one (θ : ℝ) (hθ : 1 / 2 < θ) :
    ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), Gz y ≤ y ^ θ :=
  constant_one_of_family principal_family θ hθ

theorem oneSidedWindows : OneSidedWindows Gz :=
  oneSidedWindows_of_family principal_family

end AlpogeArchive

#print axioms AlpogeArchive.windows_constant_one
#print axioms AlpogeArchive.oneSidedWindows
