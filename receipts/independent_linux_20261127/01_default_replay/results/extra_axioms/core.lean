import SphereFreeBehrend
import KLevelPAdicInterpolation
import KLevelChainIIArcs
import SelbergPositiveWindowRH
import DedekindAndDirichletWindows
import AbelianDedekindWindows
import SubPolynomialWindowRH
import SubPolyZetaDensityBarriers
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods : Array Name := #[`SphereFreeBehrend, `KLevelPAdicInterpolation, `KLevelChainIIArcs, `SelbergPositiveWindowRH, `DedekindAndDirichletWindows, `AbelianDedekindWindows, `SubPolynomialWindowRH, `SubPolyZetaDensityBarriers]
  let idxs := mods.filterMap fun m => env.getModuleIdx? m
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if idxs.contains i then names := names.push n
  let mut ax : NameSet := {}
  let mut perMod : Array (Name × Nat) := #[]
  for n in names do
    for a in (← collectAxioms n) do ax := ax.insert a
  for m in mods do
    let some i := env.getModuleIdx? m | logInfo m!"MISSING_MODULE {m}"
    perMod := perMod.push (m, (names.filter fun n => env.getModuleIdxFor? n == some i).size)
  logInfo m!"GROUP_DECLS {names.size} PER_MODULE {perMod.toList}"
  logInfo m!"GROUP_AXIOM_UNION {ax.toList}"

#print axioms AlpogeSphereFreeBehrend.balanced_base_unique
#print axioms AlpogeSphereFreeBehrend.digitMap_injective
#print axioms AlpogeSphereFreeBehrend.digitFamily_card
#print axioms AlpogeSphereFreeBehrend.digitFamily_noRel
#print axioms AlpogeSphereFreeBehrend.digitFamily_threeAPFree
#print axioms AlpogeSphereFreeBehrend.digitFamily_max_lt
#print axioms AlpogeSphereFreeBehrend.digitFamily_range_bound
#print axioms AlpogeSphereFreeBehrend.digitFamily_erase_zero
#print axioms AlpogeSphereFreeBehrend.sphereFree_hostThickExists_const_twelve
#print axioms AlpogeSphereFreeBehrend.sphereFree_hostThickExists
#print axioms KLevelPAdicInterpolation.keyMinorDvdK
#print axioms KLevelPAdicInterpolation.keyMinorDvdK_submatrix
#print axioms KLevelPAdicInterpolation.vandermonde_ideal_dvdK
#print axioms KLevelPAdicInterpolation.constLift_two_ideal_iff
#print axioms KLevelPAdicInterpolation.kLevel_constLift_asymmetric
#print axioms KLevelPAdicInterpolation.kLevel_constLift_of_pairwise_power
#print axioms KLevelPAdicInterpolation.k3_pairwise_compatible_not_globally_liftable
#print axioms KLevelPAdicInterpolation.k3_scaled_lift_exists
#print axioms KLevelChainIIArcs.lenT_spec
#print axioms KLevelChainIIArcs.lenT_le_R
#print axioms KLevelChainIIArcs.lenT_le_three
#print axioms KLevelChainIIArcs.sum_lenT
#print axioms KLevelChainIIArcs.arc_cost_le
#print axioms KLevelChainIIArcs.global_cost_le
#print axioms KLevelChainIIArcs.global_cost_le_three
#print axioms KLevelChainIIArcs.kappa_window_card
#print axioms KLevelChainIIArcs.kappa_window_card_sharp
#print axioms KLevelChainIIArcs.wordShape_of_card_le_two
#print axioms KLevelChainIIArcs.altWord_not_shape
#print axioms KLevelChainIIArcs.const_word_shape
#print axioms KLevelChainIIArcs.card_shapes_three
#print axioms KLevelChainIIArcs.card_nonshapes_three
#print axioms KLevelChainIIArcs.card_shapes_four
#print axioms KLevelChainIIArcs.card_shapes_five
#print axioms KLevelChainIIArcs.exp_budget
#print axioms KLevelChainIIArcs.arith_R
#print axioms KLevelChainIIArcs.arith_R_three
#print axioms SelbergPositiveWindowRH.selbergG_measurable
#print axioms SelbergPositiveWindowRH.selbergG_growth
#print axioms SelbergPositiveWindowRH.selberg_mellin_identity
#print axioms SelbergPositiveWindowRH.selberg_zeroFree_of_lambda_windows
#print axioms SelbergPositiveWindowRH.selberg_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.selberg_quasiGRH_of_gamma_chain_univ
#print axioms SelbergPositiveWindowRH.selberg_GRH_of_gamma_one_chain
#print axioms SelbergPositiveWindowRH.rankinSelberg_weights_nonneg
#print axioms SelbergPositiveWindowRH.dedekind_weights_nonneg
#print axioms SelbergPositiveWindowRH.realDirichletProduct_weights_nonneg
#print axioms SelbergPositiveWindowRH.realDirichletProduct_zeroFree
#print axioms SelbergPositiveWindowRH.riemannZeta_positiveLData
#print axioms SelbergPositiveWindowRH.riemannZeta_zeroFree_from_universal
#print axioms SelbergPositiveWindowRH.PositiveLFunctionData.mul
#print axioms SelbergPositiveWindowRH.selbergG_mul
#print axioms SelbergPositiveWindowRH.riemannZeta_pow_positiveLData
#print axioms SelbergPositiveWindowRH.riemannZeta_pow_positiveLData_poleOrder
#print axioms SelbergPositiveWindowRH.riemannZeta_pow_positiveLData_L
#print axioms SelbergPositiveWindowRH.GRH_of_lambda_windows_and_zeroSymmetry
#print axioms SelbergPositiveWindowRH.riemannZeta_zeroSymmetry
#print axioms SelbergPositiveWindowRH.primitiveQuadDirichlet_zeroSymmetry
#print axioms SelbergPositiveWindowRH.dirichletQuadProduct_positiveLData
#print axioms SelbergPositiveWindowRH.dirichletQuadProduct_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.chiMod4_isPrimitive
#print axioms SelbergPositiveWindowRH.gaussianDedekindZeta_positiveLData
#print axioms SelbergPositiveWindowRH.gaussianDedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.abelianQuadFamily_positiveLData
#print axioms SelbergPositiveWindowRH.abelianQuadFamily_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.not_factorsThrough_of_nat_witness
#print axioms SelbergPositiveWindowRH.chiMod3_isPrimitive
#print axioms SelbergPositiveWindowRH.chiMod5_isPrimitive
#print axioms SelbergPositiveWindowRH.chiMod12_isPrimitive
#print axioms SelbergPositiveWindowRH.chiMod15_isPrimitive
#print axioms SelbergPositiveWindowRH.eisensteinDedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.goldenRealQuadDedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.discM15DedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.cyclotomic12DedekindZeta_positiveLData
#print axioms SelbergPositiveWindowRH.cyclotomic12DedekindZeta_full_GRH_of_lambda_windows
#print axioms SelbergPositiveWindowRH.biquadraticM3P5DedekindZeta_positiveLData
#print axioms SelbergPositiveWindowRH.biquadraticM3P5DedekindZeta_full_GRH_of_lambda_windows
#print axioms AlpogeSubPolyWindows.trigPoly_almost_periodic
#print axioms AlpogeSubPolyWindows.bohr_almost_periodic_of_uniform_approx
#print axioms AlpogeSubPolyWindows.trigSeries_almost_periodic
#print axioms AlpogeSubPolyWindows.bohr_positive_syndetic
#print axioms AlpogeSubPolyWindows.attained_supremum_contradicts_subpoly_windows
#print axioms AlpogeSubPolyWindows.gaussian_mills_tail_le
#print axioms AlpogeSubPolyWindows.gaussian_beta_half_dichotomy
#print axioms AlpogeSubPolyWindows.gaussian_two_mode_obstruction
#print axioms AlpogeSubPolyWindows.short_constant_window_counterexample
#print axioms AlpogeSubPolyWindows.superoscillation_exact_remainder
#print axioms AlpogeSubPolyWindows.superoscillation_arc_bound
#print axioms SubPolyZetaDensityBarriers.superosc_choose_mul_sum
#print axioms SubPolyZetaDensityBarriers.superoscPoly_coeff_eq
#print axioms SubPolyZetaDensityBarriers.superoscPoly5_coeff_ne_zero
#print axioms SubPolyZetaDensityBarriers.blockPoleCount_complete
#print axioms SubPolyZetaDensityBarriers.original_superosc_quadratic_lower
#print axioms SubPolyZetaDensityBarriers.strip_pole_modulus_le
#print axioms SubPolyZetaDensityBarriers.original_block_recip_ge
#print axioms SubPolyZetaDensityBarriers.original_superosc_recip_diverges
#print axioms SubPolyZetaDensityBarriers.block_recip_le_of_carrier
#print axioms SubPolyZetaDensityBarriers.sparse_carrier_pole_count_O_T_log_T
#print axioms SubPolyZetaDensityBarriers.sparse_carrier_recip_summable
#print axioms SubPolyZetaDensityBarriers.sparse_binomial_logarithmic_converse
#print axioms SubPolyZetaDensityBarriers.sparse_binomial_superlog_impossible
#print axioms SubPolyZetaDensityBarriers.trigPoly_nonneg_width_lt_pi_sum_inv
#print axioms SubPolyZetaDensityBarriers.nonbinomial_bandlimited_log_barrier
