import AlpogeHumanCore.TextbookCatalogue
import AlpogeHumanCore.FormalismDecompressed
import AlpogeHumanCore.PrincipalReductionEngine
import AlpogeHumanCore.RHAndSharpPrimes
import CertificateGroundingFamP
import GeneralizedWindowRH
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods : Array Name := #[`AlpogeHumanCore.TextbookCatalogue, `AlpogeHumanCore.FormalismDecompressed, `AlpogeHumanCore.PrincipalReductionEngine, `AlpogeHumanCore.RHAndSharpPrimes, `CertificateGroundingFamP, `GeneralizedWindowRH]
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

#print axioms AlpogeHumanCore.classical_textbook_pillar_census
#print axioms AlpogeHumanCore.Formalism.glued_chain_sqrt_balance
#print axioms AlpogeHumanCore.Formalism.principal_frame_exact_dyadic_order
#print axioms AlpogeHumanCore.Formalism.principal_selmer_caseIII_empty
#print axioms AlpogeHumanCore.Formalism.bost_slope_balance
#print axioms AlpogeHumanCore.Formalism.local_two_by_two_minor_dvd
#print axioms AlpogeHumanCore.Formalism.decompressed_topDesWin
#print axioms AlpogeHumanCore.Formalism.legacy_true_slots_eliminated
#print axioms AlpogeHumanCore.Formalism.dead_bundle_field_elimination
#print axioms AlpogeHumanCore.humanCore_principal_windows
#print axioms AlpogeHumanCore.humanCore_oneSidedWindows_Gz
#print axioms AlpogeHumanCore.humanCore_Gz_rpow_bound
#print axioms AlpogeHumanCore.humanCore_hSup
#print axioms AlpogeHumanCore.humanCore_riemannHypothesis
#print axioms AlpogeHumanCore.humanCore_chebyshevPsi_bound
#print axioms AlpogeHumanCore.humanCore_chebyshevTheta_bound
#print axioms AlpogeHumanCore.humanCore_primeCounting_sub_li_bound
#print axioms AlpogeHumanCore.humanCore_PNT_psi
#print axioms AlpogeHumanCore.humanCore_PNT_theta
#print axioms AlpogeHumanCore.humanCore_PNT_pi
#print axioms AlpogeHumanCore.humanCore_short_interval_prime
#print axioms CertificateGroundingFamP.FamPSkel.windows_iff
#print axioms CertificateGroundingFamP.FamPSkel.ofCert_windows
#print axioms CertificateGroundingFamP.famPSkelEngine
#print axioms CertificateGroundingFamP.famPSkel_oneSidedWindows
#print axioms CertificateGroundingFamP.famPSkel_familyWindowBound
#print axioms AlpogeGeneralizedWindows.erlang_density_integral_one
#print axioms AlpogeGeneralizedWindows.landau_tails_general
#print axioms AlpogeGeneralizedWindows.zeta_zeroFree_of_lambda_windows
#print axioms AlpogeGeneralizedWindows.RH_iff_oneSidedWindowsLambda
#print axioms AlpogeGeneralizedWindows.oneSidedWindowsLambda_equiv
#print axioms AlpogeGeneralizedWindows.primeCounting_suite_of_lambda_windows
#print axioms AlpogeGeneralizedWindows.sharp_primeCounting_of_lambda_windows
#print axioms AlpogeGeneralizedWindows.glued_chain_gamma_optimal
#print axioms AlpogeGeneralizedWindows.glued_chain_gamma_lower_bound
#print axioms AlpogeGeneralizedWindows.glued_chain_gamma_unique
#print axioms AlpogeGeneralizedWindows.glued_chain_sqrt_barrier
#print axioms AlpogeGeneralizedWindows.quasiRH_zeroFree_of_gamma_chain
#print axioms AlpogeGeneralizedWindows.RH_of_gamma_one_chain
#print axioms AlpogeGeneralizedWindows.poisson_peak_le
#print axioms AlpogeGeneralizedWindows.erlang_density_le_peak
#print axioms AlpogeGeneralizedWindows.multiplicative_window_kernel_mass_le
#print axioms AlpogeGeneralizedWindows.sub_sqrt_window_kernel_mass_vanishes
#print axioms AlpogeGeneralizedWindows.multiplicative_window_kernel_mass_vanishes
