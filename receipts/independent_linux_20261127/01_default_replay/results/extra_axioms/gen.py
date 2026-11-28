import json,re,os,glob
R=os.path.expanduser('~/zen2_20261127/alpoge-rh-principal-audit-v2.0.0')
def targets(f):
    d=json.load(open(f,encoding='utf-8'))
    if isinstance(d.get('targets'),list): return d['targets']
    if 'lean' in d and 'stdout' in d['lean']: return re.findall(r"'([^']+)' depends on axioms:",d['lean']['stdout'])
    if 'clean_layer' in d: return json.load(open(R+'/receipts/five_kernel/GOAL_B_21_TARGETS.json'))['targets']
    raise SystemExit('no targets '+f)
groups={
 'support':(['AlpogeSimplified.CoreGeometricLemmas','AlpogeSimplified.Footnote7NoBehrend','AlpogeSimplified.ZetaAnalyticEngine','AlpogeSimplified.ZetaCharacterCollapse','AlpogeSimplified.ArchitectureSimplified','RHPrimeCounting','AlpogePrimeCountingBridge'],[]),
 'core':(['SphereFreeBehrend','KLevelPAdicInterpolation','KLevelChainIIArcs','SelbergPositiveWindowRH','DedekindAndDirichletWindows','AbelianDedekindWindows','SubPolynomialWindowRH','SubPolyZetaDensityBarriers'],
   [R+'/receipts/five_kernel/%s_VERIFICATION.json'%m for m in ['SphereFreeBehrend','KLevelPAdicInterpolation','KLevelChainIIArcs','SelbergPositiveWindowRH','DedekindAndDirichletWindows','AbelianDedekindWindows','SubPolynomialWindowRH','SubPolyZetaDensityBarriers']]),
 'companion':(['AlpogeHumanCore.TextbookCatalogue','AlpogeHumanCore.FormalismDecompressed','AlpogeHumanCore.PrincipalReductionEngine','AlpogeHumanCore.RHAndSharpPrimes','CertificateGroundingFamP','GeneralizedWindowRH'],
   [R+'/receipts/five_kernel/'+x for x in ['GOAL_B_DUAL_LAYER_VERIFICATION.json','CertificateGroundingFamP_VERIFICATION.json','GOAL_C2_VERIFICATION.json']]),
 'diag':(['ConLecheNestedRepro','ConLecheMutualRepro','PrincipalizationCertRepro'],
   [R+'/receipts/checker_diagnostics/%s_VERIFICATION.json'%m for m in ['ConLecheNestedRepro','ConLecheMutualRepro','PrincipalizationCertRepro']]),
}
tot=0
for g,(mods,recs) in groups.items():
    ts=[]
    for f in recs: ts+=targets(f)
    tot+=len(ts)
    L=['import '+m for m in mods]+['open Lean Elab Command','',
     '#eval show CommandElabM Unit from do',
     '  let env ← getEnv',
     '  let mods : Array Name := #['+', '.join('`'+m for m in mods)+']',
     '  let idxs := mods.filterMap fun m => env.getModuleIdx? m',
     '  let mut names : Array Name := #[]',
     '  for (n, _) in env.constants.map₁.toList do',
     '    if let some i := env.getModuleIdxFor? n then',
     '      if idxs.contains i then names := names.push n',
     '  let mut ax : NameSet := {}',
     '  let mut perMod : Array (Name × Nat) := #[]',
     '  for n in names do',
     '    for a in (← collectAxioms n) do ax := ax.insert a',
     '  for m in mods do',
     '    let some i := env.getModuleIdx? m | logInfo m!"MISSING_MODULE {m}"',
     '    perMod := perMod.push (m, (names.filter fun n => env.getModuleIdxFor? n == some i).size)',
     '  logInfo m!"GROUP_DECLS {names.size} PER_MODULE {perMod.toList}"',
     '  logInfo m!"GROUP_AXIOM_UNION {ax.toList}"',
     '']+['#print axioms '+t for t in ts]
    open(f'{g}.lean','w',encoding='utf-8').write('\n'.join(L)+'\n')
    print(g,len(mods),'modules',len(ts),'targets')
print('targets total',tot)
