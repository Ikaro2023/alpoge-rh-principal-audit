#!/usr/bin/env python3
"""Empirical 60-cluster, 16-dead-leaf, and 27-landmark audit for Paper 2 (v2.2.0).

Maps ALL 60 canonical textbook clusters (T1_01..T5_08), ALL 16 structurally dead
leaves (mechanically verifying 0 anchored regex hits on the 5 ELIMINATED_CONCEPT
leaves and file existence on the 11 SURVIVES_CONCEPT leaves), and ALL 27 tracked
landmarks from revision 79c751e0 (mechanically verifying 0 anchored regex hits on
every landmark wrapper/identifier) against the independent November 25, 2026
condensed edition lsernau/grh-lean (commit 72fead10, both grh/ and grh-compact/).

Cross-platform determinism:
  - All corpus files are sorted strictly by UTF-8 POSIX relative path string.
  - All JSON outputs use pure Unix LF newlines (`newline="\n"`).
  - Input trees are verified non-empty and content-hashed (`grh_src_tree_sha256`,
    `compact_src_tree_sha256`), with `git rev-parse HEAD` recorded when available.
  - Exact raw, non-blank, and Lean-4 nested-comment-stripped code line counts are
    computed directly from both corpora and recorded in the certificate.
  - `--self-test` executes negative regression tests (injecting `UpperTheory.Lit.linnik`
    and `UpperTheory.V.ThmBc`, and passing a missing `--compact-root`) verifying that
    every check fails with non-zero exit when violated.
"""
import argparse, hashlib, json, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from collections import Counter

EXPECTED_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"

MAP_60 = {
    # ---------------- Pillar 1 (23 clusters) ----------------
    "T1_01_BernsteinZelevinskyFiniteness": (
        "ELIMINATED", "live_in_79c", [],
        r"\bBernsteinZelevinsky\b|bernsteinZelevinsky|parabolic induction.*finite length",
        "Eliminated: no Bernstein-Zelevinsky finiteness or finite-length parabolic induction machinery."
    ),
    "T1_02_BernsteinZelevinskyGeometricLemma": (
        "ELIMINATED", "live_in_79c", [],
        r"geometricLemma|JacquetFiltration",
        "Eliminated: SphericalChainLemma.lean notes the statement classically follows from the BZ geometric lemma but proves it directly by hyperplane counting without BZ."
    ),
    "T1_03_ZelevinskySegmentClassification": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/LocalGL/Iwahori/SphericalExponents.lean", "Lib/LocalGL/Iwahori/SortedExponents.lean", "Lib/LocalGL/Green/HallAlgebra.lean"],
        r"\bZelevinsky\b|multisegment|segmentRepresentation",
        "Full multisegment classification eliminated; replaced by elementary direct special cases (sorted exponents, spherical-exponent criterion, and Hall-algebra Leibniz rule)."
    ),
    "T1_04_BernsteinTadicUnitaryDualGL": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/LocalGL/SphericalChainLemma.lean", "New/Congruences/FirstOrder/AuxiliaryPrimeTie.lean"],
        r"Tadić|\bTadic\b|SphericalChainLemma|spherical unitary dual",
        "Full generic unitary dual replaced by Tadic's spherical chain lemma for unramified unitary GL_N proved directly by hyperplane counting."
    ),
    "T1_05_LocalConverseGL": (
        "ELIMINATED", "live_in_79c", [],
        r"localConverse|\bHenniart\b",
        "Eliminated; no local converse theorem needed without LLC surrogate."
    ),
    "T1_06_MoyPrasadDepthZero": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/LocalGL/Iwahori/QuadraticRelation.lean", "Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean"],
        r"Moy[–-]Prasad|depth[- ]zero|depthZeroJacquet",
        "General Moy-Prasad depth-zero theory replaced by explicit Iwahori-Hecke injectivity (QuadraticRelation.lean) and squarefree depth-zero local-global compatibility."
    ),
    "T1_07_BorelCasselmanIwahori": (
        "SURVIVES", "live_in_79c",
        ["Lib/LocalGL/Iwahori/ParahoricStructure.lean", "Lib/LocalGL/Iwahori/SphericalExponents.lean", "Lib/LocalGL/Iwahori/HeckeDegrees.lean"],
        r"\bCasselman\b|\bIwahori\b",
        "Survives directly: Iwahori-Bruhat factorisation, Satake degrees, and Casselman exponents."
    ),
    "T1_08_RadfordShuffleAlgebra": (
        "ELIMINATED", "live_in_79c", [],
        r"\bRadford\b|shuffleAlgebra",
        "Eliminated completely."
    ),
    "T1_09_GreenFiniteGLCharacters": (
        "SURVIVES", "live_in_79c",
        ["Lib/LocalGL/Green/TauFunctions.lean", "Lib/LocalGL/Green/CuspidalFunctions.lean", "Lib/LocalGL/Shintani/LiftingGreenCharacters.lean"],
        r"Green.*characters|CuspidalFunctions|TauFunctions",
        "Survives directly: Green's characters of GL_n(F_q), cuspidal functions, and Shintani lifting."
    ),
    "T1_10_BrauerChevalleyFiniteGroups": (
        "ELIMINATED", "live_in_79c", [],
        r"brauerDegreeZero|chevalleyUnits|\bBrauerInduction\b",
        "Eliminated: CuspidalFunctions.lean explicitly states 'Brauer induction is not used here', CartanMap.lean explicitly avoids Brauer/Artin induction via parallel affine hyperplanes, and Chevalley units is absent."
    ),
    "T1_11_FlathRestrictedTensorProduct": (
        "ELIMINATED", "live_in_79c", [],
        r"\bFlath\b|flathTensorProduct",
        "Eliminated; adelic automorphic forms handled directly via algebraic modular forms and finite-level spaces."
    ),
    "T1_12_HarishChandraFiniteAndAnalyticity": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean"],
        r"analytic vectors|\bNelson\b",
        "Full admissible (g,K)-module finiteness eliminated; Nelson analytic vectors used only for minimal K-type rigidity."
    ),
    "T1_13_CasselmanWallachGlobalization": (
        "ELIMINATED", "live_in_79c", [],
        r"CasselmanWallach|casselmanWallach|Fréchet|\bFrechet\b",
        "Eliminated completely."
    ),
    "T1_14_DixmierMalliavinFactorization": (
        "ELIMINATED", "live_in_79c", [],
        r"\bDixmier\b|\bMalliavin\b",
        "Eliminated completely."
    ),
    "T1_15_HarishChandraDiscreteSeries": (
        "SURVIVES", "live_in_79c",
        ["Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean", "Lib/DiscreteSeries/Character/FormalDegree.lean", "Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean"],
        r"Flensted|FormalDegree|discrete series",
        "Survives directly: Flensted-Jensen c_lambda, lowest K-type rigidity, and Harish-Chandra formal degree."
    ),
    "T1_16_SchurOrthogonalityL2": (
        "SURVIVES", "live_in_79c",
        ["New/Spanning/Bessel/SchurBound.lean", "Lib/DiscreteSeries/Bessel/SchurBound.lean"],
        r"Schur.*orthogonality|SchurBound",
        "Survives directly: Harish-Chandra/Schur orthogonality relations for discrete series."
    ),
    "T1_17_HarishChandraCuspRapidDecay": (
        "SURVIVES", "live_in_79c",
        ["Lib/Adelic/AutomorphicForms/Basic.lean", "Lib/Adelic/AutomorphicForms/Cuspidality.lean", "Lib/DiscreteSeries/CuspKernel.lean"],
        r"rapid decay|Cuspidality|CuspKernel",
        "Survives directly: cusp kernels, rapid decay on adelic unitary groups, and finite dimensionality."
    ),
    "T1_18_JacquetShalikaAndMultiplicityOne": (
        "ELIMINATED", "live_in_79c", [],
        r"JacquetShalika|jacquetShalika|MultiplicityOne",
        "Eliminated; replaced by explicit simple trace formula comparison (Lib/Adelic/TraceFormula/TraceComparison)."
    ),
    "T1_19_ArthurClozelBaseChange": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean", "Lib/Adelic/TraceFormula/TraceComparison.lean", "New/Spanning/Multiplicities/EqualMultiplicities.lean"],
        r"\bLabesse\b|Arthur.*Clozel|PrimeDegreeTransfer",
        "Full Arthur-Clozel isobaric base change to GL_n replaced by cyclic prime-degree weak U(n)->U(n) transfer (PrimeDegreeTransfer.lean explicitly notes it replaces base change to GL_n)."
    ),
    "T1_20_StrongApproximationSU": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/Adelic/Unitary/WeakApproximation.lean", "Lib/SiegelWeil/Formula/StrongApproximation.lean"],
        r"WeakApproximation|StrongApproximation",
        "Replaced by weak approximation for unitary groups and weak strong approximation with a hyperbolic plane."
    ),
    "T1_21_HasseNormAndLandherr": (
        "SURVIVES", "live_in_79c",
        ["Lib/Adelic/Landherr.lean", "Lib/ClassField/Global/AlbertBrauerHasseNoether.lean"],
        r"\bLandherr\b|AlbertBrauerHasseNoether",
        "Survives directly: Landherr's Hasse principle for Hermitian forms and ABHN/Hasse norm."
    ),
    "T1_22_HeckeTateLFunctions": (
        "SURVIVES", "live_in_79c",
        ["Lib/ClassField/HeckeL/ContinuationAtOne.lean", "Lib/SiegelWeil/Tower/FunctionalEquation.lean"],
        r"ContinuationAtOne|FunctionalEquation|Tate.*thesis",
        "Survives directly: Tate's thesis functional equation and Hecke L-function continuation/nonvanishing at s=1."
    ),
    "T1_23_HeckeLAdicCharacterAndAlcove": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/ClassField/Avatar/LocalGlobalCompatibility.lean", "Lib/ClassField/Global/CMSplittingCharacters.lean"],
        r"LocalGlobalCompatibility|CMSplittingCharacters",
        "l-adic avatars of algebraic Hecke characters survive directly; lowest-alcove modular induction is eliminated."
    ),

    # ---------------- Pillar 2 (12 clusters) ----------------
    "T2_01_HironakaResolutionPrincipalisation": (
        "ELIMINATED", "flagged_partial_cut_2of4", [],
        r"\bHironaka\b|ResolutionOfSingularities|principalis|principaliz|\bResK\b",
        "COMPLETELY ELIMINATED (0 hits). Static DAG audit flagged 2/4 Hironaka entry leaves redundant & removed them; condensation eliminated the entire Arakelov/Hironaka height tower."
    ),
    "T2_02_ToroidalCompactificationPEL": (
        "ELIMINATED", "live_in_79c", [],
        r"toroidal|Compactification|Ash.*Mumford",
        "ELIMINATED: integral PEL Kuga-Sato models built analytically via Mumford theta-null embeddings without toroidal compactification."
    ),
    "T2_03_SerreGAGAAndFormalAlgebraisation": (
        "ELIMINATED", "live_in_79c", [],
        r"\bGAGA\b|formalAlgebraisation|Grothendieck.*formal",
        "ELIMINATED: replaced by direct Mumford theta-function normal generation & arc extension."
    ),
    "T2_04_MoriwakiArithmeticHilbertSamuel": (
        "ELIMINATED", "live_in_79c", [],
        r"\bMoriwaki\b|HilbertSamuel|Gillet.*Soule|\bArakelov\b",
        "ELIMINATED: entire Arakelov arithmetic Hilbert-Samuel tower replaced by adelic twisted lattices (Bost/Laurent)."
    ),
    "T2_05_NefRiemannRochAndNumerics": (
        "ELIMINATED", "live_in_79c", [],
        r"nefRR|nefNumerics|chernDegreeComplex",
        "ELIMINATED together with the Arakelov height tower."
    ),
    "T2_06_PoincareLelongAndChernWeil": (
        "ELIMINATED", "live_in_79c", [],
        r"PoincareLelong|poincareLelong|ChernWeil|goodChernWeil",
        "ELIMINATED together with the Arakelov height tower."
    ),
    "T2_07_NadelVanishingAndPointSeparation": (
        "ELIMINATED", "live_in_79c", [],
        r"\bNadel\b|\bAngehrn\b|nonKlt",
        "ELIMINATED together with the Arakelov height tower."
    ),
    "T2_08_OhsawaTakegoshiL2Extension": (
        "ELIMINATED", "live_in_79c", [],
        r"\bOhsawa\b|\bTakegoshi\b|l2Extension",
        "ELIMINATED together with the Arakelov height tower."
    ),
    "T2_09_ChowFormExistence": (
        "ELIMINATED", "live_in_79c", [],
        r"chowForm|ChowForm|htCard",
        "ELIMINATED; replaced by direct Siegel's lemma / Bombieri-Vaaler lattice height counting."
    ),
    "T2_10_AbelianSchemeDualityAndPolarisation": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/Shimura/AbelianScheme/IsogenyFlatness.lean", "Lib/Shimura/IntegralModel/UniversalFamily.lean", "Lib/Shimura/ThetaModuli/UniversalFamily.lean"],
        r"IsogenyFlatness|ThetaModuli|ArcExtension",
        "General dual abelian scheme theory replaced by concrete theta-null polarised abelian schemes over Shimura varieties."
    ),
    "T2_11_GrothendieckSemistableReduction": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/Shimura/GoodReduction/MultiplicativeNorm.lean", "Lib/Shimura/ArcExtension.lean"],
        r"GoodReduction|ArcExtension",
        "Full Grothendieck semistable reduction eliminated; replaced by analytic good reduction of unitary PEL abelian varieties without toric degeneration (after Lan/Kottwitz/Serre-Tate)."
    ),
    "T2_12_AbelianDeRhamAndGrothendieckDeformation": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/Shimura/Deformation/TangentBound.lean", "Lib/Cohomology/Hodge/FixedPointFormula.lean"],
        r"TangentBound|Serre[–-]Tate|Drinfeld.*lemma",
        "Grothendieck-Messing crystal deformation replaced by Serre-Tate/Lubin-Tate tangent parameter bound (<= n-1) and Hodge cohomology."
    ),

    # ---------------- Pillar 3 (9 clusters) ----------------
    "T3_01_LocalLanglandsGLn": (
        "ELIMINATED", "calibrated_surrogate", [],
        r"recTExists|LocalLanglands|\bHenniart\b",
        "ELIMINATED: LabelCompatibility.lean explicitly proves tame/Iwahori local-global compatibility 'without the local Langlands correspondence'; the RecTExists surrogate calibrated in Table 10 is gone."
    ),
    "T3_02_BhattScholzePrismaticCrystalline": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/PadicComparison/Crystalline/ComparisonMap.lean", "Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean", "Lib/PadicComparison/HodgeTate/PeriodMap.lean"],
        r"Bhatt[–-]Morrow[–-]Scholze|ComparisonMap|PeriodMatrixFrame",
        "Full prismatic Dieudonne-Hodge equivalence eliminated; ComparisonMap.lean explicitly notes only crystallinity on p-adic test rings (no filtration, no identification with crystalline cohomology) alongside Kisin modules."
    ),
    "T3_03_FontaineBergerPadicHodge": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean", "Lib/PadicHodge/Crystalline/Regularity.lean", "Lib/PadicHodge/Limit/TraceLimit.lean"],
        r"\bFontaine\b|\bBerger\b|DeRhamPeriods|TraceLimit",
        "Fontaine period rings and Berger/T. Liu crystalline limits survive, while Berger's de Rham -> potentially semistable theorem and Fargues exact sequence are absent (killing polynomials substitute for Weil-Deligne)."
    ),
    "T3_04_ClozelPurityAndCohomological": (
        "ELIMINATED", "live_in_79c", [],
        r"ClozelPurity|clozelPurity|clozelCohomological",
        "ELIMINATED as a standalone input; Galois representations attached directly via Chenevier-Harris / Labesse / Shimura variety cohomology."
    ),
    "T3_05_GlobalArtinReciprocityAndRayClass": (
        "SURVIVES", "live_in_79c",
        ["Lib/ClassField/Global/ArtinReciprocity.lean", "Lib/ClassField/Global/ExistenceTheorem.lean", "Lib/ClassField/Local/ArtinMap.lean"],
        r"ArtinReciprocity|ExistenceTheorem|ArtinMap",
        "Survives directly: full local and global class field theory (ABHN, Artin reciprocity, existence)."
    ),
    "T3_06_ChebotarevDensity": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/ClassField/Global/Chebotarev.lean"],
        r"\bChebotarev\b",
        "Narrowed to qualitative existence form (lemma New.chebotarev in Lib/ClassField/Global/Chebotarev.lean: density of degree-one Frobenii in Gal(Omega/K) via Deuring reduction, explicitly with no quantitative density value)."
    ),
    "T3_07_MainTheoremCMAndClassFieldTheory": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/CM/ChowlaSelberg.lean", "Lib/CM/GoodReduction.lean", "Lib/CM/Integrality/TorsionValues.lean", "Lib/CM/Integrality/IntegralSections.lean"],
        r"ChowlaSelberg|\bWeber\b|IntegralSections",
        "Narrowed to elliptic CM without Shimura reciprocity (grh/INDEX.md explicitly labels Lib/CM/ChowlaSelberg 'main theorem of complex multiplication for elliptic curves, without the reciprocity law'), together with Weber/Siegel units, Chowla-Selberg, and integral theta sections."
    ),
    "T3_08_DeligneRibetPAdicLValues": (
        "SUBSTITUTED", "live_in_79c",
        ["New/Congruences/Selmer/ClassSums.lean", "Lib/Cyclotomic/Voronoi.lean"],
        r"DeligneRibet|\bVoronoi\b|Katz.*p-adic L-functions",
        "Deligne-Ribet replaced by Katz CM p-adic L-value theta elements (Bertolini-Darmon/Chida-Hsieh) and Voronoi congruence."
    ),
    "T3_09_GelfandKazhdanContragredient": (
        "ELIMINATED", "flagged_partial_cut_1dead", [],
        r"GelfandKazhdan|gelfandKazhdan",
        "ELIMINATED (dead GKD leaf already cut in Stage 1; remaining contragredient wrapper absent)."
    ),

    # ---------------- Pillar 4 (8 clusters) ----------------
    "T4_01_WeilRepresentationUnitaryPairs": (
        "SURVIVES", "live_in_79c",
        ["Lib/Weil/Construction/WeilOperators.lean", "Lib/Weil/MixedModel/ThetaInvariance.lean", "Lib/Weil/Fock/OscillatorPair.lean"],
        r"WeilOperators|ThetaInvariance|OscillatorPair",
        "Survives directly: adelic Weil representation, mixed/Fock models, and invariant theta functional."
    ),
    "T4_02_HoweDualityRealAndGL": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/DiscreteSeries/Theta/LocalCorrespondence.lean", "Lib/Weil/Unramified/HeckeTransfer.lean", "Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean"],
        r"LocalCorrespondence|HeckeTransfer|\bHowe\b",
        "Full Howe duality replaced by real discrete-series joint-harmonics theta correspondence, unramified GL_n Hecke transfer, and Rallis tower property."
    ),
    "T4_03_SiegelWeilUnitaryConvergent": (
        "SURVIVES", "live_in_79c",
        ["Lib/SiegelWeil/Formula/WeilRange.lean", "Lib/SiegelWeil/OneVector/SiegelClassSum.lean", "Lib/SiegelWeil/RallisInner/Doubling.lean"],
        r"WeilRange|SiegelClassSum|RallisInner",
        "Survives directly: convergent unitary Siegel-Weil formula, Siegel class sums, and Rallis inner product formula."
    ),
    "T4_04_SiegelReductionUnitary": (
        "SURVIVES", "live_in_79c",
        ["Lib/SiegelWeil/Formula/WeilRange.lean", "Lib/Adelic/Reduction/FiniteVolume.lean"],
        r"Siegel sets|FiniteVolume|Adelic\.Reduction",
        "Survives directly: adelic reduction theory, finite covolume, and existence of Siegel sets for unitary groups."
    ),
    "T4_05_SiegelEisensteinContinuation": (
        "ELIMINATED", "live_in_79c", [],
        r"siegelEisenstein|SiegelEisenstein",
        "ELIMINATED: Siegel Eisenstein meromorphic continuation & boundary limits bypassed; convergent Weil-range doubling suffices."
    ),
    "T4_06_UnramifiedDoublingGL": (
        "SURVIVES", "live_in_79c",
        ["Lib/SiegelWeil/RallisInner/Doubling.lean", "Lib/SiegelWeil/RallisInner/SharpData.lean", "Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean"],
        r"SiegelWeil\.RallisInner|RallisSeries|rallisInner",
        "Survives directly: Rallis doubling inner product formula and unramified coset series."
    ),
    "T4_07_SiegelKlingenRationality": (
        "ELIMINATED", "live_in_79c", [],
        r"SiegelKlingen|siegelKlingen",
        "ELIMINATED completely."
    ),
    "T4_08_ThetaLiftNonvanishingKernel": (
        "SURVIVES", "live_in_79c",
        ["Lib/SiegelWeil/RallisInner/SharpData.lean", "New/Determinant/Chain/ChainNorms.lean", "New/UpperBound/Seesaw/SeesawIdentity.lean"],
        r"ChainNorms|SeesawIdentity|RallisInner\.SharpData",
        "Survives directly: nonvanishing of sharp-data unitary theta lifts and norm/seesaw chain bounds."
    ),

    # ---------------- Pillar 5 (8 clusters) ----------------
    "T5_01_PoitouTateGlobalDuality": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean", "Lib/ClassField/GreenbergWiles/CocycleCounts.lean"],
        r"\bPoitou\b|SplitPrimeReciprocity|CocycleCounts",
        "Full 9-term Poitou-Tate global duality eliminated (0 formal defs), replaced by an explicit split-prime reciprocity / Greenberg-Wiles cocycle bound."
    ),
    "T5_02_LocalTateDuality": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/ClassField/LocalDuality/DualityInequality.lean", "Lib/ClassField/LocalDuality/CrystallineDuality.lean"],
        r"DualityInequality|CrystallineDuality|ClassField\.LocalDuality",
        "Full TateCohomology library eliminated (0 hits); replaced by degree-1 local Tate duality as an upper-bound inequality."
    ),
    "T5_03_LocalAndGlobalEulerCharacteristic": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/ClassField/GaloisCohomology/TateIndexFormula.lean", "Lib/General/Algebra/CartanMap.lean"],
        r"TateIndexFormula|CartanMap",
        "Full global Euler-Poincare characteristic replaced by local Tate index formula and finite-group Cartan map."
    ),
    "T5_04_LocalAndGlobalCohomologyFiniteness": (
        "SURVIVES", "live_in_79c",
        ["Lib/ClassField/LocalDuality/KummerFiniteness.lean", "Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean", "New/Congruences/Selmer/OneSystem.lean"],
        r"KummerFiniteness|TameSelmerCocycles|finite_selmerModule",
        "Survives directly: Kummer finiteness, tame Selmer cocycle finiteness, and global Selmer module finiteness."
    ),
    "T5_05_UnramifiedLocalOrthogonality": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/ClassField/Global/ArtinMap.lean", "Lib/ClassField/LocalDuality/CrystallineDuality.lean"],
        r"unramifiedOrthogonality|CrystallineDuality|DualityInequality",
        "Full H^1_ur self-orthogonality under local Tate pairing replaced by one-sided global character annihilation (ArtinMap.lean) and product-of-orders crystalline duality bounds (CrystallineDuality.lean explicitly notes mutual annihilation is not stated)."
    ),
    "T5_06_BlochKatoLocalExponential": (
        "SURVIVES", "live_in_79c",
        ["Lib/PadicHodge/BlochKato.lean", "New/Congruences/LocalLoss/CrystallineDefect.lean"],
        r"PadicHodge\.BlochKato|CrystallineDefect",
        "Survives directly: Bloch-Kato finite local condition and rank formula."
    ),
    "T5_07_FerreroWashington": (
        "ELIMINATED", "live_in_79c", [],
        r"\bFerrero\b|ferreroWashington",
        "ELIMINATED completely (0 hits in both grh/ and grh-compact/; odd-Sha bounded directly via Kolyvagin-Rubin/Stickelberger)."
    ),
    "T5_08_TaylorWilesKatoSelmerBounds": (
        "SUBSTITUTED", "live_in_79c",
        ["Lib/GaloisRep/TaylorWiles.lean", "New/Congruences/FirstOrder/TrianglePrimes.lean", "New/Congruences/FirstOrder/RibetElement.lean", "New/Congruences/Selmer/Descent.lean", "Lib/Cyclotomic/OddSha.lean"],
        r"TaylorWiles|RibetElement|\bKolyvagin\b|OddSha",
        "Taylor-Wiles freeness & Selmer descent survive directly; Kato Sp_4 Euler system replaced by Ribet's method + Kolyvagin-Rubin Gauss-sum Euler system + Stickelberger odd-Sha bound."
    ),
}

# All 16 structurally dead leaves from 79c751e0; each ELIMINATED_CONCEPT leaf carries an
# explicit anchored regex pattern verified to have 0 hits across both grh/src/ and grh-compact/src/.
# Note on cuspidalMirabolic: the bare word `mirabolic` appears in grh/src/ for an unrelated
# level-structure subgroup, so the anchored pattern tests `cuspidalMirabolic|CuspidalMirabolic`.
DEAD16_CONCEPTS = {
    "GlobalTheory.metaplecticRepresentation_holds": ("SURVIVES_CONCEPT", "Lib/Weil/Construction/WeilOperators.lean", None),
    "UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm": ("SURVIVES_CONCEPT", "Lib/SiegelWeil/RallisInner/Doubling.lean", None),
    "GlobalTheory.kudlaSplittingSplitUnitary": ("SURVIVES_CONCEPT", "Lib/Weil/MixedModel/ThetaInvariance.lean", None),
    "GlobalTheory.Published.StoneVonNeumann_holds": ("ELIMINATED_CONCEPT", None, r"StoneVonNeumann|Stone[– -]von[ -]Neumann"),
    "UpperTheory.Lit.linnik": ("ELIMINATED_CONCEPT", None, r"\blinnik\b|UpperTheory\.Lit\.linnik"),
    "GlobalTheory.Published.weylBranching_holds": ("SURVIVES_CONCEPT", "Lib/GLn/Branching/IntegralMap.lean", None),
    "GlobalTheory.HolDS.holomorphicDiscreteSeries_holds": ("SURVIVES_CONCEPT", "Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean", None),
    "GlobalTheory.gkGlobalisation_holds": ("ELIMINATED_CONCEPT", None, r"gkGlobalisation|gkGlobalization"),
    "CompanionTheory.Mirab.cuspidalMirabolic": ("ELIMINATED_CONCEPT", None, r"cuspidalMirabolic|CuspidalMirabolic"),
    "GlobalTheory.Published.thetaRationalInvariance_holds": ("SURVIVES_CONCEPT", "Lib/Weil/DualPair/GaloisLaw.lean", None),
    "GlobalTheory.Published.hermitianLocalGlobal_holds": ("SURVIVES_CONCEPT", "Lib/Adelic/Landherr.lean", None),
    "GlobalTheory.Published.quadraticClassFieldTheory_holds": ("SURVIVES_CONCEPT", "Lib/ClassField/Global/ArtinReciprocity.lean", None),
    "GlobalTheory.CompanionTheory.CM.idealInvariantsOneOrbit": ("SURVIVES_CONCEPT", "Lib/CM/ChowlaSelberg.lean", None),
    "GlobalTheory.CompanionTheory.Glob.discreteSeriesLowestKType": ("SURVIVES_CONCEPT", "Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean", None),
    "GlobalTheory.LogDerOneProof.logDerOne_holds": ("SURVIVES_CONCEPT", "Lib/ClassField/HeckeL/ContinuationAtOne.lean", None),
    "PositivityTheory.PRW.GKD.gelfandKazhdanDual_of_multiplicityOne": ("ELIMINATED_CONCEPT", None, r"gelfandKazhdan|GelfandKazhdan"),
}

# All 27 tracked archive landmarks from Table 13 (Stages 1-3 live cuts) plus key 79c751e0 wrapper
# names cited in §3.4 (ThetaLocalInputs, LiteratureCMHypothesis).
LANDMARKS_27 = [
    (1, "Hironaka", "PositivityTheory.Resplug.ResolutionBlowup.resolutionCharZero", r"resolutionCharZero"),
    (2, "Hironaka", "PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_closed", r"principalisationCharZero_closed"),
    (3, "P", "PositivityTheory.PRW.GKD.gelfandKazhdanDual_of_multiplicityOne", r"gelfandKazhdanDual_of_multiplicityOne"),
    (4, "F", "CompanionTheory.Mirab.cuspidalMirabolic", r"cuspidalMirabolic"),
    (5, "F", "GlobalTheory.CompanionTheory.CM.idealInvariantsOneOrbit", r"idealInvariantsOneOrbit"),
    (6, "F", "GlobalTheory.CompanionTheory.Glob.discreteSeriesLowestKType", r"discreteSeriesLowestKType"),
    (7, "F", "GlobalTheory.HolDS.holomorphicDiscreteSeries_holds", r"holomorphicDiscreteSeries_holds"),
    (8, "F", "GlobalTheory.LogDerOneProof.logDerOne_holds", r"logDerOne_holds"),
    (9, "F", "GlobalTheory.Published.StoneVonNeumann_holds", r"StoneVonNeumann_holds"),
    (10, "F", "GlobalTheory.Published.hermitianLocalGlobal_holds", r"hermitianLocalGlobal_holds"),
    (11, "F", "GlobalTheory.Published.quadraticClassFieldTheory_holds", r"quadraticClassFieldTheory_holds"),
    (12, "F", "GlobalTheory.Published.thetaRationalInvariance_holds", r"thetaRationalInvariance_holds"),
    (13, "F", "GlobalTheory.Published.weylBranching_holds", r"weylBranching_holds"),
    (14, "F", "GlobalTheory.gkGlobalisation_holds", r"gkGlobalisation_holds"),
    (15, "F", "GlobalTheory.kudlaSplittingSplitUnitary", r"kudlaSplittingSplitUnitary"),
    (16, "F", "GlobalTheory.metaplecticRepresentation_holds", r"metaplecticRepresentation_holds"),
    (17, "F", "UpperTheory.Lit.linnik", r"\blinnik\b|UpperTheory\.Lit\.linnik"),
    (18, "F", "UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm", r"rallis_of_dm"),
    (19, "cm", "UpperTheory.One.Join.cm_abelian_inputs_from_literature", r"cm_abelian_inputs_from_literature"),
    (20, "cm", "GlobalTheory.GaussManinTop.main", r"GaussManinTop"),
    (21, "cm", "UpperTheory.Lit.serreTateGoodReduction", r"serreTateGoodReduction"),
    (22, "Stickel.", "UpperTheory.V.Odd.stickBound", r"\bstickBound\b"),
    (23, "Stickel.", "UpperTheory.V.Odd.StickBound", r"\bStickBound\b"),
    (24, "Stickel.", "UpperTheory.V.Odd.thmBcFree_of", r"thmBcFree_of"),
    (25, "Stickel.", "UpperTheory.V.ThmBc", r"\bThmBc\b"),
    (26, "Stickel.", "UpperTheory.V.ThmBcFree", r"\bThmBcFree\b"),
    (27, "Stickel.", "UpperTheory.V.thmBc_iff", r"thmBc_iff"),
]

ARCHIVE_WRAPPERS = [
    ("Hironaka", r"\bHironaka\b"),
    ("ResolutionOfSingularities", r"ResolutionOfSingularities"),
    ("ThetaLocalInputs", r"\bThetaLocalInputs\b"),
    ("LiteratureCMHypothesis", r"\bLiteratureCMHypothesis\b"),
    ("ThmBc", r"\bThmBc\b"),
    ("stickBound", r"\bstickBound\b"),
]


def load_corpus(root: Path, label: str) -> tuple[dict[str, str], str, dict[str, int]]:
    src_dir = root / "src"
    if not src_dir.is_dir():
        raise SystemExit(f"ERROR: Missing {label} src directory: {src_dir}")
    files = sorted(src_dir.rglob("*.lean"), key=lambda p: p.relative_to(src_dir).as_posix().encode("utf-8"))
    if not files:
        raise SystemExit(f"ERROR: Empty {label} src directory (0 .lean files): {src_dir}")
    corpus = {}
    tree_h = hashlib.sha256()
    raw_lines = nonblank_lines = code_lines = 0
    for p in files:
        rel = p.relative_to(src_dir).as_posix()
        raw_bytes = p.read_bytes()
        # Normalize CRLF -> LF for OS-independent content hash and line counting
        lf_bytes = raw_bytes.replace(b"\r\n", b"\n")
        fh = hashlib.sha256(lf_bytes).hexdigest()
        tree_h.update(f"{fh}  {rel}\n".encode("utf-8"))
        txt = lf_bytes.decode("utf-8", errors="replace")
        corpus[rel] = txt
        lines = txt.splitlines()
        raw_lines += len(lines)
        nonblank_lines += sum(1 for ln in lines if ln.strip())
        # Lean 4 nested-comment + line-comment + string-literal lexer
        out = []; i = 0; n = len(txt); depth = 0; in_str = False
        while i < n:
            if depth == 0 and not in_str and txt[i] == '"':
                in_str = True; out.append(txt[i]); i += 1
            elif in_str:
                if txt[i] == "\\" and i + 1 < n:
                    out.append(txt[i:i+2]); i += 2
                else:
                    if txt[i] == '"': in_str = False
                    out.append(txt[i]); i += 1
            elif depth == 0 and txt[i:i+2] == "--":
                while i < n and txt[i] != "\n": i += 1
            elif txt[i:i+2] == "/-":
                depth += 1; i += 2
            elif depth > 0 and txt[i:i+2] == "-/":
                depth -= 1; i += 2
            elif depth == 0:
                out.append(txt[i]); i += 1
            else:
                if txt[i] == "\n": out.append("\n")
                i += 1
        code_lines += sum(1 for ln in "".join(out).splitlines() if ln.strip())
    return corpus, tree_h.hexdigest(), {
        "files": len(files),
        "raw_lines": raw_lines,
        "nonblank_lines": nonblank_lines,
        "non_comment_code_lines": code_lines,
    }


def detect_git_commit(root: Path) -> str | None:
    for cand in [root, root.parent]:
        if (cand / ".git").exists():
            r = subprocess.run(["git", "-C", str(cand), "rev-parse", "HEAD"], capture_output=True, text=True)
            if r.returncode == 0:
                return r.stdout.strip()
    return None


def grep_corpus(corpus: dict[str, str], pattern: str, flags: int = re.IGNORECASE) -> list[str]:
    rx = re.compile(pattern, flags)
    return [rel for rel, txt in corpus.items() if rx.search(txt)]


def run_audit(json_60: Path, grh_root: Path, compact_root: Path, out_json: Path | None) -> dict:
    grh_corpus, grh_tree_sha, grh_counts = load_corpus(grh_root, "grh")
    compact_corpus, compact_tree_sha, compact_counts = load_corpus(compact_root, "grh-compact")
    git_head = detect_git_commit(grh_root)

    data60 = json.loads(json_60.read_text(encoding="utf-8"))
    all_clusters = []
    for pillar_name, items in data60["canonical_pillars"].items():
        for it in items:
            all_clusters.append((pillar_name, it["id"], it["description"], len(it["raw_certificate_leaves"]), it["total_val_dag_nodes"]))
    for cid, desc, leaves in data60["host_bound_additional_pillars"]:
        all_clusters.append(("Pillar5_GaloisCohomologyDuality", cid, desc, len(leaves), None))

    assert len(all_clusters) == 60
    assert set(c[1] for c in all_clusters) == set(MAP_60.keys())

    records = []
    pillar_counts = {}
    total_counts = Counter()
    for pillar, cid, desc, n_leaves, dag_nodes in all_clusters:
        status, audit_79c, files, regex, note = MAP_60[cid]
        for f in files:
            assert f in grh_corpus, f"Cited file missing in grh/src/: {f} (cluster {cid})"
        grh_hits = grep_corpus(grh_corpus, regex)
        compact_hits = grep_corpus(compact_corpus, regex)
        if status == "ELIMINATED":
            if grh_hits or compact_hits:
                raise SystemExit(f"[UNEXPECTED HIT ON ELIMINATED CLUSTER] {cid}: grh={grh_hits[:5]}, compact={compact_hits[:5]}")
        else:
            assert len(files) >= 1, f"Non-eliminated cluster {cid} must cite concrete grh/ files!"
        records.append({
            "pillar": pillar,
            "id": cid,
            "description": desc,
            "leaves_79c": n_leaves,
            "dag_nodes_79c": dag_nodes,
            "audit_79c_flag": audit_79c,
            "condensed_status": status,
            "grh_cited_files": files,
            "regex_pattern": regex,
            "grh_grep_hit_count": len(grh_hits),
            "compact_grep_hit_count": len(compact_hits),
            "grh_grep_sample": grh_hits[:5],
            "note": note,
        })
        pillar_counts.setdefault(pillar, Counter())[status] += 1
        total_counts[status] += 1

    # Mechanical Tier (B) audit of all 16 dead leaves
    dead16 = list(data60["globally_dead_leaves"].keys())
    assert len(dead16) == 16
    dead16_details = {}
    for k, (st, f, pat) in DEAD16_CONCEPTS.items():
        assert k in dead16
        if st == "SURVIVES_CONCEPT":
            assert f in grh_corpus, f"Dead-16 surviving concept file missing: {f}"
            dead16_details[k] = {"status": st, "grh_file": f}
        else:
            assert pat is not None
            gh = grep_corpus(grh_corpus, pat)
            ch = grep_corpus(compact_corpus, pat)
            if gh or ch:
                raise SystemExit(f"[UNEXPECTED HIT ON ELIMINATED DEAD-16] {k}: grh={gh[:5]}, compact={ch[:5]}")
            dead16_details[k] = {
                "status": st,
                "grh_file": None,
                "regex_pattern": pat,
                "grh_grep_hit_count": 0,
                "compact_grep_hit_count": 0,
            }

    # Mechanical Tier (B) audit of all 27 tracked landmarks (exact full name + anchored leaf regex)
    landmarks_audit = []
    for idx, grp, fqname, pat in LANDMARKS_27:
        full_pat = re.escape(fqname) + "|" + pat
        gh = grep_corpus(grh_corpus, full_pat, flags=0)
        ch = grep_corpus(compact_corpus, full_pat, flags=0)
        if gh or ch:
            raise SystemExit(f"[UNEXPECTED HIT ON LANDMARK #{idx}] {fqname}: grh={gh[:5]}, compact={ch[:5]}")
        landmarks_audit.append({
            "index": idx,
            "cut_group": grp,
            "full_name": fqname,
            "regex_pattern": full_pat,
            "grh_grep_hit_count": 0,
            "compact_grep_hit_count": 0,
        })

    # Mechanical Tier (B) audit of the 6 named archive wrapper identifiers cited in §3.4
    wrappers_audit = []
    for wname, pat in ARCHIVE_WRAPPERS:
        gh = grep_corpus(grh_corpus, pat, flags=0)
        ch = grep_corpus(compact_corpus, pat, flags=0)
        if gh or ch:
            raise SystemExit(f"[UNEXPECTED HIT ON WRAPPER] {wname}: grh={gh[:5]}, compact={ch[:5]}")
        wrappers_audit.append({
            "wrapper": wname,
            "regex_pattern": pat,
            "grh_grep_hit_count": 0,
            "compact_grep_hit_count": 0,
        })

    summary = {
        "schema_version": 2,
        "source_79c751e0_clusters": 60,
        "expected_condensed_commit": EXPECTED_COMMIT,
        "verified_git_commit": git_head,
        "grh_src_tree_sha256": grh_tree_sha,
        "compact_src_tree_sha256": compact_tree_sha,
        "grh_src_files": grh_counts["files"],
        "grh_compact_src_files": compact_counts["files"],
        "corpus_line_counts": {
            "method": "LF-normalized files; non_comment_code_lines strips nested /- ... -/ and -- line comments respecting string literals",
            "grh_src": grh_counts,
            "grh_compact_src": compact_counts,
        },
        "totals_60_clusters": dict(total_counts),
        "by_pillar": {p: dict(c) for p, c in pillar_counts.items()},
        "dead16_summary": dict(Counter(v[0] for v in DEAD16_CONCEPTS.values())),
        "landmarks_27_zero_hits_verified": len(landmarks_audit),
        "archive_wrappers_zero_hits_verified": len(wrappers_audit),
        "clusters": records,
        "dead16_details": dead16_details,
        "landmarks_27_audit": landmarks_audit,
        "archive_wrappers_audit": wrappers_audit,
    }
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    return summary


def _sanitize_temp(s: str, td: str) -> str:
    return s.replace(td, "<TEMP_DIR>").replace(td.replace("\\", "/"), "<TEMP_DIR>").strip()[:160]


def run_self_test(json_60: Path, grh_root: Path, compact_root: Path, self_test_out: Path | None) -> None:
    script = Path(__file__).resolve()
    cases = []
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        # Case 1: Missing --compact-root must fail non-zero
        r_miss = subprocess.run(
            [sys.executable, "-B", str(script), "--json-60", str(json_60),
             "--grh-root", str(grh_root), "--compact-root", str(tdp / "nonexistent")],
            capture_output=True, text=True,
        )
        assert r_miss.returncode != 0, "Expected failure on missing --compact-root!"
        cases.append({"case": "missing_compact_root", "expected_fail": True, "returncode": r_miss.returncode, "stderr_head": _sanitize_temp(r_miss.stderr, td), "pass": True})

        # Copy grh/src to temp for injection tests
        grh_mut = tdp / "grh_mut"
        shutil.copytree(grh_root / "src", grh_mut / "src")
        main_lean = grh_mut / "src/Main.lean"
        orig_main = main_lean.read_text(encoding="utf-8")

        # Case 2: Inject dead-16 eliminated leaf UpperTheory.Lit.linnik
        main_lean.write_text(orig_main + "\n-- injected test: UpperTheory.Lit.linnik\n", encoding="utf-8", newline="\n")
        r_lin = subprocess.run(
            [sys.executable, "-B", str(script), "--json-60", str(json_60),
             "--grh-root", str(grh_mut), "--compact-root", str(compact_root), "--out-json", str(tdp / "c2.json")],
            capture_output=True, text=True,
        )
        assert r_lin.returncode != 0 and "linnik" in (r_lin.stderr + r_lin.stdout), f"Failed to catch linnik: rc={r_lin.returncode} {r_lin.stderr}"
        cases.append({"case": "inject_dead16_linnik", "expected_fail": True, "returncode": r_lin.returncode, "stderr_head": _sanitize_temp(r_lin.stderr, td), "pass": True})

        # Case 3: Inject tracked landmark UpperTheory.V.ThmBc
        main_lean.write_text(orig_main + "\n-- injected test: UpperTheory.V.ThmBc\n", encoding="utf-8", newline="\n")
        r_thm = subprocess.run(
            [sys.executable, "-B", str(script), "--json-60", str(json_60),
             "--grh-root", str(grh_mut), "--compact-root", str(compact_root), "--out-json", str(tdp / "c3.json")],
            capture_output=True, text=True,
        )
        assert r_thm.returncode != 0 and "ThmBc" in (r_thm.stderr + r_thm.stdout), f"Failed to catch ThmBc: rc={r_thm.returncode} {r_thm.stderr}"
        cases.append({"case": "inject_landmark_ThmBc", "expected_fail": True, "returncode": r_thm.returncode, "stderr_head": _sanitize_temp(r_thm.stderr, td), "pass": True})

        # Case 4: Inject eliminated cluster identifier Hironaka
        main_lean.write_text(orig_main + "\n-- injected test: Hironaka\n", encoding="utf-8", newline="\n")
        r_hir = subprocess.run(
            [sys.executable, "-B", str(script), "--json-60", str(json_60),
             "--grh-root", str(grh_mut), "--compact-root", str(compact_root), "--out-json", str(tdp / "c4.json")],
            capture_output=True, text=True,
        )
        assert r_hir.returncode != 0 and "T2_01" in (r_hir.stderr + r_hir.stdout), f"Failed to catch Hironaka: rc={r_hir.returncode} {r_hir.stderr}"
        cases.append({"case": "inject_cluster_Hironaka", "expected_fail": True, "returncode": r_hir.returncode, "stderr_head": _sanitize_temp(r_hir.stderr, td), "pass": True})

    report = {
        "status": "ALL_NEGATIVE_SELF_TESTS_PASSED",
        "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "total_cases": len(cases),
        "cases": cases,
    }
    if self_test_out is not None:
        self_test_out.parent.mkdir(parents=True, exist_ok=True)
        self_test_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"SELF_TEST_PASS: {len(cases)}/{len(cases)} negative regression tests caught injections")


def main():
    repo_root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Empirical 60-cluster, 16-dead-leaf, and 27-landmark audit vs. lsernau/grh-lean (commit 72fead10)")
    ap.add_argument("--json-60", type=Path, default=repo_root / "receipts/structural/textbook_compression_194_to_60.json")
    ap.add_argument("--grh-root", type=Path, required=True, help="Path to lsernau/grh-lean/grh directory")
    ap.add_argument("--compact-root", type=Path, required=True, help="Path to lsernau/grh-lean/grh-compact directory")
    ap.add_argument("--out-json", type=Path, default=repo_root / "receipts/v2_2_upgrades/cluster_60_vs_condensed_cert.json")
    ap.add_argument("--self-test", action="store_true", help="Run negative mutation regression tests in a temp directory")
    ap.add_argument("--self-test-out", type=Path, default=None, help="Optional path to write negative self-test JSON receipt")
    args = ap.parse_args()

    if args.self_test:
        run_self_test(args.json_60, args.grh_root, args.compact_root, args.self_test_out)
        return

    summary = run_audit(args.json_60, args.grh_root, args.compact_root, args.out_json)
    print("=== REFINED 60-CLUSTER / 16-DEAD-LEAF / 27-LANDMARK AUDIT SUMMARY ===")
    print("Totals:", summary["totals_60_clusters"], "sum =", sum(summary["totals_60_clusters"].values()))
    print("Dead-16:", summary["dead16_summary"])
    print("Landmarks 27 zero-hit verified:", summary["landmarks_27_zero_hits_verified"])
    print("Wrappers zero-hit verified:", summary["archive_wrappers_zero_hits_verified"])
    print("Line counts:", summary["corpus_line_counts"]["grh_src"], summary["corpus_line_counts"]["grh_compact_src"])
    print(f"Wrote {args.out_json}")


if __name__ == "__main__":
    main()
