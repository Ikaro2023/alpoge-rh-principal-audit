# Offline Mathlib Community PR Master Roadmap

**Date:** 2026-11-27  
**Governance Rule:** Strictly **offline preparation only** — **NO** external pull requests, forks, or GitHub issues have been opened against `leanprover-community/mathlib4` or any third-party repository. Every item below awaits explicit human author review, license/attribution confirmation, and rebase onto current `mathlib4` `master`.

This roadmap organizes **all ready Mathlib community contribution candidates** generated or extracted across our multi-paper research campaign, ordered strictly from **easiest / fastest maintainer acceptance** (Tier 1) to **highest mathematical impact & engineering effort** (Tier 6), plus a bonus Tier 7 indexing the cleanest newly audited modules from `lsernau/grh-lean` (see [LSERNAU_LIB_USABILITY_AUDIT.md](LSERNAU_LIB_USABILITY_AUDIT.md)).

> **Paper 2 archive scope note:** In this Paper 2 `v2.2.0` archive, only the **89 verbatim extracted `79c751e0` upstream modules** (Candidates 1, 4, and 6, content-indexed by SHA-256 in [STANDALONE_EXTRACT_BUILD_RECEIPT.json](STANDALONE_EXTRACT_BUILD_RECEIPT.json) and reproducible via [reproduce_standalone_extracts.py](../../tools/reproduce_standalone_extracts.py)) and the `lsernau/grh-lean` usability audit (Tier 7) belong to Paper 2's direct scope. Candidates 2, 3, and 5 (`KroneckerFpCertV2`, `RabinQuarter`, `SphereFreeBehrend`, `SqrtM5Finite`, `SqrtM23ClassGroup3`, `PadicTateSeparatedWeights`) and external campaign working notes (`O-01.md`, `P2-03.md`, `P2-08.md`, Papers 3–4) are **external multi-paper campaign artifacts** whose sources and five-kernel receipts are **not shipped** in Paper 2 `v2.2.0`; their reported statuses below are external campaign cross-references only.

---

## Executive Summary Table (Ordered Easiest Acceptance → Highest Impact)

| Rank | PR Family | Files | Total Lines | Verified Build Status (Lean 4.33.1 / Mathlib `0df444a3`) | Est. Split PRs | Target Mathlib Path(s) | Provenance & License Prerequisite |
|---:|---|---:|---:|---|---:|---|---|
| **1** | **`SaturationByPowers`** | 1 | 19 | **1/1 `lean` + `leanchecker` PASS** (`0` external imports) | 1 PR | `Mathlib/RingTheory/Ideal/Saturation.lean` (or `Colon.lean`) | Extracted from Alpöge Nov 20 archive `79c751e0` (does **not** inherit `lsernau/grh-lean`'s Apache-2.0); **requires explicit upstream license & attribution clearance** |
| **2** | **`KroneckerFpCertV2`** | 1 (+ generator) | 2,822 | **Wave 2 5/5 checks PASS** (4 codebases, 17/17 targets, 0 warnings, 0 `native_decide`) | 2–3 PRs | `Mathlib/FieldTheory/Finite/RabinIrreducibility.lean` + `Mathlib/Algebra/Polynomial/KroneckerCert.lean` (or standalone Lean 4 package) | **Campaign code** (builds on earlier campaign v1 implementation; **no standalone LICENSE grant file yet attached** — awaits explicit license grant & Mathlib AI-disclosure compliance) |
| **3** | **`RabinQuarter` & `SphereFreeBehrend` ($C=12$)** | 2 | 1,172 + 656 = 1,828 | **5/5 checks PASS** (`ALL_5_PASSED = true`, 0 `sorry`, `{propext, Classical.choice, Quot.sound}`) | 2–3 PRs | `Mathlib/NumberTheory/Primality/RabinStrongLiar.lean` & `Mathlib/Combinatorics/Additive/Behrend.lean` | **Campaign code** (`SphereFreeBehrend` updates 1 deprecated import `Mathlib.Data.Real.Sqrt → Mathlib.Analysis.Real.Sqrt`; **awaits explicit LICENSE grant file** & Mathlib AI-disclosure compliance) |
| **4** | **`GroundTheory.FunctionField`** | 12 | 3,849 | **12/12 `lean` + 12/12 `leanchecker` PASS** (`0` external imports!) | 3–4 PRs | `Mathlib/FieldTheory/FunctionField/{Places,Divisors,Repartition,WeilDifferential,RiemannRoch}.lean` | Extracted from Alpöge `79c751e0`; **requires explicit upstream license & Levent Alpöge attribution clearance** |
| **5** | **`SqrtM5Finite`, `SqrtM23ClassGroup3`, `PadicTateSeparatedWeights`** | 3 | 558 + 1,603 + 549 = 2,710 | **5/5 checks PASS on all 3** (`ALL_5_PASSED = true`, 0 warnings!) | 3–4 PRs (or Archive/Examples) | `Archive/Examples/` (concrete non-UFD ideal-order & finite $S$-unit comparisons) + `Mathlib/NumberTheory/Padics/TateTheta.lean` (separated-weights Tate cover) | **Campaign code**; **awaits explicit LICENSE grant file** & Mathlib AI-disclosure compliance |
| **6** | **`RoS_Foundations` & `GroundTheory.TateCohomology`** | 20 + 56 = 76 | 4,812 + 8,755 = 13,567 | **76/76 `lean` + 10/10 flagship `leanchecker` PASS** (`0` external imports!) | 10–14 PRs | `Mathlib/AlgebraicGeometry/Blowup/` & `Mathlib/RepresentationTheory/GroupCohomology/Tate/` | Extracted from Alpöge `79c751e0`; **requires explicit upstream license & Levent Alpöge attribution clearance** |
| *(7)* | *Bonus: `lsernau/grh-lean` gems (`AbelianScheme`, `ComplexTheta`, `HallAlgebra`)* | 4 + 2 + 1 | 1,768 + 1,526 + 1,115 | Machine-checked in Lean `v4.35.0` / Mathlib `56a00585` (not yet standalone-extracted) | 6–8 PRs | `Mathlib/AlgebraicGeometry/AbelianScheme/`, `Mathlib/Analysis/Complex/Theta.lean`, `Mathlib/RepresentationTheory/HallAlgebra.lean` | Explicit **Apache-2.0** (`Copyright 2026 Anthropic, PBC`, preserve `NOTICE`/`ATTRIBUTION.md` & mark edits per §4); requires stripping `Lib/Speed.lean`, API alignment, & Mathlib AI-disclosure compliance |

---

## Detailed Candidate Breakdown & PR Split Plans

### Candidate 1: `SaturationByPowers` (Easiest Acceptance — Warm-up PR)
- **Source (read-only):** `<WORKSTATION_WORK>/mathlib_extract/src/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SaturationByPowers.lean` (19 lines; verbatim copy of `79c751e0`, SHA-256 recorded in [STANDALONE_EXTRACT_BUILD_RECEIPT.json](STANDALONE_EXTRACT_BUILD_RECEIPT.json)).
- **Receipt:** `STANDALONE_EXTRACT_BUILD_RECEIPT.json` (`compiled_ok: 1/1`, `leanchecker_ok: 1/1`, `external_non_mathlib_imports: {}`).
- **Content:** Defines `Ideal.saturationByPowers (J : Ideal A) (a : A) : Ideal A` (`{x | ∃ n, a ^ n * x ∈ J}`).
- **PR Polishing Required:**
  - Rename from `UpperTheory.Reformulated.B.SaturationByPowers.saturationByPowers` to `Ideal.saturate` or `Ideal.saturationByPowers` (check existing Mathlib `Ideal.colon` / `Submodule.colon` / `Ideal.comap (algebraMap A (Localization.Away a))` to prove equivalence `(J.map (algebraMap A (Localization.Away a))).comap _ = saturationByPowers J a`!).
  - Replace `import Mathlib` with `import Mathlib.RingTheory.Ideal.Operations` + `import Mathlib.RingTheory.Localization.Away.Basic`.
  - Add ~80 lines of basic API lemmas (`le_saturationByPowers`, `saturationByPowers_idem`, `saturationByPowers_mono`, relation to `Localization.Away`).
- **Licensing Prerequisite:** Archive `79c751e0` does **not** inherit `lsernau/grh-lean`'s Apache-2.0 license by association; confirm upstream license and attribution terms with Levent Alpöge before submitting.

---

### Candidate 2: `KroneckerFpCertV2` (High-Utility External Campaign Infrastructure — Reported Wave 2 Verified, Not Shipped in Paper 2)
- **Source (external campaign, not bundled here):** `<WORKSTATION_WORK>/campaign/T4_mathlib_and_kronecker_v2/KroneckerFpCertV2.lean` (`2,822` lines) + `kronecker_fp_gen.py` + `KRONECKER_FP_CERT_README.md`.
- **Verification:** **Wave 2 5/5 checks PASS** (`wave2_verify/receipts/T4_KroneckerFpCertV2_WAVE2.json`, Lean 4.33.1 `lean` + `leanchecker` + `con-leche --verified` + `con-ron --verified` + `nanoda_bin` across 4 codebases; 17/17 targets, 0 warnings, 0 `sorry`, 0 `native_decide`, `{propext, Classical.choice, Quot.sound}`).
- **Mathematical & Engineering Contributions:**
  1. **Pure algebra (immediate Mathlib PR #2a — ~150 lines!):** `pow_sub_one_dvd_iff_dvd`, `dvd_prime_mem_of_eq_prod_pow`, and **`rabin_irreducible_general`** (Rabin's irreducibility theorem over `(ZMod p)[X]` for **arbitrary positive composite degree `d ≥ 1`**, plus prime-power corollary `rabin_irreducible_prime_pow`). Currently missing from Mathlib's `Mathlib/FieldTheory/Finite/`!
  2. **Kernel polynomial certification engine (PR #2b or standalone Lake library):** Base-`2^w` Kronecker packing (`natPoly_eq_of_eval_eq`, `kronecker_mul_zmod_sound`), single arbitrary-width big-integer bitwise mask digit-bound guard (`coeff_decodeNatPoly_lt_of_land` via `Nat.land`, whose bit width grows with the packed input rather than $O(1)$ bit work), modular arithmetic & exact multiplication (`checkMulAddMod_sound`, `checkMulEq_sound`, `checkFactorChain_sound`, `checkExactPow_sound`), general Bézout coprimality/separability (`checkBezoutOne_sound`, `isCoprime_of_checkBezoutOne`), formal derivative & Horner evaluation (`toPoly_derivList`, `eval_toPoly_eq_evalListMod`), Brent–Kung Frobenius modular composition (`verifyComp_sound`), and **`irreducible_of_generalRabinCert`** — with live concrete `decide +kernel` degree-6 (`X^6 + X + 4`) and degree-12 (`X^12 + X + 2`) irreducibility proofs over `ZMod 1000003`.
- **PR Strategy:** Submit **PR #2a (`rabin_irreducible_general` + `pow_sub_one_dvd_iff_dvd`)** directly to Mathlib (`Mathlib/FieldTheory/Finite/Rabin.lean`), and publish the full certificate engine + Python witness generator as a lightweight Lean 4 / Reservoir package `kronecker-fp-cert` (or split PR #2b into `Mathlib/Tactic/` after Zulip discussion, since Mathlib prefers keeping heavy hex-certificate examples in `Archive/` or external libraries).
- **Licensing Prerequisite:** Campaign code derived from the earlier campaign v1 `KroneckerFpCert` (`emit_kronecker_v2.py:20,33` reads the earlier implementation); **no standalone license instrument is yet attached** (`KroneckerFpCertV2.lean` carries no license header). Awaits an explicit Apache-2.0 license grant file, author sign-off, and Mathlib AI-assistance disclosure before any upstream PR.

---

### Candidate 3: `RabinQuarter` & `SphereFreeBehrend` ($C = 12$) (Campaign Self-Contained Gems — 5/5 Verified)
Both modules are campaign code, already 5/5-check verified (`ALL_5_PASSED = true`), with granular Mathlib imports and clean axiom footprints (both await an explicit standalone `LICENSE` grant file and Mathlib AI-assistance disclosure before any upstream PR):

1. **`RabinQuarter.lean`** (`1,172` lines, SHA-256 `99f5748f169b054e...`, **0 warnings**, 6 exported targets, 5/5 checkers PASS):
   - **Location (read-only):** `<WORKSTATION_HOME>\.gemini\antigravity\scratch\grand_goal_20261125\W2_orbit_and_mathlib_pr\mathlib_prs\pr1_rabin_quarter\RabinQuarter.lean`.
   - **Main theorems:**
     - `card_strongLiars_le_quarter_totient`: for every odd composite `n > 9`, `4 * Nat.card {u : (ZMod n)ˣ // IsStrongLiarUnit n u} ≤ Nat.totient n` (Rabin 1980 / Monier 1980 sharp $1/4$ Miller–Rabin strong-liar bound!).
     - `card_strongPRP_bases_le_quarter_totient`: Finset version over `Finset.range n`.
     - Sharpness boundaries: `strongLiars_nine_card` & `strongLiars_nine_violates_quarter` (`n = 9`: 2 liars, $\varphi(9)=6$, $4\cdot 2 > 6$) and `strongLiars_fifteen_card` & `strongLiars_fifteen_attains_quarter` (`n = 15`: exact equality attainment).
   - **PR Split Plan (2 PRs):**
     - PR #3a (~400 lines): CRT counting of solutions to $x^k \equiv \pm 1 \pmod n$ (`rootOneCount_eq_prod_primeFactors`, `rootNegOneCount_eq_prod_primeFactors`, `totient_eq_prod_primeFactors`).
     - PR #3b (~500 lines): Strong-liar bound `≤ φ(n)/4` for odd composite `n > 9` + sharpness at `n = 9, 15`.

2. **`SphereFreeBehrend.lean`** (`656` lines, SHA-256 `fdaa297f1c06693d...`, 1 deprecated import warning `Mathlib.Data.Real.Sqrt → Mathlib.Analysis.Real.Sqrt`, 7 targets, 5/5 checkers PASS):
   - **Location (read-only):** `<WORKSTATION_HOME>\.gemini\antigravity\scratch\grand_goal_20261125\W2_orbit_and_mathlib_pr\mathlib_prs\pr2_sphere_free_behrend\SphereFreeBehrend.lean`.
   - **Main theorems:**
     - `balanced_base_unique`, `digitMap_injective`, `digitFamily_card`, `digitFamily_noRel` (sphere-free, pigeonhole-free base-$B$ digit-vector family satisfying `NoRel`), `digitFamily_threeAPFree` (3-AP-free Behrend set with zero Euclidean spheres!), and **`sphereFree_hostThickExists_const_twelve`** (explicit constant **$C = 12$**!).
   - **PR Split Plan (1 PR, ~400–500 lines):** Cleanly fits alongside `Mathlib/Combinatorics/Additive/Behrend.lean` (update the single deprecated import `Mathlib.Analysis.Real.Sqrt` and drop the campaign-specific `Alpoge` namespace prefix to `Behrend` / `AddCombinatorics`).

---

### Candidate 4: `GroundTheory.FunctionField` (Highest Immediate Algebraic-Geometry Impact for Mathlib & Paper 4!)
- **Source (read-only):** `<WORKSTATION_WORK>/mathlib_extract/src/GroundTheory/FunctionField/` — **12 files, 3,849 lines** (`1,562 + 1,118 + 1,169`), `0` external non-Mathlib imports (verbatim copies of `79c751e0`, SHA-256s in [STANDALONE_EXTRACT_BUILD_RECEIPT.json](STANDALONE_EXTRACT_BUILD_RECEIPT.json))!
- **Receipt:** `STANDALONE_EXTRACT_BUILD_RECEIPT.json` (`12/12 lean` PASS + **`12/12 leanchecker` PASS**!).
- **Complete File Inventory:**
  - *Places & Valuations (PR #4a — 5 files, 1,562 L):* `PlaceDefs.lean` (490 L), `PlaceBasic.lean` (119 L), `PlaceAbove.lean` (242 L), `PlaceBridge.lean` (372 L), `ValuationAevalSubCoeffZeroLe.lean` (339 L).
  - *Approximation, Sum Formula & Divisors (PR #4b — 4 files, 1,118 L):* `Approximation.lean` (173 L), `PlaceSum.lean` (358 L), `Divisor.lean` (350 L), `DivisorDegree.lean` (237 L).
  - *Repartitions, Weil Differentials & Riemann–Roch / Genus (PR #4c — 3 files, 1,169 L):* `Repartition.lean` (496 L), `WeilDifferential.lean` (440 L), `ExistsBoundDegSubFinrankL.lean` (233 L).
- **Why Highest Priority Impact:** Mathlib currently lacks a unified 1-dimensional algebraic function-field theory with places, divisors, Riemann–Roch spaces `L(D)`, Weil differentials, and geometric genus `genus`. Upstreaming `FunctionField` unlocks canonical genus formalization across algebraic geometry — including future Tier-A formalization of Riemann–Hurwitz and `g(E_p) = 6,631` for Paper 4 (see `O-01.md`)!
- **Engineering & Governance Prerequisites:**
  1. Explicit upstream license confirmation and attribution clearance for Alpöge archive `79c751e0` (which does not inherit `lsernau/grh-lean`'s Apache-2.0 license by association).
  2. Rebase from Mathlib `0df444a3` to `master`, replace `import Mathlib` with granular imports, reconcile `Place` with Mathlib's `FunctionField.HeightOneSpectrum` / `IsDedekindDomain` valuations, and pass `#lint`.

---

### Candidate 5: `SqrtM5Finite`, `SqrtM23ClassGroup3`, and `PadicTateSeparatedWeights` (Campaign Number-Theory Gems — 5/5 Verified)
All three are campaign modules, **0 warnings**, **5/5 checks PASS** (all await an explicit LICENSE grant file and Mathlib AI-assistance disclosure before upstream submission):

1. **`PadicTateSeparatedWeights.lean`** (`549` lines, SHA-256 `2c76cdb7f2346fe6...`, 0 warnings, 52 targets, 5/5 checks PASS):
   - **Location (read-only):** `<WORKSTATION_HOME>\.gemini\antigravity\scratch\grand_goal_20261125\W3_clean_formal_spinoffs\nonufd_hk3\PadicTateSeparatedWeights.lean`.
   - **Content:** Clean, elementary valuation-level presentation of the $p$-adic Tate cover and theta product convergence (`tail_converges`, `theta_translate`, `theta_gauge_periodic`, `theta_fundamental_annulus`, `theta_fundamental_boundary`), divided-power Taylor clearing/decay (`divided_power_clearing`, `divided_power_decay`), and separated-weights rank-1 & rank-2 feasibility (`rank_one_feasible`, `rank_two_feasible`).
   - **Mathlib Fit (PR #5a):** Very clean candidate for `Mathlib/NumberTheory/Padics/TateCurveTheta.lean` once `DiscreteOrder K` is bridged to Mathlib's `AddValuation` / `Valued` API.

2. **`SqrtM23ClassGroup3.lean`** (`1,603` lines, SHA-256 `b97a933ef370e388...`, 0 warnings, 25 targets, 5/5 checks PASS):
   - **Location (read-only):** `<WORKSTATION_HOME>\.gemini\antigravity\scratch\grand_goal_20261125\W3_clean_formal_spinoffs\nonufd_hk3\SqrtM23ClassGroup3.lean`.
   - **Content:** Concrete ideal-theoretic proof that $\mathcal{O}_{\mathbb{Q}(\sqrt{-23})}$ (`QuadraticAlgebra ℤ (-6) 1`) is **not a UFD** (`not_ufd`), exhibits an explicit ideal class of **exact order 3** (`p2_span`, `q2_nonprincipal`, `order_three_witness`, implying the lower divisibility constraint $3 \mid h(\mathbb{Q}(\sqrt{-23}))$ — **note:** this does **not** prove the upper bound $h_K = 3$), and proves finite $S$-unit splitting & census comparisons.
   - **Mathlib Fit (PR #5b):** Ideal candidate for `Mathlib/Archive/Examples/` (or `Mathlib/NumberTheory/NumberField/ClassNumber/Examples.lean`), providing a concrete kernel-verified non-UFD quadratic ring example with an explicit order-3 ideal class ($3 \mid h_K$) alongside the classic $\mathbb{Z}[\sqrt{-5}]$ example.

3. **`SqrtM5Finite.lean`** (`558` lines, SHA-256 `eebfb5b3f8d81f8f...`, 0 warnings, 8 targets, 5/5 checks PASS):
   - **Location (read-only):** `<WORKSTATION_HOME>\.gemini\antigravity\scratch\grand_goal_20261125\W2_orbit_and_mathlib_pr\mathlib_prs\pr3_sqrt_m5_finite\SqrtM5Finite.lean`.
   - **Content:** Finite list comparisons for $S$-unit solutions over $\mathbb{Z}[\sqrt{-5}]$ ($h_K = 2$) with **$S = \{2, 3, 5\}$** (where the prime **$5$ ramifies**, and the sub-census over $\{2, 3\}$ has **63** solutions): pigeonhole reduction, exact count of **309** distinct solutions for $S = \{2, 3, 5\}$ decomposing into **237** class-trivial + **72** class-nontrivial, 39 $(S_3 \times \text{conj})$-orbits, and 99 rational $\mathbb{Q}$-solutions (de Weger 1987/1989). **Scope caveat:** the finite list comparisons in `SqrtM5Finite.lean` do **not** formalize the external universal search bound proving completeness over all $S$-units.
   - **Mathlib Fit (PR #5c):** Best suited for `Archive/Examples/` (or standalone Diophantine companion repo) because it is an explicit concrete finite-list comparison rather than general library infrastructure.

---

### Candidate 6: `RoS_Foundations` & `GroundTheory.TateCohomology` (Large Multi-PR Upstream Libraries from `79c751e0`)
Both libraries were **uniquely preserved in Alpöge's Nov 20 archive `79c751e0`** and **removed completely in `lsernau/grh-lean`** (`P2-03.md`), making their clean standalone extraction (`P2-08.md`) especially valuable to the Lean community:

1. **`RoS_Foundations`** (`20` files, **`4,812` lines**, `0` external non-Mathlib imports, `20/20 lean` + `5/5 flagship leanchecker` PASS):
   - **Location (read-only):** `<WORKSTATION_WORK>/mathlib_extract/src/Development/ResolutionOfSingularities/Foundations/` (verbatim copies of `79c751e0`, SHA-256s in [STANDALONE_EXTRACT_BUILD_RECEIPT.json](STANDALONE_EXTRACT_BUILD_RECEIPT.json)).
   - **Content:** Scheme coproducts & ideal sheaf data (`IdealSheafData.lean`, 540 L), Rees algebra grading (`ReesGrading.lean`, 358 L), affine & global blowups (`AffineBlowup*.lean`, `BlowupExistence.lean` 725 L, `BlowupProper.lean`, `BlowupUniversalProperty.lean`, `BlowupIsoOffCenter.lean`), and `StrictTransform.lean` (91 L).
   - **PR Split Plan (4–5 PRs):**
     - PR #6a: `ReesGrading` + `IdealSheafData` + `SchemeCoproduct` (4 files).
     - PR #6b: `AffineBlowup`, `AffineBlowupCartier`, `AffineBlowupChartPreimages` (3 files).
     - PR #6c: `AffineBlowupProper`, `AffineBlowupUniversal`, `AffineBlowupUniversalLift` (3 files).
     - PR #6d: Global `BlowupBasic`, `BlowupCoproduct`, `BlowupExistence`, `BlowupOpenCover`, `BlowupProper`, `BlowupUniversalProperty`, `BlowupIsoOffCenter` (7–8 files, split into 2 PRs).
     - PR #6e: `StrictTransform` (1 file).

2. **`GroundTheory.TateCohomology`** (`56` files, **`8,755` lines**, `0` external non-Mathlib imports, `56/56 lean` + `5/5 flagship leanchecker` PASS):
   - **Location (read-only):** `<WORKSTATION_WORK>/mathlib_extract/src/GroundTheory/TateCohomology/` (verbatim copies of `79c751e0`, SHA-256s in [STANDALONE_EXTRACT_BUILD_RECEIPT.json](STANDALONE_EXTRACT_BUILD_RECEIPT.json)).
   - **Content:** Complete Tate cohomology $\widehat{H}^n(G, M)$ for finite groups: augmentation SES, dimension shifting (`DimensionShift.lean`), cohomological triviality & $p$-groups (`CohTrivial*.lean`, `PGroup*.lean`), Herbrand quotient (`Herbrand*.lean`), `Res`/`Cores`/`InfRes`/`TateShapiro`, cup products (`Cup*.lean`, `TateCup*.lean`), and **`TateTheorem.lean`** (Tate's theorem for finite groups!).
   - **PR Split Plan (6–8 PRs):**
     - PR #6f: `AugmentationSES` + `ModuleHomologyData` + `DimensionShift`.
     - PR #6g: `TateLow` + `TateConnecting` + `TateUnique` + `TateGroupIso` + `TateTransport`.
     - PR #6h: `ResCores*` + `CoresRes` + `InfRes` + `TateSubgroupMaps` + `TateShapiro`.
     - PR #6i: `CohTrivial*` + `PGroup*` + `Splitting*` + `Herbrand*`.
     - PR #6j: `CupCochains` + `CupProduct` + `CupTate*` + `TateCup*`.
     - PR #6k: `TateTheorem` + `TateAddEquivAbelianizationTateClass`.
- **Governance Prerequisite (both `RoS_Foundations` and `TateCohomology`):** Same as Candidates 1 & 4 — explicit upstream license confirmation and attribution clearance for Alpöge archive `79c751e0` required before any upstream PR, plus rebase from Mathlib `0df444a3` to `master`, granular imports, and Mathlib `#lint` compliance.

---

## Global Pre-PR Checklist (Before Human Author Approves Any Upstream Submission)

1. **Ownership & Licensing Gate (Three Distinct Provenance Buckets):**
   - **Campaign code (awaits explicit LICENSE grant file & author sign-off):** Candidate 2 (`KroneckerFpCertV2`, extending the campaign's earlier v1 implementation), Candidate 3 (`RabinQuarter`, `SphereFreeBehrend`), Candidate 5 (`PadicTateSeparatedWeights`, `SqrtM23ClassGroup3`, `SqrtM5Finite`). None of these directories currently includes a standalone Apache-2.0 `LICENSE` instrument or file-level license grant header; an explicit license grant file must be added by the rights holder before opening any PR.
   - **Alpöge archive `79c751e0` derivatives (cannot be assigned Apache-2.0 by association; require upstream license & attribution clearance):** Candidate 1 (`SaturationByPowers`), Candidate 4 (`GroundTheory.FunctionField`), Candidate 6 (`RoS_Foundations`, `GroundTheory.TateCohomology`).
   - **`lsernau/grh-lean` derivatives (explicit Apache-2.0, `Copyright 2026 Anthropic, PBC`):** Bonus Tier 7 (`AbelianScheme`, `ComplexTheta`, `HallAlgebra`). Comply with Apache-2.0 §4: include the license, preserve copyright/attribution notices (`grh/ATTRIBUTION.md`), prominently mark modified files, and reproduce applicable `grh/NOTICE` attribution in a permitted readable location (note: neither a specific PR-message location nor individual upstream author consent is a general §4 condition of Apache-2.0, though campaign approval and mathematical attribution to Levent Alpöge apply).
2. **Mathlib AI-Assistance Policy:** Follow `leanprover-community.github.io/contribute/index.html#use-of-ai`: explicitly disclose AI assistance in every PR, ensure human contributor ownership of all review communication, and apply the **`substantial-LLM`** label wherever applicable.
3. **Zulip `#mathlib4` Design Check:** Open a short design thread before submitting PRs that introduce core structures (`FunctionField.Place`, `Blowup`, `TateCohomology`, `IsAbelianScheme`, `RabinIrreducibility`).
4. **Mathlib Hygiene:** Rebase to `mathlib4` `master`, enforce granular imports (`lake exe shake`), zero warnings, `maxHeartbeats ≤ 200000`, `#lint` clean, and standard Mathlib naming conventions. This roadmap is a candidate list pending licensing, attribution, porting, and upstream review.
