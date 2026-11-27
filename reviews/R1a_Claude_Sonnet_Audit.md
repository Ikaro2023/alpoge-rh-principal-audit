# Adversarial Referee Audit — Paper #2 (Anthropic Claude Code, `sonnet`, high effort)

**Manuscript:** *Five-Kernel Machine-Verified Results on Alpöge's Riemann Hypothesis Architecture: Sphere-Free Behrend Sets, Positive L-Function Windows, Sub-Polynomial Barriers, and Structural Decompression* (R. Kadlec)
**Audit date:** 2026-11-26
**Auditor:** Anthropic Claude Code (`claude-sonnet-5-5`, high effort), read-only referee

**Scope audited (as on disk at audit time):** `paper/main.tex` (1,291 lines; byte-identical to `github_zenodo_release/paper/main.tex`), `paper/main.log`, `hexagon_submission/{HEXAGON_SUBMISSION_METADATA.md, AI_DISCLOSURE_AND_PROVENANCE.md}` (the AI disclosure is byte-identical to the release copy), `github_zenodo_release/{README.md, CITATION.cff, .zenodo.json}`, all 30 `lean/**/*.lean` files, all 7 `tools/*` files, and all 26 `receipts/**/*.json` files.

**Rules honoured:** No `lean.exe`, `leanchecker.exe`, `lake` or `SliceFrontend*.exe` was run. No project file was modified. This report is the only file written; helper scripts lived in `%TEMP%\aud\`, outside the project. All checks were static file inspection plus exact or interval arithmetic in Python (`python -I`).

> **Conflict-of-interest disclosure (required).** Per the manuscript (`main.tex:1067`) and `AI_DISCLOSURE_AND_PROVENANCE.md:20`, Anthropic Claude Code authored `KLevelChainIIArcs.lean`, the five `ClaudeAutopsy` files, `CertificateGroundingFamP.lean`, `ReadonlyArchive_portable.c`, `PrincipalizationCertRepro.lean`, and, per the paper, the 133 `PhiData` SNF runs. This audit therefore cannot be called *independent* for those components. I have no session memory of producing them, and I audited them against disk exactly like everything else. Findings on them (M7, M8, m6, m7) are reported with the same severity rules. The manuscript should not describe this review as "independent" without this caveat (see M12).

---

## 0. Verdict

### **REVISE** (major revision before release; not ready for immediate publication)

The **Tier (A) mathematics is sound**. Every Tier (A) theorem statement I compared against its Lean source matches the manuscript, including signs, constants and hypotheses. The hand-proof sketches in Sections 2–4 check out line by line (Section 2). The five-checker receipts, line counts, target counts, declaration counts, export sizes and SHA-256 prefixes in Tables 1 and 4 and Appendix B all reproduce exactly from disk. Every forbidden-token and `sorryAx` scan is clean.

The release is **not** ready for immediate publication, for three reasons:

1. **Evidence claimed but not shipped (E1).** The paper says Tier (B)/(C) claims "rest on deterministic archived scripts and JSON certificates". Most Section 5 numbers have no artifact in the release: the DAG statistics, dominator table, leaf partition, timings, the 133 SNF runs and the −3,782 cut. The DAG cache itself is not shipped either.
2. **Contribution (iv) is contradicted or unsupported by the project's own receipts (E2).**
   - The live-cone receipt shows 15 of the 16 "globally dead" landmarks are *present* in the dependency cone of both `PrincipalSupply.hSup` and `closedRH`.
   - The X-ray receipt shows 0/60 `TextbookSchema` fields and 0/5 `ClassicalTextbookCore` fields are projected in the cone of `humanCore_riemannHypothesis`. The "exact 60-field classical interface" is therefore not load-bearing in any checked artifact.
3. **Shipped Lean source overclaims (E3).** `CertificateGrounding.lean` docstrings advertise **"UNCONDITIONAL Mathlib `RiemannHypothesis`"** and external Con-Leche/Nanoda verification. Both contradict the paper's own Tier (A*) "trusted-import, same-kernel" classification, and both would be quoted verbatim by readers of a public RH-related artifact.

All three are fixable with text edits plus shipping or re-scoping receipts. None requires changing a Tier (A) proof. Once E1–E3 and the Major items are resolved, the paper would merit **ACCEPT WITH MINOR REVISIONS**.

**Finding count:** 3 Critical (E) · 13 Major (M) · 22 Minor (m).

---

## 1. What was verified and found correct

### 1.1 File, line, target and hash integrity (Python, exact)

| Check | Paper claim | On disk | Status |
|---|---|---|---|
| Staged `.lean` files under `lean/` | 30 | 30 | ✅ |
| Group file counts / lines | core 8/5,670 · companion 6/2,396 · support 7/5,976 · archive-linked 6/972 · diagnostics 3/87 · total 15,101 | identical | ✅ |
| Per-module lines (Appendix B) | 645, 288, 392, 1,287, 594, 919, 687, 858, 1,415, 825 (=187+373+158+107), 156, 27, 29, 31, 288, 684 (=50+51+109+306+168) | identical | ✅ |
| Source SHA-256 prefixes (Appendix B) | all 16-hex prefixes | identical, including the 4 AHC per-module prefixes in the † footnote | ✅ |
| Receipt SHA prefixes | `CLAUDE_AUTOPSY_VERIFICATION.json` c30d43f36cbad53b; `CutClosedRH.audit.json` 78f2045af39d2cde | identical | ✅ |
| Targets per module | 10, 8, 19, 13, 13, 14, 11, 15 (=103); 18, 21, 5 (=44); 147 total | identical (GOAL_C2 prints 18; GOAL_B `targets_count` 21) | ✅ |
| `con-leche`/`con-ron` and `nanoda` declaration counts | 16,598/17,780 … 60,878/63,076 … 16/35, 24/46, exit 2/16 | identical in every receipt | ✅ |
| Export sizes (decimal MB) | 77.82, 60.00, 50.24, 435.31, 439.74, 440.67, 213.14, 156.78, 461.67, 462.36, 72.83, 0.03, 0.05, 0.02 | identical in decimal MB (MiB would be 74.21, 57.22, …). Caption correctly says decimal MB | ✅ |
| Exit codes | 5/5 exit 0 for the 14 modules; Principalization con-leche/con-ron exit 2 | identical; `declined: in-process model … reflexive member` | ✅ |
| Receipts | 26 | 26 (5 archive-linked + 3 diagnostics + 7 computational + 11 five-kernel) | ✅ |
| Forbidden tokens, comment-stripped scan of all 30 files (`sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, ofReduceBool, trustCompiler`, also `opaque`, `partial`, `@[csimp]`) | 0 | 0 | ✅ |
| `sorryAx` in receipts | 0 | 0 | ✅ |
| Compiler warnings, 14 modules | 0 | 0 (no "warning" string in any five-kernel or diagnostic receipt) | ✅ |
| A2ChainII "Try this" | single suggestion at line 58 | `A2ChainII.lean:58:2: warning: Try this: intro hp T…` | ✅ (but it is a *warning*; see m14) |
| Printed axioms | ⊆ {propext, Classical.choice, Quot.sound} | yes (KLevelChainIIArcs prints `choice`; see m13) | ✅ |
| Appendix A clusters | 23+12+9+8+8 = 60; 145 leaves | `CertificateGrounding.lean`: 60 fields, 145 `ThmType` conjuncts, 145 distinct leaf constants, per-pillar 23/12/9/8/8; per-row leaf counts match every non-abbreviated table row | ✅ |
| Autopsy theorem count | 19 | receipt: 1+1+11+1+5 = 19 | ✅ |
| LaTeX | pure ASCII, 0 first-person pronouns | 0 non-ASCII bytes; 0 hits for we/our/us/I/my in the body; all `\ref` and `\cite` resolve; bibliography is exactly the cited set | ✅ (but see m1: overfull hbox) |

### 1.2 Mathematics, checked line by line

- **§2 Balanced radix lemma, signed digit construction, host density.** The injectivity bound `2L(d−1) < B/2` holds. The identity `jD = i(i−j)Σw_m²` was re-derived. The range bound `(r+1)d²B^r` holds. In the `C = 12` proof, every step holds: `A > √48 > 6`; `log D ≤ (2r+1)H`; `M ≥ 2`; and the loss bound `2AH + 3AH + AH = 6AH ≤ 6√3·√(log n log L) ≤ 12√(·)`. The `{0,2,5}` counterexample holds (`3(0−2) = (−2)(5−2)`). The Lean type of `sphereFree_hostThickExists_const_twelve` matches the displayed statement exactly, including the `n = 0` convention, since `Real.log 0 = 0`.
- **§2 interpolation.** `kLevel_constLift_of_pairwise_power` and `k3_pairwise_compatible_not_globally_liftable` match their statements. The `(X)∩(X−4) = (X(X−4))` step is valid in the UFD ℤ[X]. Table 2 was recomputed independently from determinantal divisors of the Vandermonde matrix at nodes `2i`. Smith valuations, index, `e(K) = 2(K−1) − s₂(K−1)` and `(K−1)d` all agree for K = 2…8, and match `ALPOGE_FRONTIERS_RECEIPT.json`. The ℓ = 5, B = 3 PhiData example (valuations 0,3,6; defect 3; uniform bound 6) is present in `c1_gluing_defect_results.json`.
- **§2 θ ≥ 1/2 barrier and first-moment heuristic.** Correct; the Mellin transform `−ζ′/(sζ) − 1/(s−1)` and the exponent `K+1 ≥ (4+16ε)/ε` were both checked.
- **§3 Mellin–Laplace identity.** Re-derived: `∫(e^u/n−1)₊e^{−su}du = n^{−s}/(s(s−1))`. The centring terms give `−m/(s−1)² + (m+γ)/(s−1)`. Both displayed lines agree, and agree with `selberg_mellin_identity`. The removable singularity at s = 1 holds, and the residue `−h/(ρ(ρ−1))` is positive for a real zero.
- **§3 Chernoff witnesses.** `σ = ℓ(1+δ)(2+ℓ) = 36/δ² + 72/δ + 44 + 8δ` (exact for δ = 1, 1/2, 1/4, 1/32). `k = ⌈(1+δ/2)σU⌉` and `C_δ = e/(σ−2−ℓ) + 1/(σ−2+ℓ)` appear verbatim in the proof of `landau_tails_general`.
- **§3 Cramér threshold.** I solved `min(J(t₋), J(t₊)) = log(σ/(σ−2))` numerically: σ\*δ² = 24.15, 17.88, 16.46, 16.11 for δ = 1/4, 1/16, 1/64, 1/256, so σ\*δ² → 16. The witness-to-threshold ratio is 2.355, 2.274, 2.256, 2.251, tending to 9/4 *from above* (see m3).
- **§3 Poisson peak.** `a_{k−r}/a_k = Π(1−j/k)` is correct, and `k^k e^{−k}/k! ≤ 2/√k` holds numerically for k < 5000.
- **§3 S₃ checks.** π(200,000) = 17,984, so 17,983 primes once p = 23 is excluded. π(3,000) = 430, so 429 primes. I re-ran the check: `tr ρ(Frob_p) = #roots(X³−X−1 mod p) − 1` equals the p-th coefficient of η(z)η(23z) at all 429 primes, and `|tr ρ|² = 1 + χ₋₂₃(p) + tr ρ` holds at all of them.
- **§3 products.** The Table 3 discriminants are correct (ℚ(ζ₁₂) ↔ −4, −3, 12; ℚ(√−3, √5) ↔ −3, 5, −15). The Lean constructors for the five fields exist, with primitivity proofs for χ₃, χ₄, χ₅, χ₁₂ and χ₁₅. The hypothesis `hNonneg : ∀ n, 0 ≤ 1 + quadListSumRe F n` matches the text.
- **§4 superoscillation.** Checked by exact polynomial arithmetic:
  - the Pascal remainder identity, for N ≤ 6 and M ≤ 11;
  - the coefficient formula `[z^{L+k}]P_L = (−1)^k C(L+k−1,k) C(6L,5L−k) ≠ 0`, with no other coefficients, for L ≤ 7;
  - the hockey stick `Σ_{k<N} C(5N+k,k) = C(6N,N−1) ≤ 3^{6N}/2^{5N+1}`, for N < 60, which gives the bound `¼(729/1024)^N`.

  The Ω(T²) counting, the `1/(15n)` reciprocal bound, and the converse `K_n ≤ 4C₀ log q_n` (needs 0.9·log(9q)/log q ≤ 4 for q ≥ 2: true) were also checked.
- **§4 shift averaging.** The proof is correct and the sharpness example `cos t` on `[−π/2+ε, π/2]` is right. `nonbinomial_bandlimited_log_barrier` has exactly the stated hypotheses.
- **§4 Bohr.** The pigeonhole sketch is correct (p = k − r ∈ [V, V+R+1]). `attained_supremum_contradicts_subpoly_windows` matches the stated hypotheses (Bohr almost periodicity, one positive value, B > θ, and `e^{−Bu}g − F → 0`).
- **§5 Table 3 percentages.** All 15 percentages, the 19.34% and 19.39% shares, and the remainders 1,020,256 and 1,019,566 are arithmetically correct *given* the stated raw counts. The raw counts themselves are unverifiable from the release (E1).

---

## 2. Findings

Severity: **E** = Critical, a release blocker that would put a false or unsupported claim in print · **M** = Major · **m** = Minor. Line numbers refer to `paper/main.tex` unless another file is named.

### Critical (E)

**E1. Tier (B)/(C) evidence claimed as "archived" is absent from the release.**
- *Where:* `main.tex:1070` ("Tier (B)/(C) claims rest on deterministic archived scripts and JSON certificates"); §5.1 `main.tex:916–965` and Table 3 (`932–948`); `main.tex:922`; `1009`; `1014`; `1017`; `97`, `394–396`; `1075`, `1182`.
- *Evidence:* I grepped all receipts and tools.
  - Only the BFS baseline 1,264,848 appears anywhere, in `joint_multicut_bfs.json`.
  - No staged file contains any of the following:
    - |E| = 14,075,546 and |𝓜| = 146,398;
    - 1,264,895, 1,477,692, 1,484,202 and 1,260,941;
    - every Table 3 count (525,012 … 19,281);
    - 244,592, 245,282, 105,506, 86,160 and 11,578;
    - 10,203, 10,569, 10,313 and 15,940;
    - the `dag_cache.npz` hash `f2930365b5baede1`;
    - 175,042, 175,187, 17.37M, 94.3 GB and 1,850 decl/s;
    - the live-cut timings 279.0 / 382.7 / 399.3 / 3,141.5 s (`slice_frontend_receipt_P.json` records 139.43 s for the 7-module P slice);
    - the cut figure −3,782 (`joint_multicut_bfs.json` has −3,722 for `P+F+aut+cm+litloc+litaut+fsch_fan_charts` and no combination yielding 3,782; `tools/joint_multicut_bfs.py:172–189` defines no such case).
  - `dag_cache.npz` and `dag_names.tsv` are not shipped, and `joint_multicut_bfs.py:14–17` hard-codes them under a local absolute path.
  - "133 stored FLINT SNF runs (109 + 24)" is not supported: `c1_gluing_defect_results.json` holds **48** runs (24 `phi` + 24 `cyc`).
  - `SHA256SUMS.txt`, which `main.tex:1075, 1182` and `README.md:50` cite as existing ("every hash matches … byte for byte"), is **not present**. It is generated later by `finalize_release.py:164–170`.
- *Fix:*
  - Either (a) ship DAG-anatomy receipts (a JSON with |V|, |E|, |𝓜|, the dominator table, the leaf partition and the SHA-256 of `dag_cache.npz`, plus the X-Ray/BFS scripts), a live-cut timing receipt, the full 133-run SNF receipt and the −3,782 case; or (b) re-scope `main.tex:1070` to "Tier (B)/(C) claims marked † rest on receipts in `receipts/`; the remaining DAG statistics are reported from unreleased local caches", and mark those numbers.
  - Change "133 … (109 + 24)" to "48 stored runs (24 recursive + 24 cyclotomic)" unless the remaining runs are shipped.
  - Run `finalize_release.py`, then re-verify `SHA256SUMS.txt` before tagging.

**E2. Contribution (iv), the "exact 60-field classical interface", is contradicted or unsupported by the project's own receipts.**
- *Where:* abstract `main.tex:57`; `959–965` ("16 globally dead landmark theorems"); `993`; Remark `998` ("the dependence of RiemannHypothesis on the 145 classical leaves is a verified property of the archive dependency cone of `windows_constant_one`"); `1008` ("the auditor reproduces the manual audit exactly"); Appendix A `1088`.
- *Evidence 1:* `receipts/archive_linked/CutClosedRH.audit.json` lists 21 landmarks. **15 of the paper's 16 "globally dead" landmarks are `true` (present) in the live dependency cone of both `PrincipalSupply.hSup` and `AlpogeLiveCutP.closedRH`:**

  > `linnik`, `rallis_of_dm`, `metaplecticRepresentation_holds`, `kudlaSplittingSplitUnitary`, `StoneVonNeumann_holds`, `gkGlobalisation_holds`, `weylBranching_holds`, `thetaRationalInvariance_holds`, `quadraticClassFieldTheory_holds`, `hermitianLocalGlobal_holds`, `logDerOne_holds`, `holomorphicDiscreteSeries_holds`, `discreteSeriesLowestKType`, `idealInvariantsOneOrbit`, `cuspidalMirabolic`

  Only `gelfandKazhdanDual_of_multiplicityOne` is absent. Either "globally dead" means "unprojected but still reachable", which the paper never defines, or the claim is wrong.
- *Evidence 2:* `receipts/archive_linked/alpoge_humancore_xray_audit.json` records:
  - `AlpogeHumanCore.TextbookSchema`: 60 fields, **0 projected**;
  - `ClassicalTextbookCore`: 5 fields, **0 projected**;
  - `FamBase`: 1 of 8 projected (`Win`);
  - no eliminators and no constructor in the cone.

  In the archive-free layer, `hLit : ClassicalTextbookCore S` is only handed opaquely to the engine field `connected_of_textbook` (`PrincipalReductionEngine.lean:132–140`). In the grounded instantiation that field ignores it (`intro _hLit`, as the Remark admits). Moreover `S : TextbookSchema` is a free parameter, so `ClassicalTextbookCore S` is trivially inhabitable (e.g. all fields `True`). The twelve `RHAndSharpPrimes` theorems therefore reduce RH to the engine `E` alone; the 60-field core is decorative in every checked artifact. The paper reports neither result of the X-ray audit, only that it "reproduces the manual audit exactly" (`1008`).
- *Evidence 3:* No staged receipt computes the dependency cone of `windows_constant_one`, so the Remark's "verified property" (`998`) has no artifact.
- *Fix:*
  - Define "globally dead" precisely (for example "zero projections and zero call sites outside the record instantiation"). State that 15 of the 16 remain *reachable* through the record constructors and are removed only by recompilation, consistent with `1004` on proof irrelevance.
  - State the X-ray outcome explicitly: "0/60 schema fields and 0/5 core fields are projected in the cone of `humanCore_riemannHypothesis`; the 60-field interface is a documented catalogue whose load-bearing role is inherited only through the archive cone of `windows_constant_one`."
  - Ship a cone receipt for `windows_constant_one`, or downgrade "verified property" to "reported from the unreleased DAG cache".
  - Reword abstract (iv) from "exact 60-field classical interface" to "a 60-field classical catalogue (1-to-1 grounded in the archive's 145 live leaves; not load-bearing in the archive-free layer)".

**E3. Shipped Lean source makes unconditional-RH and external-checker claims that contradict the paper's Tier (A*) classification.**
- *Where:* `lean/archive_linked/AlpogeHumanCore/CertificateGrounding.lean`:
  - lines 13–14 ("verified by `lean.exe`, `Con-Leche`, and `Nanoda`");
  - line 24 ("**UNCONDITIONAL** Mathlib `RiemannHypothesis`");
  - line 198 ("verified across all 4,195 blocks by `lean.exe`, `Con-Leche`, and `Nanoda`");
  - lines 238–272 (eight `**UNCONDITIONAL …**` docstrings).
- *Evidence:*
  - `main.tex:73`: "All Tier (A*) checks trust the pinned read-only archive imports … without external export replay."
  - `CLAUDE_AUTOPSY_VERIFICATION.json` scope note: "not independently replayed through con-leche/nanoda".
  - The docstrings also reference an unreleased `dukaz_hSup_a_kontrolni_jadra.zip`.

  A public artifact whose source advertises "UNCONDITIONAL RiemannHypothesis" will be quoted out of context.
- *Fix:* Before release, replace every "UNCONDITIONAL" with "relative to the trusted read-only archive imports of revision `79c751e0` (Tier A*)". Delete the Con-Leche/Nanoda claim, or cite the shipped receipt that substantiates it (none exists in this release). Editing these comments changes the source SHA prefix `7efcb348…`, so the file must be re-checked (`lean` + `leanchecker`) and Appendix B and `GOAL_B_DUAL_LAYER_VERIFICATION.json` regenerated together.

### Major (M)

**M1. The title and keywords say "Five-Kernel", but there are three kernel families.**
- *Where:* `main.tex:40` (title), `65`, `81`, `1019` (section title); `CITATION.cff:3, 17`; `.zenodo.json:2, 16`; `HEXAGON_SUBMISSION_METADATA.md:16, 30`; `README.md:1`.
- *Evidence:*
  - `lean` and `leanchecker` share one C++ kernel (`main.tex:1029`).
  - `con-leche` and `con-ron` share one lineage (`1030`) and return identical declaration counts in every receipt.
  - `verify_lean5.py:2–8` lists 6 steps, one of which (`lean4export`) is an exporter, not a checker.

  The body text is honest ("five checker runs spanning three kernel families"). The title, keywords and section heading are not.
- *Fix:* Retitle to "Five-Checker (Three-Kernel-Family) Machine-Verified Results …" or "Multi-Checker …". Replace the "five-kernel verification" keyword with "multi-checker kernel verification".

**M2. Abstract (iii) overclaims "resolution of the sub-polynomial Landau window regime W(U) = o(U)".**
- *Where:* `main.tex:56`; `HEXAGON_SUBMISSION_METADATA.md:24`.
- *Evidence:* The paper itself leaves open the unattained-supremum case, the zeta-specific window question, and the super-logarithmic gap `log U ≪ W ≪ U` (`902–905`, `1079`). The formal theorem is an implication with an attained supremum as hypothesis.
- *Fix:* Change "resolution of" to "a conditional analysis of … (attained-supremum case; the unattained case and `log U ≪ W(U) ≪ U` remain open)".

**M3. The prior-art caveat and the external Dedekind bridge are missing from the abstract, Table 1, the Table 3 caption, `.zenodo.json` and the Hexagon metadata.**
- *Where:* `main.tex:55` (abstract (ii)); `101` (Table 1: "functional-equation full GRH" without "conditional"); `645` (caption says "Classical field E", "unconditionally instantiated", with no bridge note); `.zenodo.json:4`; `HEXAGON_SUBMISSION_METADATA.md:23, 34`; `CITATION.cff` (no Jaswal or Slijepčević reference).
- *Evidence:* The conditional-on-windows wording is present in the abstract, but:
  - "ζ_{ℚ(i)}(s) = ζ(s)L(s,χ₋₄)" appears in the abstract and Zenodo text as if formalized, while it is a classical factorization outside Mathlib (stated only at `654–656`, in `README.md:36` and in AI-disclosure §3);
  - arbitrary λ > 1 priority (Jaswal, Thm 3.2; Slijepčević, Prop 2.2) is acknowledged in §1.2, §3.1 and the README, but not in the abstract, Zenodo or Hexagon texts, where (ii) reads as a novelty claim.
- *Fix:*
  - Add to abstract (ii), and mirror in Zenodo and Hexagon: "(the arbitrary-λ transfer itself was previously reported by Jaswal and Slijepčević; identifications with Dedekind zeta functions use the classical abelian factorization, external to Mathlib)".
  - Add "conditional on cofinal λ-windows" to Table 1 row 3 and to the Table 3 caption.
  - Add both preprints to `CITATION.cff` `references`.

**M4. The live-cut "3/21 absent" claim has no baseline, and the counts are attributed wrongly.**
- *Where:* abstract `57`; Theorem `1014`.
- *Evidence:*
  - In `CutClosedRH.audit.json` the root `PrincipalSupply.hSup` is the **recompiled, cut** `hSup`. Its Hironaka leaves are also `false`.
  - Both roots report identical `archive_and_project_constants = 1,263,979` and `archive_and_project_modules = 146,187`. The paper attributes these only to `closedRH`.
  - `gelfandKazhdanDual_of_multiplicityOne` is on the paper's own "globally dead" list, so it is presumably absent from the *uncut* cone as well. The cut is then responsible for 2 absent landmarks (the two Hironaka leaves), not 3.
  - No baseline live sweep of the unmodified archive was run with the same tool. The live count (1,263,979 across 146,187 modules) also differs from the DAG-cache count (1,264,848 across 146,398 modules) for the same root, by 869 declarations and 211 modules, without explanation. `isArchiveOrProjectMod` (`SliceFrontendV2_OSS.lean:~85`) is a different classification predicate.
- *Fix:*
  - Run, or report, a same-tool baseline sweep of the unmodified `hSup`.
  - State that `hSup` in the live environment is the recompiled one.
  - Report "2 landmarks removed by the cut (Hironaka 1, 2); `gelfandKazhdanDual…` already unreachable".
  - Reconcile 1,264,848 against 1,263,979 and 146,398 against 146,187.

**M5. Live-cut timings and pipeline numbers lack receipts.**
- *Where:* `main.tex:1014` (279.0 / 382.7 / 399.3 / 3,141.5 s, "exit 0"), `1009`.
- *Evidence:*
  - `CutClosedRH.audit.json` contains BFS and `addDeclCore` data only: no timings, no exit codes, no module list.
  - `slice_frontend_receipt_P.json` has 139.43 s for the 7-module slice.
  - `SliceFrontendV2_OSS.lean:103–106` shows that "addDeclCore accepted" re-checks only a *renamed copy* of each top theorem against an environment whose ≈1.48M imported constants are trusted. That is correctly labelled A*, but the paper should say explicitly that only the 2 top terms plus the recompiled modules are kernel-checked in this run.
- *Fix:* Ship the full pipeline log or receipt, or drop the timings. Add the sentence on what `addDeclCore` re-checks.

**M6. Reproducibility pinning is missing.**
- *Where:* `main.tex:1025–1033`, `1075`; `README.md:55–75`; `tools/verify_lean5.py:19–31, 116–151`.
- *Evidence:*
  - No `lakefile.lean`, `lean-toolchain` or `lake-manifest.json` is shipped, so the Mathlib "v4.33.1" commit is unpinned.
  - No version or commit is given for `lean4export`, `con-leche`, `con-ron` or `nanoda_bin`.
  - The harness runs the Rust checkers from a directory named `leanprover--lean4---v4.36.0/bin` (`V4360_BIN`), which is undisclosed.
  - Every tool hard-codes `<WORKSTATION_PATH>\…` paths.
  - The README quick-start (`lean -o X.olean …; leanchecker X`) omits `--root`/`LEAN_PATH` setup and was evidently not tested as written.
- *Fix:*
  - Ship `lean-toolchain`, `lakefile.lean` and `lake-manifest.json` (Mathlib commit).
  - Add a table of checker versions, commit hashes and binary SHA-256s, and disclose the 4.36.0 directory.
  - Parameterise tool paths through CLI or environment variables.
  - Test the README commands.

**M7. `KLevelChainIIArcs`' scope is misrepresented in Table 1 and the abstract (Claude-authored module).**
- *Where:* abstract `main.tex:54` ("Chain II WordShape completeness at K = 2"); Table 1 row 2 (`95–98`) files it under "K-level p-adic lifting"; `README.md:20`; `.zenodo.json:4`.
- *Evidence:*
  - The module's own docstring (`KLevelChainIIArcs.lean:3–20`) says it is the **R-general arc and cost layer** of Chain II and that "Nothing here assumes anything about p-adic Hodge theory".
  - `WordShape` is a Boolean *type-skeleton* of the archive's `WordOK` with the size inequalities removed (`:194–203`). `wordShape_of_card_le_two` is about words of length k ≤ 2, which is not the K of K-level interpolation.
  - The substantive content (`lenT_le_R`, `global_cost_le`, `kappa_window_card`, `exp_budget`, `arith_R` with R-independent constant `c₁ + 15`) does not appear in the abstract or Table 1.
  - The "(+133 SNF runs)" attached to this row belong to a different study, and only 48 runs are staged (E1).
  - §2.3 prose (`340–358`) *is* accurate. It understates slightly: the 4-of-2^k count is also proved for k = 4, 5 (`card_shapes_four`, `card_shapes_five`).
- *Fix:* Split Table 1 row 2 into "K-level interpolation (`KLevelPAdicInterpolation`)" and "Chain II R-general arc/cost layer (`KLevelChainIIArcs`)". In the abstract write "type-skeleton `WordShape` coverage for ≤ 2 thick letters (size inequalities excluded) and R-general arc-cost bounds". Mention k = 4, 5 in §2.3.

**M8. "Replacing `PUnit.{2}`" is overstated (Claude-authored module).**
- *Where:* `main.tex:998`; `AI_DISCLOSURE_AND_PROVENANCE.md:20, 47`.
- *Evidence:*
  - `CertificateGroundingFamP` is archive-free, and `PrincipalWindowsCert` is an explicit **hypothesis** in it. No checked module instantiates `famPSkelEngine` with `windows_constant_one`.
  - The grounded A* chain (`CertificateGrounding.lean:~200`) still uses `{_dummy : PUnit.{2} // 0 < eps}`.
  - The FamP docstring itself says it "is **not** the real `Formalism.MainNotions.FamP`".
- *Fix:* Write "a structured `Type 1` skeleton shows the `PUnit.{2}` shell was not forced by universe constraints; instantiating it against `windows_constant_one` in an archive-linked module remains to be done."

**M9. The Gaussian dichotomy and two-mode results are tier-ambiguous.**
- *Where:* `main.tex:744–773`; abstract `56`; Table 1 row 5.
- *Evidence:* `gaussian_beta_half_dichotomy` proves only `(cU^β)²/U → ∞ ⟺ β > 1/2`. `gaussian_two_mode_obstruction` proves only that an explicit expression tends to +∞ when `v(U)/U → 0`. The modelling link has no derivation in the paper and no Lean proof: the Gaussian test, "exponential tail budget", the log-amplification formula `(b₁−b₀)U + ½v(b₁² − b₀² − Δγ²)`, and "sharpening requires v → ∞".
- *Fix:* Label the modelling paragraph Tier (C) and the two lemmas Tier (A). Give a derivation (or reference) for the amplification formula, and soften "obstruction"/"barrier" in the abstract accordingly.

**M10. `RHAndSharpPrimes` is described as "reducing RH … to `PrincipalArithmeticEngine S` and `ClassicalTextbookCore S`" (`main.tex:993`).**
- *Evidence:* `S` is a free schema parameter, so the second hypothesis is vacuous-capable, and E2 shows it is never inspected.
- *Fix:* Write "reducing RH to an explicit `PrincipalArithmeticEngine` record (the textbook core is passed through `connected_of_textbook` and is not inspected)".

**M11. Abstract (iv) claims "certifying `RiemannHypothesis`".**
- *Where:* `main.tex:57`; `HEXAGON_SUBMISSION_METADATA.md:25`; `README.md:25`.
- *Evidence:* The certification is Tier A*. It is relative to ≈1.26M trusted archive declarations that this pipeline does not re-check (M5), and an arXiv `math.NT` reader will read "certifying RH" as an unconditional claim.
- *Fix:* Write "re-deriving `RiemannHypothesis` in Lean's kernel relative to trusted read-only archive imports after the cut".

**M12. Provenance overstates independence.**
- *Where:* `main.tex:1067`; `AI_DISCLOSURE_AND_PROVENANCE.md:20`; `HEXAGON_SUBMISSION_METADATA.md:34`.
- *Evidence:*
  - These documents describe Claude's "independent end-to-end adversarial review of the complete Paper #2 manuscript and release bundle" in the past tense, before this review completed and before any patch.
  - Claude also authored four or five audited components (see the COI box).
  - The Gemini model or version is unspecified, while the Codex and Claude versions are given.
- *Fix:* Say "end-to-end adversarial review (`REFEREE_AUDIT_CLAUDE_PAPER2.md`; not independent for the Claude-authored modules listed)". State the review's outcome and patch status, and specify the Gemini model.

**M13. The checker-semantics disclosures are incomplete.**
- *Where:* `main.tex:152–153`, `1031`, `1035`.
- *Evidence:*
  1. Every `con-leche`/`con-ron` receipt records on stderr "`1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold …)`". This is the same in-process modelling mechanism that *declines* reflexive inductives. It is relevant to the independence claim and is undisclosed.
  2. `nanoda_bin`'s "Unable to print axioms" means nanoda produced no positive axiom listing; only the absence of an `unpermitted_axiom_hard_error` is evidenced. "Benign" (`1031`) is an assertion.
  3. `SliceFrontendV2_OSS.lean` uses `unsafe` and `opaque` (lines 9, 14), not only `extern` as `1035` says.
- *Fix:* Add one sentence on each point.

### Minor (m)

| # | Where | Issue | Concrete fix |
|---|---|---|---|
| m1 | `README.md:42`; `HEXAGON_SUBMISSION_METADATA.md:38` | Both claim "0 Overfull `\hbox`", but the current `paper/main.log` (built 00:45:59 from the current `main.tex`, PDF byte-identical) reports **Overfull `\hbox` (20.73pt) at `main.tex:980–981`** (the A1 bullet), plus 12 underfull boxes. | Reflow `main.tex:980` (e.g. break after "(\texttt{A1Redundancy},"), or drop the claim. |
| m2 | `HEXAGON_SUBMISSION_METADATA.md:38` | Lists `hexagon_submission/hexagon_source.zip`, which does not exist yet (built by `finalize_release.py:76`). | Run finalize, then verify the zip contents. |
| m3 | `main.tex:106`; `README.md:22` | "within 9/4 of Cramér 16/δ²" is false at every finite δ: the ratio is 2.73 (δ = 1), 2.35 (1/4), 2.256 (1/64), decreasing to 9/4 from above. | Write "leading term 36/δ² vs 16/δ² (ratio → 9/4 as δ → 0)". |
| m4 | `main.tex:55`, `638–645`, `649` | Three of the "five multiquadratic" products are plain quadratic fields (degree 2), already covered by "all nontrivial quadratic ζL_χ". | Write "five abelian products (three quadratic, two biquadratic of degree 4)". |
| m5 | `main.tex:649`, `1066–1067`; `AI_DISCLOSURE…md:19, 45` | Internal jargon "Wave-1/2/3" is undefined in the paper. | Remove, or define in §6.2. |
| m6 | `lean/core/KLevelChainIIArcs.lean:12–13` | Docstring cites a nonexistent `kappa_quadratic` and the bound "3R²(S+1)"; the actual theorem is `kappa_window_card` with `R + (R+1)RS`. | Correct the docstring (requires re-hash and re-receipt). |
| m7 | Shipped Lean docstrings | They reference unreleased internal notes: `SphereFreeBehrend.lean:7` (`CLAUDE_AUTOPSY_A1_A2_A3.md`, "tier (e)/(a)"), `SubPolynomialWindowRH.lean:8`, `SubPolyZetaDensityBarriers.lean:8`, `CertificateGrounding.lean:13`. `RHAndSharpPrimes.lean:9` says "ALL 11" although there are 12 theorems. | Remove the dangling references; align the tier names with A/A*/B/C. |
| m8 | `main.tex:1048` vs `1053` | Table 4 lists 4 diagnostic targets; footnote ‡ says "excluding the 3 diagnostic control targets"; the abstract says "2 five-checker diagnostic controls" (modules). | Write "excluding the 4 diagnostic targets (3 modules)". |
| m9 | `main.tex:1203` vs `1182` | The ledger is announced as *source* SHA prefixes, but the AlpogeHumanCore row shows the *export* SHA (`628f48c2…`). Its footnote then lists source prefixes, so the row's semantics are mixed. | Give that row a source-hash entry, and move the export SHA to the caption. |
| m10 | `main.tex:963` | "58 + 2 = 60 clusters" is never explained (which 2 clusters, and how 141 + 4 leaves split). | Add one sentence. |
| m11 | `main.tex:75`, `1017`, `1066` | "Non-additive" multi-cut: the shipped joint receipt is *exactly additive* for every headline combination (11+2773+907+60 = 3751; 3751+220+35 = 4006). | Write "joint (non-summed) multi-cut". |
| m12 | `main.tex:289` | "`ThickExists.lean` lines 181–303 … witness 32" is unverifiable from the release (absent from `c1_line_refs_verified.json`), so the "12 vs 32" comparison rests on an unshipped quote. | Quote the archive statement (form, constants, range clause) verbatim. |
| m13 | `receipts/five_kernel/KLevelChainIIArcs_VERIFICATION.json` | Axioms print as `choice` (because of `open Classical`), not `Classical.choice`, so a literal whitelist string check fails. | Remove `open Classical` before the `#print axioms` lines, or note the alias. |
| m14 | `main.tex:179`, `1035` | The "Try this" line is emitted with severity `warning:`. | Call it "a single linter warning (tactic suggestion)". |
| m15 | Receipts | Leak local absolute paths and username (`<WORKSTATION_PATH>\…`, `D:\CodexWork\Alpoge26_1122\ol`) in `CLAUDE_AUTOPSY_VERIFICATION.json`, `GOAL_B…json`, `slice_frontend_receipt_*.json`; `GOAL_C2_VERIFICATION.json` lacks the `module`, `targets` and `all_five_passed` keys found in the others. | Normalise to relative paths; unify the receipt schema. |
| m16 | Notation | `G_ζ` (§§3–4, 7 uses) vs `\Gz = G_z` (§5) for the same function; mixed `\ZZ` vs `\mathbb Z` (3/6), `\QQ`/`\mathbb Q` (5/7), `\NN`/`\mathbb N`; "Tier~(C)" ×13 vs "Tier~C" ×3, "Tier~(A)" vs "Tier~A". | Use one symbol and one tier style throughout. |
| m17 | `main.tex:376`, `645` | Tables `tab:lambda-k` and `tab:abelian-products` are never referenced in the text (10 other labels are also unreferenced). | Add `Table~\ref{…}` references. |
| m18 | `main.tex:857–864` | The shift-averaging theorem never names its Lean proof (`trigPoly_nonneg_width_lt_pi_sum_inv`); the Finite-box theorem (`685`) gives neither tier nor Lean name. | Add the names and tiers. |
| m19 | `main.tex:439` | "Hexagonmath" vs "Hexagon" elsewhere. | Unify. |
| m20 | `main.tex:848` | "both zeta-size bounds" is ambiguous. | Write "both the `O(T log T)` pole count and the summable reciprocal sum". |
| m21 | `main.tex:1223–1225` | The Alpöge bibitem has no URL or repository location. | Add the repository URL. |
| m22 | `CITATION.cff:4, 13`; `.zenodo.json:3, 12` | Licence `Apache-2.0` only, although the manuscript is CC BY 4.0; no `version` or `related_identifiers` in Zenodo; no AI-provenance note or "human peer review not yet performed" in Zenodo or CFF. | Add `version: "1.0.0"`, `related_identifiers` (arXiv/Hexagon/GitHub), a licence note in `description`, and the human-review caveat. |

---

## 3. Cross-document consistency matrix

| Item | `main.tex` | README | AI disclosure | Hexagon meta | CITATION.cff | .zenodo.json |
|---|---|---|---|---|---|---|
| Author / affiliation / ORCID 0009-0003-9245-8130 | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| Email `kadlecr@mail.muni.cz` | ✅ | ✅ | ✅ | ✅ | ✅ | — (no field) |
| Pure-AI disclosure | ✅ | ✅ | ✅ | ✅ | keyword only (m22) | ✅ |
| "Human peer review not yet performed" | ✅ `1070` | ❌ | ✅ | ❌ | ❌ | ❌ |
| 5 runs / 3 families (body) | ✅ | ✅ | ✅ | ✅ | — | ✅ |
| "Five-Kernel" title | ❌ M1 | ❌ | ❌ | ❌ | ❌ | ❌ |
| GRH conditional on λ-windows | abstract ✅ / Table 1 ❌ | ✅ | ✅ | ✅ | — | ✅ |
| External Dedekind bridge | §3 ✅ / abstract, tables ❌ | ✅ | ✅ | ❌ | — | ❌ |
| Jaswal / Slijepčević priority | §1.2, §3.1 ✅ / abstract ❌ | ✅ | ✅ | ❌ | ❌ | ❌ |
| A* = same-kernel, trusted imports | ✅ | ✅ | ✅ | partial | — | ❌ |
| `CertificateGrounding.lean` docstring vs A* | — | — | — | — | — | ❌ E3 |
| `joint_multicut` = simulation only | ✅ | ✅ | ✅ | — | — | — |
| 0 first-person pronouns | ✅ (verified) | n/a | n/a | n/a | n/a | n/a |
| "0 Overfull hbox" | — | ❌ m1 | — | ❌ m1 | — | — |
| `SHA256SUMS.txt` / `hexagon_source.zip` exist | ❌ E1 | ❌ | — | ❌ m2 | — | — |

The plain-text abstract in the Hexagon metadata is content-identical to the LaTeX abstract.

---

## 4. Prioritised patch list (in order)

1. **E3:** Strip "UNCONDITIONAL" and the Con-Leche/Nanoda claims from `CertificateGrounding.lean` docstrings. Recompile and regenerate `GOAL_B_DUAL_LAYER_VERIFICATION.json` and the Appendix B prefix. If no recompile is wanted before release, at minimum add a prominent erratum note in the README.
2. **E2:** Define "globally dead". Report the X-ray result (0/60, 0/5). Re-scope "exact 60-field interface" and the Remark's "verified property". Ship a `windows_constant_one` cone receipt or downgrade the claim.
3. **E1:** Ship the DAG, timing, SNF and cut receipts, or re-scope `main.tex:1070` and mark unshipped numbers. Correct 133 → 48 (or ship the rest) and remove −3,782 (or ship it). Run `finalize_release.py`, then verify `SHA256SUMS.txt` and `hexagon_source.zip`.
4. **M1–M3, M11:** Fix the title and keywords. Change "resolution" in the abstract to "conditional analysis". Add the prior-art and Dedekind-bridge sentence to the abstract, Table 1 and Table 3 caption, Zenodo, Hexagon and CFF. Change "certifying RH" to "re-deriving RH relative to trusted imports".
5. **M4–M6:** Add the baseline live sweep and reconcile the counts. Ship or drop the timings. Ship the toolchain, Lake manifest and checker versions; parameterise tool paths; test the README commands.
6. **M7–M10, M12–M13:** Correct the scope statements for `KLevelChainIIArcs`, FamP, the Gaussian lemmas and `RHAndSharpPrimes`. Fix the provenance wording on independence. Add the checker-semantics disclosures.
7. **m1–m22:** Editorial and metadata fixes as tabulated.

---

## 5. Reproduction notes for this audit

- **Line counts and SHA-256:** Python over `lean/**/*.lean` (`count('\n')` with a trailing-line correction; hashlib).
- **Token scan:** nested `/- -/` and `--` comments stripped, then word-boundary regex.
- **Receipts:** parsed with `json`. Declaration counts were taken from `con-leche`/`con-ron` `accepted N` and nanoda `Checked N`. MB = bytes/10⁶.
- **Table 2:** 2-adic valuations of the determinantal divisors of the K×K Vandermonde matrix at nodes 2i, by exact Bareiss determinants over all minors.
- **Superoscillation:** exact integer polynomial arithmetic.
- **Cramér:** bisection on `min(J(t₋), J(t₊)) = log(σ/(σ−2))`.
- **S₃:** sieve to 2·10⁵; q-expansion of `q∏(1−qⁿ)(1−q²³ⁿ)` to q³⁰⁰⁰; brute-force roots of X³−X−1.
- **Appendix A:** regex over `CertificateSchema` field definitions (60 rows, 145 `ThmType`, 145 distinct `@_root_` constants).
- **Live cone, X-ray, multicut:** read directly from `CutClosedRH.audit.json`, `alpoge_humancore_xray_audit.json` and `joint_multicut_bfs.json`.
- **Not verifiable from the release:** anything requiring the archive (`79c751e0`), `dag_cache.npz`, or execution of Lean or the checkers (by mission rule).
