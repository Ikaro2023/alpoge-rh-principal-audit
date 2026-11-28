# Round 9a Pre-Release Review: Paper #2 RC `v2.2.0`

**Verdict: `MINOR REVISION`** (0 Blocking, 0 Major, 6 required Minor, 5 recommended Minor, 11 Optional)

The integrity, reproducibility, privacy and numeric checks I could run independently all pass. What blocks `ACCEPT` is six required Minor issues: wording that overstates the formal statements and the certificate scope, a bridge template that does not parse as shipped, an incomplete drive-path disclosure, a build receipt not tied to any file content, and a lint regression. None of them needs any module under `lean/` to be re-verified.

## 1. Conflict of interest

- **Reviewer:** Claude Opus 5.5 (`claude-opus-5-5`, Anthropic). I have no memory of earlier sessions, but the same model family has a direct stake in parts of this release.
- **COI scope (Claude-authored components):** `ClaudeAutopsy` (5 files), `KLevelChainIIArcs.lean`, the 133 FLINT `PhiData` runs, `CertificateGroundingFamP.lean`, `ReadonlyArchive_portable.c`, `PrincipalizationCertRepro.lean`, `PrincipalThmBcOne.lean`, `next_live_cuts_closures.json`, `mathlib_extraction_scanner.py`, and reviews R1a, R2a, R2b, R3a, R4a, R5a–R8a.
- **COI on the T6 suite:** the release says an "Anthropic Claude Opus" audit of T6 found zero blocking findings. That audit is not archived, and my own T6 assessment comes from the same model family.
- **COI on §3.4:** the comparison target `lsernau/grh-lean` lists "Copyright 2026 Anthropic, PBC" in `grh/NOTICE`. I had no involvement with it.
- **Mitigations:**
  - I re-executed every check myself.
  - A separate Claude instance gave the upgrade modules a static semantic read. It was briefed with the code and paper only, not my conclusions. I re-checked in the source every finding of theirs that I rely on.
  - A non-Claude R9b should still confirm R1, R2 and the T6 reading.
- **Limitations:**
  - No Lean or TeX toolchain is installed here, so I compiled nothing. Tier (A) status rests on the receipts plus static reading, and the Lean-grammar judgments in R1 are static.
  - Network use was limited to a shallow clone of the public `lsernau/grh-lean`. No private data was sent.
- **Read-only discipline:** all work happened in `%TEMP%\r9a_audit_*`. The frozen digests are unchanged afterwards, and my execution copy is byte-identical to the pristine unpack. The one side effect is that a read-only `git status` refreshed git's stat cache in `github_zenodo_release/.git/index`. That file is not part of any deliverable.

## 2. Verification table

| # | Check | Result |
|---|---|---|
| 1 | Frozen digests | zip `8241735f…` (1,982,234 B), PDF `719dd5dc…` (449,336 B, 46 A4 pages), `main.tex` `abc4b8c8…`. The PDF and TeX are identical across `paper/`, the zip and `hexagon_submission/`. The Hexagon zip is one self-contained `main.tex` (no `\input`, `\include` or `\includegraphics`). ✅ |
| 2 | Unpack | 257 files. No archive comments, extra fields or `..`/absolute names. `diff -rq` against `github_zenodo_release/` shows the zip is byte-identical to the tree. ✅ |
| 3 | `SHA256SUMS.txt` | 256 entries, the same set as all files except itself. `sha256sum -c --strict` gives 256/256 OK. LF only, no duplicates. "Sorted" means case-insensitive per-path-component order, the same convention as v2.1.0 (see O1). ✅ |
| 4 | Nested `01_default_replay/SHA256SUMS.txt` | 33/33 OK and set-equal. ✅ |
| 5 | Lean sources | 72 files and exactly 22,667 lines. Upgrades: 1,673 + 739 + 708 = 3,120. Bridge: 62 lines. My own comment/string-stripping scanner found no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`, `sorryAx`, `opaque`, `partial` or `#exit`. ✅ |
| 6 | Upgrade targets | All 101 resolve to declarations (17 theorems; 27 theorems + `def rho2Hom`; 55 theorems + `AnalyticInput.positiveData`). Source SHA-256 and line counts match the receipts 7/7. ✅ |
| 7 | JSON | 78/78 parse with duplicate keys and NaN rejected. No BOMs, and zero `sorryAx` in any JSON. ✅ |
| 8 | `WIN_V22_RUNNER_RECEIPT.json` | 31/31 modules exit 0 under both `lean` and `leanchecker`, wall 3,220.506 s. 252/252 targets, 8 axiom-free, standard axioms only. 21/21 exports match byte-for-byte and by SHA-256. Total bytes 4,732,546,928 = 2,870,657,457 (baseline) + 298,669,300 + 466,622,145 + 1,096,598,026. `PrincipalizationCertRepro` gives the expected 2/2/0. ✅ |
| 9 | Cross-platform | Recomputed myself: 24/24 Linux `.olean`s equal Windows v2.2, 24/24 source SHAs match, and v2.1 Windows equals v2.2 Windows on all 24. The 7/7 upgrade `.olean`s match their receipts (same-workstation determinism). ✅ |
| 10 | Numbers in the docs | All 20 export-bearing rows of the ledger (Table 16) match lines, targets, con-leche/nanoda counts, MB and source SHA. Tables 1, 10 and 11 and the README sums reconcile (3/1,325/37; 13/8,880/185; 16/222). ✅ |
| 11 | Digests in the docs | Every hex token of 12+ characters in `main.tex`, README, `.zenodo.json`, `CITATION.cff`, AI_DISCLOSURE, NOTICE and the receipt READMEs resolves to a file or receipt value. The 6 exceptions are external binaries and the Jaswal PDF, by design. All 213 comma-grouped numbers and all 77 16-hex digests in the TeX appear in the PDF text, so the two are in sync. ✅ |
| 12 | `run_live_cuts_repro.py --verify-bundle` | `BUNDLE_VERIFIED`: 2/1/15 and 5/2/50 patches, 27 files, 897 modules, 900+4 `.olean`s, 256 sums. ✅ |
| 13 | `verify_receipt_redaction.py` | `REDACTION_VERIFIED`: 7 receipts, 53 paths. ✅ |
| 14 | `reproduce_lean4.py --dry-run --external-check` (and `--baseline-only`) | 31 modules, 21 exports, 103+44+101+4 = 252 targets. With `--baseline-only`: 24 modules, 14 exports, 151 targets. Both exit 0. ✅ |
| 15 | `bash -n tools/run_linux_clean_replay.sh` | Exit 0, no CR, ASCII only. `--baseline-only` passes through. ✅ |
| 16 | `gen_blueprint.py --out-dir <tmp>` | `.tex`, `.dot` and the summary are byte-identical (60 clusters; pillars 23/12/9/8/8; 145 leaves; 5 chokepoints). ✅ |
| 17 | `verify_f23_and_delta.py`, run in an empty temp dir | PASS: 1,229 primes and 1,280 prime powers. The receipt is byte-identical (`04f7f0b6…`) under python-flint 0.9.0 / FLINT 3.6.0. Splitting counts 193/627/408/1. The mathematics is hand-checked (§3). ✅ |
| 18 | `audit_60_clusters_vs_condensed.py` against a fresh clone of public `lsernau/grh-lean@72fead10` | The certificate regenerates byte-identically (`a850c171…`), with 15/21/24 overall and per pillar. ✅ |
| 19 | Upstream recount | 803/794 files. Raw lines 477,124 / 112,827 match exactly. The `Main` import closure covers 803/803 and 794/794; toolchain 4.35.0. `grh/src/Lib/` is 495 files and 285,088 lines, with no `New` imports. The README quote, the existence-only `New.chebotarev` and the "without reciprocity" `ChowlaSelberg` scope are all verbatim. Non-blank and code-line counts differ slightly (N2). ✅ |
| 20 | `phaseC_clean_replay.py` negative tests | No arguments: exit 2. Empty archive dir: exit 1, "Missing 892 verbatim .oleans". 892 placeholder `.olean`s plus tampered sources: exit 1, Stage-1 `P_MOD field mismatch`. No test emitted PASS. The script SHA matches the self-test receipt (`c36ea243…`). ✅ |
| 21 | Privacy (all 257 files, plus PDF text, raw bytes, 148 inflated streams and metadata) | Zero hits for `<WORKSTATION_USER>`, `AppData`, real `C:\Users` paths (4 literal meta-mentions are discussed in O8), home directories, private IPs, tokens, hostnames, share or account URLs, and gmail. Redactions are `<WORKSTATION_HOME>` only. Remaining drive roots: two disclosed, two undisclosed (R4). ⚠️ |
| 22 | `main.tex` / PDF | ASCII only, no CR, ends in LF, no BOM. 55 labels with no duplicates, every ref defined, 29/29 citations, environments balanced, no `??`. All 528 font references are embedded subsets. The author's lint fails (R6). ⚠️ |
| 23 | R5–R8 regression guards | All intact (`15,876`/`8,249`/`96`, the all-K Smith Tier (C) proof, `T ≥ 24` and `q_n ≤ U_n`, `f645d4143390634b`, six runner fixes, 19-of-24 / 5 timing split, narrowed `s_0165`, 72,823.24 / 75,891.05 s wall-time split, `(dev01)`, the O1 UUID, O4 non-circularity, `prop_6_5_superosc_series`, `T6-M1`, open 7-module Linux replay). Phase C TSVs recounted: 528/900 (469/495, 56/402, 3/3) and 4/4. ✅ |
| 24 | DOI policy | Only DOIs `24555198`, `24555199` and `24558569` appear across all files and the PDF; `24584643` is absent everywhere. `f847791` present. ✅ |

## 3. Mathematical and logical sanity check (new v2.2.0 claims)

- **Proposition 6.5 / `SubPolySuperoscSeries`:** the definitions match the paper under the index shift m = n + 1:
  - `blockB` and `blockDelta` match b and δ, with 1/(4(m+1)(m+2));
  - L = ⌈mK⌉;
  - ℓ ∈ [L, 6L].

  The headline theorem (`lean/upgrades/SubPolySuperoscSeries.lean:1619`) states W > 0 and W/U → 0, and concludes:
  - absolute convergence;
  - |g\*| ≤ eᵘ;
  - g\* ≤ 0 on every window;
  - the Laplace identity for Re s > 1;
  - holomorphy off `poleSet`;
  - a nonzero-residue simple pole at every point of `poleSet`;
  - LUB of the real parts = 1, unattained.

  The last two conditions force `poleSet` to be discrete and closed, so "meromorphic continuation" really is captured. The proof sketch's constants check out (2^{11L}, 14L log 2, 4δₙ). This is faithful and non-vacuous.
- **`PostRHAbelianClosure`:**
  - **The endpoint:** `AlpogeDirichletGRHEndpoint` is a genuine hypothesis (`def … : Prop`), byte-identical to upstream `Statements.lean:6–8`. It is standard GRH in half-plane form, covering imprimitive and principal characters with the pole excluded.
  - **What the module proves:** the derived results are correctly conditional, while the S₃ results are unconditional. Σ|χ|² = 6 holds. The (s−3/4)(s−1/4) counterexample is valid.
- **T6 suite:**
  - **Formal content:** the algebra, q-series and local-Euler results are unconditional, and the RS-GRH criteria take `AnalyticInput` and the windows as explicit hypotheses. According to the second reader, `AnalyticInput` is satisfiable and not tautological.
  - **FLINT certificate mathematics, all correct:**
    - ρ⊗ρ = 1 + sgn + ρ;
    - the Δ tensor power sums equal u_k²;
    - x³−x−1 ≡ (x−3)(x−10)² mod 23;
    - 59 = 5² + 5·2 + 6·2² (split) and 13 = 2·2² + 2 + 3 (3-cycle), with 59 ≡ 13 mod 23;
    - τ(2)²/2¹¹ = 9/32;
    - 17,983 and 429 are π(x) − 1;
    - the Chebotarev obstruction holds for every M.
- **60-cluster comparison:** pillar sums and percentages are correct. The classification is hard-coded (Tier C), and the Tier (B) checks are narrower than claimed (R3). The uncertified zero-hit claims are true by my upstream scan.
- **89/89 extracts:** internally consistent (1+12+20+56; 1+12+5+5), but not tied to file content (R5).

## 4. Findings

### Blocking: 0

### Major: 0

The second reader rated R1 and R2 Major. I downgraded both because no Tier (A), (A\*) or (B) result depends on them, the paper already flags the bridge as uncompiled with T6-M1 open, and both are fixed by text or template edits with no re-verification.

### Minor, required: 6

- **R1. The bridge template does not parse as shipped, and its self-description is wrong** (`tools/grh_compact_bridge/PostRHUnconditionalCompact.lean`).
  - **Doc block before imports:** the `/-! … -/` block (lines 1–33) precedes `import Main` (line 35). In Lean 4 that block is a token, so the imports would be rejected. Of the 1,668 import-bearing Lean files I checked (release + upstream), this is the only one with that layout.
  - **Untyped theorem:** line 59 is `theorem unconditional_master_closure :=` with no type.
  - **Wrong header claims:** "Ready-to-Compile" (line 2), "single 35-line" (line 7; the file has 62), and "release v2.1.0" (line 5).
  - **Incomplete port list:** lines 18–20 list 5 dependencies, but the real closure has 11 (it also needs `AlpogePrimeCountingBridge` and five `AlpogeSimplified.*` modules).
  - **Overclaiming docstring:** lines 56–58 promise much more than RH ∧ zeros-on-line ∧ primitive zeros-on-line.
  - **Consequence:** the claim at `paper/main.tex:732` that the template is "bundled to discharge this hypothesis verbatim" cannot be met by this file.
  - **Fix:** move the doc block after the imports, add the theorem's type, and correct the header, docstring and port list.
- **R2. Formal paraphrases overstate what specific identifiers prove.** Text edits only.
  - **`main.tex:1169`** (the "Faithful paraphrase" column) credits `alpogeGRH_master_closure` with products, 𝒲_λ(G_z) and S₃. Its actual statement (`PostRHAbelianClosure.lean:295–296`) is only RH ∧ zeros-on-line ∧ primitive zeros-on-line.
  - **`main.tex:1170`** folds the η-product, the 2 log 23 weight and `ArchiveSurface` into `f23_tensor_GRH_of_windows`. Its actual statement (`PostRHNonAbelianFrontier.lean:132–136`) is: `AnalyticInput` plus windows imply `StripGRH L`.
  - **`main.tex:738`** says Lean "proves" the ramified weight 2 log 23. That value is set by definition (`T6Rankin.lean:75–77`), and the (1−T)² local factor comes from outside Lean.
  - **`main.tex:739`** omits the explicit `factor` hypothesis of `cubic_hecke_GRH_of_tensor_windows` (`PostRHNonAbelianFrontier.lean:142`).
  - **`main.tex:737`**: the "rfl via `endpoint_specification`" is a local-to-local `rfl` (`PostRHNonAbelianFrontier.lean:20–25`). The match with upstream is textual identity, which I confirmed by diff, not a checked definitional equality.
  - **`main.tex:732`** item (iii) lists the S₃ results as conditional on the endpoint, but they are unconditional.
- **R3. §3.4 overstates what the Tier (B) certificate checks.**
  - **The claims:** `main.tex:414` says the anchored-regex checks cover the 60 clusters, the 16 dead leaves and the 27 landmarks. The script header (lines 3–5) says the same about "ALL 27 tracked landmarks".
  - **What the tool does:** it only checks that cited files exist and that the 24 ELIMINATED clusters have zero regex hits. The 16 dead-leaf statuses are hard-coded. `ThmBc`, `stickBound`, `ThetaLocalInputs` and `LiteratureCMHypothesis` appear in neither the script nor the certificate.
  - **Effect:** the zero-hit statements at `main.tex:440` ("all 27 … 0 hits" and "5/16 … 0 hits") are not certified by the shipped certificate.
  - **They are true:** my scan of upstream gives 0 hits for all of them, with one wrinkle. The bare word `mirabolic` hits 4 + 3 upstream files, which use an unrelated level-structure subgroup, so the search pattern needs to be stated.
  - **Fix:** either extend the tool and regenerate the certificate, or reword the text to scope Tier (B) to the 60 clusters.
- **R4. The drive-path disclosure is incomplete.**
  - **Disclosed:** `main.tex:1254` and `receipts/v2_2_upgrades/README.md:17–19` list exactly two non-user roots.
  - **Undisclosed root:** `D:\master_upgrade_20261127\work_p2\…` appears in `LSERNAU_LIB_USABILITY_AUDIT.md` (lines 4, 86) and `MATHLIB_PR_MASTER_ROADMAP.md` (lines 27, 71, 108, 118).
  - **Out-of-scope path:** a `D:\math_science_campaign_20261127\T4_…` path sits in `MATHLIB_PR_MASTER_ROADMAP.md:39`, outside the "five T6 receipts" the disclosure names.
  - **Severity:** no PII is involved.
  - **Fix:** redact these or disclose them.
- **R5. The 89/89 extract receipt is not tied to any file content.**
  - **What's missing:** `STANDALONE_EXTRACT_BUILD_RECEIPT.json` records only per-library counts and times. It has no module list, no original or cleaned-source SHA-256, no Lean/Mathlib versions, no platform and no logs.
  - **What rests on it:** the abstract (`main.tex:55`), Table 1, and §4 (`main.tex:491`), which names five leanchecker flagships that the receipt does not contain. It is labelled Tier (B).
  - **Fix:** add a manifest, or relabel the result as a reported workstation build.
- **R6. The author's own lint gate now fails.** `paper/lint_tex.py` passes on `v2.1.0` and fails on v2.2.0 with 10 first-person lines ("we"/"our" at lines 53, 56, 113, 115, 413, 440, 441, 491, 503, 732), all in new text. Fix by rewording, or retire the gate, in which case this becomes Optional.

### Minor, recommended (not required): 5

- **N1. Cross-audits cited but not archived.** The Codex "PASS" is cited inside the proof of Proposition 6.5 (`main.tex:806`). The Claude Opus T6 audit is cited at `main.tex:735`, `:883` and `:901`. Neither report is in the bundle.
- **N2. Exact upstream counts don't reproduce.** The paper's non-blank/code counts (432,547 / 299,919 and 95,050 / 76,168) compare with my 432,527 / 299,902 and 95,030 / 76,149. Raw counts and ratios are unaffected. No counting method is archived.
- **N3. Three `SubPolySuperoscSeries` targets lack an in-source `#print axioms`** (lines 94, 236, 409). Per-target evidence for them exists only as the aggregate Step-5 count.
- **N4. Lean docstrings and names overstate in places.**
  - Upstream names are written as `Main.*` although they are root-level.
  - The docstrings claim Kronecker–Weber scope.
  - `rho2_irreducible_inner_product` and `alpogeGRH_does_not_force_arbitrary_symmetric_factor` are named more strongly than they prove.

  Defer these: editing the source changes the pinned SHAs.
- **N5. `deltaLocal` normalization is unpinned.** It reads τ(p) from Mathlib's `ModularForm.discriminant` with no pinning lemma such as coefficient 2 = −24. If the normalization were off, `delta_tensor_GRH_of_windows` would be vacuous for classical R_Δ. I could not verify this without Mathlib.

### Optional: 11

- **O1. Checksum ordering.** `SHA256SUMS.txt` uses case-insensitive path-component order, so `LC_ALL=C sort -c` fails. Document the convention.
- **O2. Export-count phrasing.** `.zenodo.json`, README and AI_DISCLOSURE say "4,732,546,928 B across 21 exports" next to "21 primary modules". The 21 exports are 18 primary + 3 diagnostic.
- **O3. Stale labels.**
  - The `lakefile.toml` comment still describes only the 24 baseline modules.
  - `reproduce_lean4.py` calls the upgrades "v2.1.0–v2.2.0", although all 7 are new in v2.2.0.
  - The `audit_60` docstring says "(v2.1.0)".
- **O4. Table 11 A3 entry.** The "v2.2.0 runner" row includes A3, but the only A3 receipt is from v2.1.
- **O5. `verify_f23_and_delta.py` reproduction notes.**
  - Byte-exact reproduction needs python-flint 0.9.0, while `requirements.txt` allows ≥ 0.6.
  - It writes its receipt into `tools/`, not `receipts/v2_2_upgrades/`.
  - It needs user site-packages, so it fails under `python -I`.
  - "BAD: 0" is not a field in the receipt.
- **O6. Companion-doc hygiene.**
  - The blueprint has dead or unshipped links (`T6_REPORT.md`, `DIARY_RESEARCH.md`, a `<WORKSTATION_HOME>` path).
  - Other docs refer to `O-01.md` and to "Paper 3/4".
  - `MATHLIB_PR_MASTER_ROADMAP.md` claims "5/5 PASS" for campaign modules that are not shipped.
- **O7. Mixed line endings.** `T6Rankin.lean` and `PostRHNonAbelianFrontier.lean` are CRLF; the other upgrade modules are LF. This is safe under `* -text`.
- **O8. Literal `C:\Users` hits.** There are 4, all "0 hits for `C:\Users`" statements inside the archived R5a–R8a reviews. They are not leaks.
- **O9. Runner receipt not self-identifying.** `WIN_V22_RUNNER_RECEIPT.json` records no digest of the runner or the tree.
- **O10. `lsernau/grh-lean` attribution.** Its `grh/NOTICE` names Anthropic, PBC as copyright holder. The bibliography could mention that.
- **O11. Lean nits.** The `s3Cycle3` docstring gives the cycle direction backwards, and `rho2Hom`'s codomain is the matrix monoid. Both are harmless.

## 5. Final verdict: **`MINOR REVISION`**

**Path to `ACCEPT`:**
1. **Fix R1–R6.** These touch only `main.tex`, the PDF, the bridge template, two companion `.md` files, the extract receipt and optionally the `audit_60` tool and certificate. No file under `lean/` changes, so no Tier (A) re-verification is needed.
2. **Re-freeze the release:** regenerate `SHA256SUMS.txt` and re-run `--verify-bundle` and the redaction check.
3. **Get an independent confirmation:** given my COI, a non-Claude R9b should confirm R1, R2 and the T6 assessment.
