# Round 10a sign-off audit: Paper #2 unified release `v2.2.0`

**Verdict: `MINOR REVISION`.** I found 0 Blocking, 0 Major, 3 required Minor and 8 Optional issues.

Almost every R9a and R9b item is closed, and most closures held up under independent checks. Three new problems block `ACCEPT`:

- **Stale counts:** the manuscript still has old line counts in two places, so it contradicts itself.
- **Nonexistent identifier:** Table 15, the formal-signature table R2 targeted, names `f23TensorWeight`, which does not exist in the Lean code.
- **Stale Hexagon files:** `hexagon_submission/` still holds the old RC1 PDF and the old disclosure file.

All three are text or packaging fixes. No Lean file or receipt needs to change.

## Conflict of interest and method

- **Conflict of interest:** I am Claude Opus 5.5, the same model family that wrote parts of this release, the R1a–R9a audits, and the `lsernau/grh-lean` copyright notice ("Copyright 2026 Anthropic, PBC").
- **How I compensated:** I re-ran everything I could, pulled the upstream sources myself, and tried to break the tools with my own inputs.
- **Read-only discipline:** all work happened in `%TEMP%\r10a_audit_20261128_180937`. I never executed or ran git inside the workspace; I only copied files out, hashed them, and ran a `diff -rq` that excluded `.git`. The five frozen digests are unchanged afterwards, and the unpacked copy matches its manifest 260/260.
- **What I could not do:** no Lean toolchain is installed, so I rebuilt nothing. The Tier (A) status rests on the receipts plus my static reading.
- **Network use:** I fetched three public sources at their pinned commits: `lsernau/grh-lean@72fead10`, the 89 extract files plus `Statements.lean`/`Main.lean` from `riemann-hypothesis@79c751e0`, and one Mathlib file at `0df444a3`. No private data was sent.

## Verification table

| Check | Result |
|---|---|
| Frozen digests (5 files) | All match the hashes and byte sizes in the brief. The PDF has 47 A4 pages, all 41 fonts embedded, no `??`. ✅ |
| Zip and checksums | 261 files. No archive comments, extra fields, duplicates or unsafe paths. The zip matches the workspace tree exactly. `SHA256SUMS.txt` verifies 260/260, is LF-only and passes `LC_ALL=C sort -k2 -c`. The nested Linux manifest verifies 33/33 and is also sorted. ✅ |
| PDF matches TeX | All 217 comma-grouped numbers and all 80 16-hex digests in `main.tex` appear in the PDF. ✅ |
| Lean sources | 72 files / 22,674 lines. Upgrades: 3,127 lines. Core + companion + upgrades: 11,193 lines. The 13 Case Study 2 modules: 8,887 lines (a subset of the 21, not a separate group). No forbidden tokens in any of the 72 files or the bridge. ✅ |
| 7 upgrade modules | Source SHA, line count and target list match the receipts 7/7. Every target has an in-source `#print axioms` (17/17, 28/28, 19/19, 18/18, 12/12, 6/6, 1/1). ✅ |
| `WIN_V22_RUNNER_RECEIPT.json` (receipt-level only) | `runner_sha256` equals the SHA of `tools/reproduce_lean4.py`. All 31 modules match the bundled sources and exit 0. Exports total 4,732,546,928 B, and all 21 match their producer receipts. Targets sum to 252, with full names on. I recomputed 24/24 Linux = Windows `.olean`s, and the 7/7 upgrade `.olean`s tie to their producer receipts. ✅ |
| Release tools | Bundle check passes with 260 sums, and the redaction check passes. The runner dry-run plans 31 modules / 21 exports / 252 targets (24 / 14 / 151 with `--baseline-only`). `bash -n` passes, and `phaseC_clean_replay.py` still has its accepted R8 digest. ✅ |
| FLINT certificate | Replayed under python-flint 0.9.0 and FLINT 3.6.0: 1,229 primes and 1,280 prime powers. The receipt came out byte-identical (`04f7f0b6…`). ✅ |
| JSON | All 79 files parse with duplicate keys and NaN rejected. No BOMs, no `sorryAx`. ✅ |
| R5–R8 regression guards | All present in the text, including 15,876/8,249, `f645d414…`, `s_0165`, `T6-M1`, `T ≥ 24` and `q_n ≤ U_n`. Phase C recounts to 528/900 (469/495, 56/402, 3/3) and 4/4. Only the three DOIs 24555198, 24555199 and 24558569 appear anywhere. ✅ |

## Status of every R9a and R9b item

| Item | Status | Evidence |
|---|---|---|
| **R1 / R22-m6(b,d): bridge template** | ✅ Closed | Imports are on lines 1–2, the doc block comes after them, and the master theorem has its explicit 3-part type. The 12-module list matches the real import graph exactly (11 dependencies + `PostRHAbelianClosure`). The header says v2.2.0 and the counts are correct. The upstream theorems are root-level with matching types. The endpoint definition is byte-identical across `79c751e0`, `grh/`, `grh-compact/` and the local module. No module or namespace names clash. Still uncompiled, which is disclosed as `T6-M1`. |
| **R2 / N5: formal paraphrases** | ⚠️ One residual (new finding 2) | Fixed: the 3-part master-closure statement, the local `rfl` versus upstream textual-diff distinction, the defined `2 log 23` weight with `(1−T)²` marked external, the explicit `factor` hypothesis, and the separation of unconditional from conditional S₃ results. The normalization note for Mathlib's Δ is accurate: pinned Mathlib defines `discriminant z := (eta z) ^ 24` (line 50) and proves `discriminant_qExpansion_coeff_one` (line 212). |
| **R3 / R22-M1 / R22-m1: 60-cluster audit tool** | ✅ Closed | Against a fresh clone of the pinned upstream, the certificate regenerates byte-identically (`9bec7227…`): 15/21/24 clusters, dead leaves 11/5, 0 hits on all 27 landmarks and all 6 wrappers, exact line counts, and a recorded commit. The self-test passes 4/4 and its receipt also regenerates byte-identically (`6badf9bb…`), with no username leaks. I ran 9 extra mutations of my own. Injections into `grh-compact/`, the anchored `cuspidalMirabolic` pattern, a deleted cited file and an empty source directory all fail as they should, and bare `mirabolic` correctly passes. With every source file converted to CRLF, the certificate differs only in `verified_git_commit` (my copy had no `.git`). |
| **R4: drive paths and privacy** | ✅ Closed | Zero `<WORKSTATION_USER>` hits in all 261 files and in the PDF (text, raw bytes, all 149 inflated streams, metadata). Outside the archived reviews, the only drive roots are the two disclosed ones. Both companion docs now use `<WORKSTATION_WORK>`. `24584643` appears only in two archived negative-verification sentences (R9a line 49, R9b line 291). The only `C:\Users` hits are statements of the form "0 hits for `C:\Users`" inside archived reviews. |
| **R5 / R22-M2: 89-module extract receipt** | ✅ Closed, independently confirmed | The new manifest pins all 89 modules, 17,435 lines and 23 `leanchecker` leaves, and `runner_sha256` matches the script. **I matched all 89 LF-source SHA-256 digests and all 89 line counts against public `79c751e0` myself.** There are no external imports and the module order is topological. `--dry-run` exits 0, and a tampered receipt exits 1. The active docs label it honestly as a reported workstation build. |
| **R6: lint gate** | ✅ Closed | Exit 0, `passed: true`, `first_person_hits: 0`, `errors: []`. `lint_tex.py` is not in the zip, so I ran the workspace copy (`c6be307e…`) against the unpacked `main.tex`. My own scan agrees: the only standalone "I" matches are Roman numerals and math. |
| **N1: unarchived cross-audits** | ✅ Closed | Each is now described as "in an unarchived producer note" (`main.tex:735, 806, 899, 901`). |
| **N2 / R22-m3: upstream line counts** | ✅ Closed | Exact values, with the counting method stated (`main.tex:114`). The old values are gone from all active files. |
| **N3: missing `#print axioms`** | ✅ Closed | 17/17 in `SubPolySuperoscSeries`. |
| **N4: overstated docstrings and names** | ◑ Partial (Optional) | `Main.*` is now `_root_.*`. The Kronecker–Weber claim is narrowed only in the module header: lines 442, 446 ("Full Kronecker–Weber Abelian Scope Closure") and 462 still claim it. Two strongly worded theorem names are unchanged. |
| **O1: checksum ordering** | ✅ Closed | Both manifests are C-sorted. |
| **O2: export-count phrasing** | ✅ Closed | Now reads "21 exports [18 primary + 3 diagnostic]". |
| **O3: stale version labels** | ✅ Closed | The lakefile comment is updated, and no `v2.1.0` labels remain in the new tools. |
| **O4: Table 11 A3 entry** | ✅ Closed | Now reads "+ A3 (`v2.1.0`)". |
| **O5: FLINT reproduction notes** | ✅ Closed | The 0.9.0 pin and the receipt location are documented, and the replay is byte-exact. |
| **O6: companion-doc hygiene** | ✅ Closed | Links are fixed, and the external campaign items are labelled "not shipped". |
| **O7: mixed line endings** | ◻ Open (harmless) | Two upgrade modules are still CRLF, which is what their pinned SHAs record. |
| **O8: `C:\Users` mentions** | ✅ By design | They are statements in archived reviews, not real paths. |
| **O9: runner receipt identity** | ✅ Closed | `runner_sha256` added. |
| **O10: Anthropic attribution** | ✅ Closed | The bibliography entry now carries the Anthropic copyright note. |
| **O11: Lean nits** | ◑ Partial | The 3-cycle docstring is fixed: `s3Swap12 * s3Swap01` really is (0 2 1), which I checked by hand. The `rho2Hom` docstring still says "Group homomorphism" for a map into the matrix monoid, and a `(0 1 2)` label remains at line 546. |
| **R22-m1: platform-dependent output** | ✅ Closed | The blueprint regenerates byte-identically under four different hash seeds. Its `.dot` and summary SHAs now equal R9b's Linux outputs. |
| **R22-m2: `source_sha256` count** | ✅ Closed | My recount gives 148 occurrences, 141 matching bundled files (46 unique, 39 matching). The 7 unmatched are all in `slice_frontend_receipt_P.json`. The historical 25/32 figure is now labelled as the baseline subset. |
| **R22-m4: Chebotarev wording** | ✅ Closed | Now says "qualitative … explicitly without a quantitative density value", which matches upstream `New.chebotarev`. |
| **R22-m5: blueprint links** | ✅ Closed | 0 broken relative links, and unbundled notes are labelled as such. The only broken link in the whole tree is a deliberately redacted URL in archived review R4c. |
| **R22-m6(a, c)** | ✅ Closed | `_root_.*` names and the cycle direction are fixed. |

## New findings

**Blocking: 0. Major: 0.**

**Minor, required (3):**

1. **Stale line counts contradict the rest of the paper.**
   - `main.tex:151` (Table 1 caption, PDF p. 6) says "21 primary modules (11,186 lines …)". It should be 11,193.
   - `main.tex:652` (opening of §6, PDF p. 22) says 8,880 / 1,673 / 739 lines. It should be 8,887 / 1,676 / 743.
   - These conflict with Table 1's own row, `main.tex:102`, `:732` and `:806`, the README, `AI_DISCLOSURE` and `.zenodo.json`.
2. **Table 15 names an identifier that doesn't exist** (`main.tex:1170`, PDF p. 40).
   - It writes `T6Rankin.AnalyticInput f23TensorWeight`, but no `f23TensorWeight` exists anywhere in the Lean code.
   - The real hypothesis is `T6Rankin.AnalyticInput f23Local L`, where `f23Local := T6Rankin.level23Local T6Coefficients.eta23Coeff`.
   - The `StripGRH L` conclusion is correct.
3. **The Hexagon folder ships stale files.**
   - `hexagon_submission/main.pdf` (`719dd5dc…`, 46 pages) is byte-identical to the RC1 PDF that R9a and R9b reviewed.
   - `hexagon_submission/AI_DISCLOSURE_AND_PROVENANCE.md` (`837faae8…`) still carries the old figures: 11,186 / 22,667 / 3,120 lines, a "62-line" bridge and "20 reviews".
   - Only `hexagon_source.zip` was refreshed; its `main.tex` is current.

**Optional (8):**

- **a. Extract reproduction tool:**
  - it never compares rebuilt `.olean`s against the 89 pinned SHAs;
  - its docstring mentions a `--verify-manifest` flag that doesn't exist;
  - 24 TateCohomology modules were rebuilt with default flags but are not named, while the tool replays everything with the recorded flags.
- **b. 60-cluster audit tool:**
  - `verified_git_commit` is recorded but never compared with the expected commit;
  - some checks rely on `assert`, which `python -O` would skip;
  - the self-test only injects into `grh/`;
  - a partial input tree still exits 0 (the certificate diff exposes it).
- **c.** The self-test receipt embeds a Windows `\` path, so it is byte-reproducible on Windows only.
- **d.** The disclosure sentence says the two drive roots are the only ones "across the entire release", but archived R9a quotes two more paths (lines 117–118). Adding "outside verbatim quotes in `reviews/`" would make it exact.
- **e.** The remaining parts of N4, O11 and O7. These would change pinned source SHAs, so defer them.
- **f.** `lint_tex.py` is not shipped in the release.
- **g.** `requirements.txt` still allows `python-flint>=0.6`; only a comment pins 0.9.0.
- **h.** The bridge template is still uncompiled (`T6-M1`), which the paper discloses correctly.

## Path to `ACCEPT`

1. Fix `main.tex:151`, `:652` and `:1170`, then rebuild the PDF.
2. Replace or remove the stale `main.pdf` and `AI_DISCLOSURE_AND_PROVENANCE.md` in `hexagon_submission/`, and re-zip `hexagon_source.zip`.
3. Regenerate `SHA256SUMS.txt` and the Zenodo zip.

None of this touches `lean/` or any receipt. A diff-level confirmation of those files would be enough to sign off.
