# Adversarial Verification Audit — Paper #2, `v1.1.0` candidate — Claude Code (`fable`), Round 3 (R3a)

**Object reviewed:** `paper/main.tex` (1,741 lines, 198,041 B, SHA-256 `a80d6b59…`), `paper/main.pdf` (39 pp., `665a7c69…`), `github_zenodo_release/` (git `8cb7d11`, tag `v1.1.0`, 106 tracked files), `zenodo_release_v1.1.0.zip` (`68296da4…`, 106 members), `hexagon_submission/`, and, for regression, `zenodo_release_v1.0.0.zip` (`df619f16…`, 97 members).
**Date:** 2026-11-26. **Mode:** read-only. This report is the only file written inside the project. No `lean`, `leanchecker`, `lake`, export checker or `SliceFrontend*` binary was run. All Python ran as `python -B -I` on scripts kept in the system temp directory; `git` ran with `--no-optional-locks`; `pdftotext` wrote to the temp directory. After the audit: `git status --porcelain --ignored --untracked-files=all` is empty, `.git/index` still has its 11:01:18 timestamp, and there is no `__pycache__`, `.pyc`, `.olean` or `.export` anywhere under the project.

Line numbers for `main.tex` refer to `paper/main.tex`, which is byte-identical to `github_zenodo_release/paper/main.tex` and to the single member of `hexagon_source.zip`.

---

## 0. Conflict of interest (mandatory declaration)

This referee is an Anthropic Claude model (Claude Code, `fable`). **Claude Code authored three of the components this round exists to audit:**

- `lean/archive_linked/live_cuts/PrincipalThmBcOne.lean` (the Stage-3 Stickelberger bypass),
- `receipts/structural/next_live_cuts_closures.json` (the post-PFCM closure autopsy, "C3"),
- the refined-DAG Mathlib extraction scan ("C2") from which `receipts/structural/mathlib_extraction_summary.json` was extracted.

Earlier Claude sessions also authored the five `ClaudeAutopsy` modules, `KLevelChainIIArcs.lean`, `CertificateGroundingFamP.lean`, `tools/ReadonlyArchive_portable.c`, `PrincipalizationCertRepro.lean` and its two controls, the 133 `PhiData` SNF runs, reviews R1a, R2a and R2b, and several passages of the v3 text. I am not independent for any of these. Findings that touch them are marked **[COI]**.

Three of the four Major findings below concern how Claude-authored `v1.1.0` components are described or disclosed. I did not soften them. An independent non-Claude audit (Web ChatGPT `6 Pro -> Latest`, `4/4`, **R3b**) is to follow and should own the sign-off on the three components above and on every **[COI]** item.

---

## 1. Verdict

### **REVISE (text-only)** — `0 E / 4 M / 14 m`

| Class | Count | Nature |
|---|---|---|
| **Errors (E)** — broken integrity, wrong hash, wrong headline number | **0** | — |
| **Major (M)** — statement contradicted by, unsupported by, or materially incomplete relative to the bundled evidence | **4** | all prose or one submission-form field |
| **Minor (m)** — precision, labelling, traceability, hygiene | **14** | — |

Nothing in the bundle is broken. The manifest, the commit, `git archive HEAD` and the zip agree byte for byte. Every count, delta, landmark set, wall-clock time and digest that the manuscript quotes for Stages 1–3 reproduces from the receipts. Every number in §5.5 and in the C3 paragraph equals a field of the cited JSON. The `v1.0.0` material is untouched: 89 files are byte-identical to `zenodo_release_v1.0.0.zip`, and lines 141–1167 of `main.tex` (all of Sections 2–4) are unchanged.

What needs revision is the prose around the new material. By file timestamps the `v1.0.0` source is from 10:27 and the `v1.1.0` source from 11:00 on 26 November, while the last archived review (R2c) is from 09:33. None of the six archived reviews covers the new text. Four statements in it do not hold up against the bundle:

1. **R3-M1** — the Hexagon AI-disclosure field still describes `v1.0.0`: it says "36 JSON receipts" (there are 42) and omits every `v1.1.0` role, including Claude's authorship of the three components listed in §0.
2. **R3-M2** — §5.5 asserts "zero regex `sorry`/`axiom` tokens" for the 14 subgraphs and for the Hironaka directory; the bundled summary records `null` for all 14 and has no such field for Hironaka.
3. **R3-M3** — the C3 paragraph says the five further cuts total 4,060 vanished declarations and 23 surface landmarks; the five cuts contribute 309 and 4. The quoted figures include the 3,751 and 19 of the `S895` baseline.
4. **R3-M4** — the Tier (A*, reported) boundary statement no longer says the runs are not reproducible from the bundle and omits a whole unbundled component: the author's project layer (`PrincipalSupply`, `PrincipalDirect`, `PrincipalCounts`, `PrincipalLog`, …), which all three bundled live-cut sources import.

All four are fixed by editing text; M2 can alternatively be fixed by regenerating one summary JSON. No Lean, checker or DAG computation has to be redone. With M1–M4 fixed the candidate is at the ACCEPT WITH MINOR REVISIONS level.

---

## 2. Scope, method and limits

**What I did.** I recomputed from the files every figure named in the mission checklist: line counts, file counts, JSON strictness, digests, the three-stage arithmetic, landmark sets, percentages, the C2 and C3 numbers, manifest/commit/archive/zip parity, the abstract length and its synchronisation with the TeX source, and the LaTeX log. I read `PrincipalThmBcOne.lean` and both entry files in full, compared `main.tex` word by word against the `main.tex` inside `zenodo_release_v1.0.0.zip`, and compared the whole `v1.1.0` tree against that zip by hash. Whether that zip is what was deposited on Zenodo I could not check. No sub-agents were used; every check was run by me.

**What I did not do, and what cannot be established from the bundle.**

- I ran no proof checker. Everything about checker outcomes rests on the archived receipts.
- I used no network access this round. The existence and content of the Zenodo records `10.5281/zenodo.24555199` and `…24555198` were not checked, and no upstream-archive fact was re-verified.
- Alpöge's archive, the author's project layer, the 897 recompiled objects, the patch diffs, `dag_cache.npz`, the producer runners, the full C2 reports and the C2 scanner are not in the bundle. Every statement about them is unverified by me.
- My reading of `PrincipalThmBcOne.lean` is static. I can say what the file states and that its digest equals the one in the Stage-3 receipt; I cannot say that it compiles.
- Chronology statements use file modification times, which are weak evidence.
- The PDF Info dictionary was not re-read (it sits in compressed object streams); the `pdftitle`/`pdfauthor` source lines are unchanged from `v1.0.0`.

---

## 3. Verification tables

### 3.1 Packaging and integrity

| Check | Result |
|---|---|
| `SHA256SUMS.txt` | 11,627 B, 105 entries, LF, sorted, no duplicates; SHA-256 `06d37c97ea0f1fb0…cd247d` |
| Tracked files | **106** = 105 manifest entries + `SHA256SUMS.txt`; `set(manifest) == set(git ls-files) − {SHA256SUMS.txt}` |
| Working tree vs manifest | 105/105 digests match; no untracked or ignored file |
| Committed blobs (`ls-tree -r HEAD` + `cat-file blob`) vs manifest | 105/105 |
| `git archive --format=tar HEAD` vs manifest | 105/105; identical under `-c core.autocrlf=true` and `=false`; all 106 members byte-identical to the working tree |
| `zenodo_release_v1.1.0.zip` | 1,110,383 B, SHA-256 `68296da43335615c…bba115784`; 106 members under the single prefix `alpoge-rh-five-checker-lean4-v1.1.0/`; `testzip()` clean; 105/105 vs manifest; all 106 byte-identical to the working tree |
| Git state | one root commit `8cb7d1120993f203456cd5a6cd86312cfac0fde4`, tag `v1.1.0` on it, clean status, 128 loose objects, no remote; `.gitattributes` = `* -text`, `core.autocrlf=false` |
| Census | root 13, `lean/` 34 (33 `.lean` + erratum README), `paper/` 2, `receipts/` 42, `reviews/` 7, `tools/` 8 |
| `FINAL_RELEASE_VERIFICATION.json` | every value I recomputed matches: 33 / 42 / 105 / 106, abstract 1,904, zip size and digest, Hexagon zip (64,117 B, `b7ae7105…`), PDF (415,857 B, `665a7c69…`), `git_head` |
| `hexagon_source.zip` | one member, `main.tex`, byte-identical to `paper/main.tex`; `AI_DISCLOSURE_AND_PROVENANCE.md` identical in both locations |
| Text hygiene | all tracked non-PDF files valid UTF-8; 42 CRLF files, none with mixed line endings; no tabs; no BOM in any JSON |

### 3.2 Lean sources and JSON records

| Check | Result |
|---|---|
| `.lean` files under `lean/` | **33**; **15,420** lines (same by newline count and by `splitlines`) |
| Per group | core 8 / 5,670; companion 6 / 2,396; support 7 / 5,976; archive-linked 9 / 1,291 (six core 972 + three `live_cuts` 319); diagnostics 3 / 87. 5,670 + 2,396 = 8,066 |
| Forbidden tokens (comments and strings stripped) | 0 × `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler` (also 0 × `opaque`, `partial`) in all 33 files. `tools/SliceFrontendV2_OSS.lean`: `unsafe` ×7, `extern` ×1, `opaque` ×1, as the manuscript says |
| JSON under `receipts/` | **42** (five_kernel 12, checker_diagnostics 3, archive_linked 9, structural 8, computational 10); all parse with `NaN`/`Infinity` rejected and duplicate keys rejected; **0** × `sorryAx` |
| 147 targets | 108 from nine `targets` lists + 21 (`GOAL_B_21_TARGETS.json`) + 18 axiom printouts in `GOAL_C2_VERIFICATION.json` (`GeneralizedWindowRH`) = 147 |
| Export total | 14 recorded exports sum to 2,870,657,457 B |
| `CutClosedRH_PFCM.lean` | 14 lines, 439 B, CRLF, pure ASCII; line 6 `theorem closedRH : RiemannHypothesis :=` in `namespace AlpogeLiveCutPFCM`; SHA-256 `2394496b8feaec8e6fe5c72007dfb6816b08547bb0191cb38be03ae74adc90b8` **=** Stage-2 `final_artifacts.CutClosedRH.source_sha256` |
| `CutClosedRH_PFCM_Stick.lean` | 14 lines, 454 B, CRLF, pure ASCII; same declaration in `namespace AlpogeLiveCutPFCMStick`; `213ecf5d4954922c342c19c1ba31a6a6cd3afe18f4c92a1351a7fa9833d8730f` **=** Stage-3 `final_artifacts.CutClosedRH.source_sha256` |
| `PrincipalThmBcOne.lean` | 291 lines, 15,948 B, CRLF; no control or format characters, only standard Lean symbols; `98e05e86a5b20a7265cea77e7220e5aadad7b51be3291dbb97e85b13f2bbf331` **=** Stage-3 `final_artifacts.PrincipalThmBcOne.source_sha256` |
| `source_sha256` fields across all receipts | 32 fields; 21 equal the digest of a bundled file; 11 refer to unbundled files (R3-m9) |

**What `closedRH` is.** Both entry files prove `closedRH` by the term `AlpogeSimplified.Architecture.riemannHypothesis_of_simplified_alpoge PrincipalSupply.hSup`. The bundled `lean/support/AlpogeSimplified/ArchitectureSimplified.lean:124–126` types that function as `ZetaAutomorphicArakelovSupply → RiemannHypothesis`, and no bundled file defines another `RiemannHypothesis`, so the declared type is Mathlib's proposition provided the live build used the bundled support module. No receipt records a digest for that module (R3-m9). The audit JSONs list the names, `accepted: true` and the axioms; they do not print the type, as the manuscript says.

### 3.3 Three-stage live cuts: counts read from the audit JSONs

| Quantity (JSON field) | Stage 1 | Stage 2 | Stage 3 | In manuscript | Status |
|---|---|---|---|---|---|
| `archive_and_project_constants` (both roots) | 1,263,979 | 1,260,117 | 1,259,895 | Table `tab:live-cut-progression` | match |
| `archive_and_project_modules` (both roots) | 146,187 | 145,643 | 145,601 | same | match |
| `total_reachable_constants`, root `hSup` | 1,477,330 | 1,473,424 | 1,473,199 | same | match |
| `total_reachable_constants`, root `closedRH` | 1,477,360 | 1,473,454 | 1,473,229 | same | match |
| `total_reachable_modules` (`hSup` / `closedRH`) | 151,600 / 151,602 | 151,056 / 151,058 | 151,014 / 151,016 | not quoted | — |
| `non_std_mathlib_constants` (`hSup`) | 1,264,293 | 1,260,431 | 1,260,209 | not quoted | — |
| Landmarks absent / checked | 3 / 21 | 21 / 21 | 27 / 27 | `:80`, `:1267–1269`, table | match |
| `kernel_addDeclCore` | both `accepted: true` | both | both | `:1267–1269` | match |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` | same | same | `:1267–1269`, caption | match |

Landmark sets: the Stage-1 absent set is exactly {`gelfandKazhdanDual_of_multiplicityOne`, `resolutionCharZero`, `principalisationCharZero_closed`}. Stage 1 and Stage 2 use the same 21 keys; 18 flip to absent in Stage 2. Stage 3 keeps those 21 and adds exactly six: `UpperTheory.V.Odd.stickBound`, `UpperTheory.V.Odd.StickBound`, `UpperTheory.V.Odd.thmBcFree_of`, `UpperTheory.V.ThmBc`, `UpperTheory.V.ThmBcFree`, `UpperTheory.V.thmBc_iff`. The landmark maps are identical for both roots at every stage. The denominator change is explained at `:1269` and in the table footnote; "+24" occurs nowhere in any document.

| Delta | arch+proj decls | total decls (`hSup` and `closedRH`) | arch+proj mods | Manuscript | Status |
|---|---|---|---|---|---|
| Stage 1 → 2 | −3,862 | −3,906 | −544 | `:1268`, table | match |
| Stage 2 → 3 | −222 | −225 | −42 | `:1269`, table | match |
| Stage 1 → 3 | −4,084 | −4,131 | −586 | `:1269`, table | match |

| Other figure | Recomputed | Manuscript | Status |
|---|---|---|---|
| 4,084 / 1,264,848 | 0.32288 % | 0.323 % (`:1295`) | match |
| 1,264,848 − 1,259,895 | 4,953 = 0.39159 % | 4,953, 0.392 % (`:1295`) | match |
| Stage 2 module split | `pf_modules` 495 + `cm_modules` 402 = `archive_modules_compiled` 897 | `:1268`, footnote † | match |
| `S895` from `exact_import_closures.json` | archive modules: P 7, F 489, overlap 1, \|P∪F\| = 495, CM 400, union 895 | `:1268`, `:1297` | match |
| Stage 2 times | `pf_sec` 0.01, `cm_sec` 28,357.04, `final_sec` 2,743.43, `total_wall_sec` 31,103.44 (sum of parts 31,100.48) | `:1268` | match |
| Stage 3 time and reuse | `stack_wall_sec` 3,896.7, `exit` 0, `reused_archive_modules_from_pfcm` 897, `extra_archive_modules_compiled` 0, four project modules | `:1269` | match |
| Stage 1 slice | `module_count` 7, `slice_sec` 139.43 | `:1267` | match |
| F benchmark | 15 of 489, 104.96 / 107.77 s | `:1268` | match |
| Removed fields | P 14, F 33 in both live receipts | `:1267–1268` | match |
| Stage 3 → Stage 2 pin | `baseline_receipt_sha256` equals the SHA-256 of the bundled Stage-2 receipt | not quoted | holds |
| Embedded audits | `live_kernel_audit` in each live receipt equals the standalone audit JSON | — | holds |

### 3.4 Digests quoted in the manuscript

| File | Computed SHA-256 (first 16 hex) | Quoted at | Status |
|---|---|---|---|
| `CutClosedRH.audit.json` | `78f2045af39d2cde` | `:1267`, `:1581` | match |
| `CutClosedRH_PFCM_hironaka.audit.json` | `f645d4143390634b` | `:1268`, `:1586` | match |
| `LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json` | `4c5af5de8292dcfe` | `:1268`, `:1586` | match |
| `CutClosedRH_PFCM_hironaka_stick.audit.json` | `afe51d5a8480c445` | `:1269`, `:1271`, `:1586` | match |
| `LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json` | `97e8e0ff464bf56b` | `:1269`, `:1586` | match |
| `next_live_cuts_closures.json` | `3939f78f91657b9a` | `:1297`, `:1586` | match |
| `mathlib_extraction_summary.json` | `10a3e07ea04f00e5` | `:1302`, `:1586` | match |
| `CutClosedRH_PFCM.lean` | `2394496b8feaec8e` | `:1268`, `:1582`, `:1586` | match |
| `CutClosedRH_PFCM_Stick.lean` | `213ecf5d4954922c` | `:1269`, `:1586` | match |
| `PrincipalThmBcOne.lean` | `98e05e86a5b20a72` | `:1269`, `:1583`, `:1586` | match |
| `CLAUDE_AUTOPSY_VERIFICATION.json`, `CertificateGrounding.lean` | `c30d43f36cbad53b`, `7efcb348d6879ad5` | `:1580`, `:1579` | match |

I also checked every digest-like hexadecimal string of eight or more characters in `main.tex`: 29 are prefixes of manifest digests; the remaining ones are commit hashes, binary digests or source-artifact digests that occur in bundled text, except the full `nanoda_bin` digest in the bibliography (author-recorded, unchanged from `v1.0.0`).

### 3.5 C3 paragraph (`main.tex:1297`) against `next_live_cuts_closures.json`

| Manuscript | JSON field | Value | Status |
|---|---|---|---|
| `stick` +231 | `cuts.stick.realistic_marginal_on_live_baseline` | 231 | match (R3-m5: the JSON's `graph_sim_marginal` is 220) |
| `litloc+litaut` +14 | `cuts.litloc` 9 + `cuts.litaut` 5 | 14 | match |
| closure 400, inside `S895` | `conservative_closures.lit`: 400, `in_S895` 400, `new_beyond_S895` 0 | — | match |
| `LitAut` exit 0; `TopMainZj` 157,602 imports | `overlay_compile_results`: exit 0; exit 1, `transitive_archive_imports` 157602 | — | match (cause of the failure unrecorded, R3-m5) |
| `unused33` +41, 6/6 overlays, 17,308 | `realistic_marginal` 41; six modules all exit 0; `full_graph_cap_DAG` count 17308 | — | match |
| `fsch` +23, both overlays exit 0, 3,146 | 23; exit 0 twice; 3146 | — | match |
| `newly_reachable = 0` | all five cuts and `stacking` | 0 | match |
| 4,060 | `stacking.all_realistic_total_vanished` | 4060 | number matches; **description wrong (R3-M3)** |
| 23 / 1,887 | `stacking.surface_1887_vanished_all_realistic` | 23 | number matches; **description wrong (R3-M3)** |
| 3,751; −4,006; −4,037; 19 names | `joint_multicut_bfs.json` cases | 3751, 4006, 4037, 19 | match |

### 3.6 §5.5 (`main.tex:1302–1308`) against `mathlib_extraction_summary.json`

| Manuscript | JSON field | Status |
|---|---|---|
| 15,876 lazy nodes; five patterns | `lazy_named_nodes` 15876; `eq_N` 14572 + `congr_simp` 1124 + `eq_def` 62 + `splitter` 114 + `induct` 4 = 15,876 | match |
| 8,249 re-attributed; 23,445 edges | `R1_nodes_reattributed_to_base_module`, `R1_raw_edges_into_reattributed_nodes` | match ("non-private" not recorded, R3-m6) |
| 96 removed; 229 edges | `R2_foreign_sink_artifacts_removed`, `R2_raw_edges_into_removed_nodes` | match ("Mathlib-side" not recorded) |
| 1,264,752 declarations; 14,075,317 edges | `reachable_from_root_after_refinement`; `edges_refined` (= 14,075,546 − 229) | match |
| 17 uncapped; 7 → 0 | `uncapped_rows` 17 of 19; `raw_total_not_covered` 7; `refined_total_not_covered` 0 | match |
| 14 / 70 / 136 / 243; raw 13 / 72 / 138 / 237 | `headline_counts.refined`, `.raw` | match |
| 63 of 4,534 dominator cones | `dominator_cones_le_20_out`, `dominator_cones_ge_200_analysed` | match |
| `TateCohomology` 1,165 / 50; `CrystallinePeriods` 770 / 14; `ResolutionOfSingularities.Foundations` 461 / 20; `SemiabelianSchemes` 432 / 16 | entries 0, 1, 4, 5 of the 14 | match |
| Hironaka 10,308 / 8,731 / 499 / 1 / 4 / 806 B / 0.9996 | `hironaka_highlight`: 10308, `n_main` 8731, 499, `n_out` 1, `closure` 4, 806, `score_closure` 0.999612 | match |
| sole dependency `…SaturationByPowers.saturationByPowers` | `sole_external_decl.name` | match |
| raw DAG had a second dependency | `raw.n_out` 2, `closure` 5 | match (its nature is not recorded) |
| report digests `ebbb9aac4ddd6503`, `c54aeef4232db594`; "25 MB" | `source_artifact_sha256`; `description` | match |
| **"zero regex `sorry`/`axiom`" (14 subgraphs)** | `"sorry": null, "axiom": null` in all 14 entries | **not supported (R3-M2)** |
| **"0 regex `sorry`/`axiom`" (Hironaka)** | no such field | **not recorded (R3-M2)** |

### 3.7 Manuscript, PDF, abstract, regression, privacy

| Check | Result |
|---|---|
| `main.tex` | pure ASCII, LF, no tabs, no trailing whitespace; 36 labels, none duplicated, no undefined reference; 26 bibliography entries, all cited |
| First person | 0 hits for we/our/us/my/me/I as words (the one capital `I` is "I. Z. Ruzsa") |
| `main.log` | 0 `Overfull`, 0 `LaTeX Warning`, 0 undefined, 39 pages; 36 `Underfull \hbox` (5 at badness 10000); log is newer than the source |
| PDF | 39 pages; contains the `v1.1.0` text (897, 27/27, 4,084, 1,264,752, both DOIs); no `??` |
| Plain-text abstract | **1,904** characters (1,907 UTF-8 bytes, 258 words), strictly below 1,920; token-identical to the TeX abstract except notation and one difference (R3-m11) |
| Regression against `zenodo_release_v1.0.0.zip` | 89 files byte-identical (30 Lean files, 36 receipts, 8 tools, 7 review files, 8 root files); 8 changed (`main.tex`, `main.pdf`, `README.md`, `.zenodo.json`, `CITATION.cff`, `AI_DISCLOSURE…md`, erratum README, manifest); 9 added (3 Lean, 6 receipts); none removed |
| Sections 2–4 | `main.tex` differs from `v1.0.0` in 25 hunks; none lies between line 141 and line 1167 |
| Workstation user name (the string named in the mission checklist) | 53 occurrences in 7 files, all of them JSON receipts covered by erratum README §8 (five under `receipts/archive_linked/`, `GOAL_B_DUAL_LAYER_VERIFICATION.json`, `next_live_cuts_closures.json`); none in the PDF, the TeX, any `.md`, `.lean`, `.py`, or the Hexagon files (new path strings: R3-m13). This report does not spell the name out, so that it can be archived verbatim |
| Keywords | the same nine in `main.tex`, `.zenodo.json`, `CITATION.cff` and the Hexagon file |

### 3.8 Cross-document consistency of the `v1.1.0` facts

| Fact | `main.tex` | `README.md` | `.zenodo.json` | `AI_DISCLOSURE` | Hexagon file | Consistent? |
|---|---|---|---|---|---|---|
| Version, DOIs | `:1389` | `:3`, `:9` | `version` | `:6` | `:40` | yes |
| 33 Lean files, 15,420 / 1,291 / 319 lines | yes | yes | 33 | yes | — | yes |
| **42 JSON records** | `:1327`, `:1389` | `:13`, `:38`, `:53` | yes | `:54`, `:66` | **"36"** (`:33`) | **no (R3-M1)** |
| 897 = 495 + 402; `S895` separate | `:1255`, `:1268`, `:1291`, `:1297` | "897 archive mods" | "897-module" | "897 archive modules" | "897-module" | yes; `S895` appears only in `main.tex` and the C3 receipt (R3-m3, R3-m7) |
| 27/27; 21 → 27 explained | yes | yes | yes | yes | yes | yes |
| −4,084 labelled archive-and-project | body: yes; abstract and Table 1: "live decls" | Stage 3 labelled; Stage 2 "−3,862 live decls" | labelled | labelled | "live decls" | never called archive-only; partly unlabelled (R3-m10) |
| Cache-reuse caveat, no per-object SHA manifest | `:1271` | `:39` | — | `:65` | — | yes |
| `≥ 25/27` validator vs observed 27/27 | `:1271` | — | — | — | — | consistent with erratum README `:42`; in no receipt (R3-m5) |
| **Claude authorship of the three new components** | `:1360` | summary only | summary only | `:22` | **absent** (`:33`) | **no (R3-M1)** |
| Six reviews, none of `v1.1.0` | `:1363–1384` | `:54` | — | `:26–35` | `:33` | consistent, but incomplete (R3-m12) |

---

## 4. Major findings

### R3-M1. The Hexagon AI-disclosure field was not updated for `v1.1.0` **[COI]**

*Where.* `hexagon_submission/HEXAGON_SUBMISSION_METADATA.md:33` (Section 5, "AI Disclosure Field (Copy-Paste for Hexagon)").

*Issue.* The abstract (`:22`) and the DOI line (`:40`) of the same file were updated; the disclosure field was not. It is the text that will be shown on the Hexagon page.

1. It ends "Full provenance, **36 JSON receipts**, and audit trails are attached …". The release has 42 (§3.2). This is the only number in the six checked documents that disagrees with the bundle.
2. Its list of Claude Code contributions stops at "… `PrincipalizationCertRepro`, Round 1a review, and deep max-effort verification audits R2a and R2b …". It does not name `PrincipalThmBcOne.lean`, `next_live_cuts_closures.json` or the Mathlib extraction scan. `main.tex:1360` and `AI_DISCLOSURE_AND_PROVENANCE.md:22` do. The public disclosure would therefore omit exactly the authorship that creates the conflict of interest in this round.
3. The Gemini clause has no Stage 1–3 live-cut runs and says "integration of v3/v4 patches"; the Codex clause has no "consistency auditing of the Stage 2–3 live-cut receipts and runners" (compare `main.tex:1357–1358`).
4. It says all items "are addressed in final v5" and knows no review after R2c.

`finalize_release.py` checks the abstract length in this file (`:129–133`) but nothing else in it, which is how the stale count passed.

*Fix.* In `:33`: change "36 JSON receipts" to "42 JSON receipts"; insert after "`PrincipalizationCertRepro`," the words "the Stage-3 Stickelberger principal-character bypass (`PrincipalThmBcOne.lean`), the post-PFCM closure autopsy (`next_live_cuts_closures.json`), the refined-DAG Mathlib extraction modularity scan,"; add "Stage 1–3 live-cut runs" to the Gemini clause and write "v3/v4/v1.1.0 patches"; add the Stage 2–3 consistency audit to the Codex clause; replace "final v5" by "final v5 (released as v1.0.0)" and add one sentence on Round 3. Add an assertion to `finalize_release.py` that the receipt count named in this field equals `len(receipt_files)`.

### R3-M2. "Zero regex `sorry`/`axiom` tokens" is not supported by the bundled summary **[COI]**

*Where.* `main.tex:1306` ("zero regex `sorry`/`axiom` tokens across their source files"), `main.tex:1307` ("0 regex `sorry`/`axiom`"); `receipts/structural/mathlib_extraction_summary.json:175–176` and every twelfth line pair through `:331–332`; `:140–164`.

*Issue.* All 14 entries of `zero_external_archive_dep_subgraphs_refined_14` carry `"sorry": null, "axiom": null`. Elsewhere the same file writes zero as `0` (`"n_out": 0`, `"closure": 0`), so `null` means that no value was extracted. `hironaka_highlight` and `rule_a_shortlist_25[0]` have no `sorry` or `axiom` key at all. The two statements are therefore recorded nowhere in the bundle, and for the 14 subgraphs the cited receipt positively shows that the value is missing. Section 6.2 (`:1384`) says Tier (B) claims rest on the archived JSON records; these two do not. The summary file is dated 26 November 10:50 while its `generated` field says 25 November 16:28, so the gap was most likely introduced when the compact summary was extracted from the full report.

*Fix.* Either (a) re-extract the summary with integer counts for the 14 entries and add `sorry`/`axiom` to `hironaka_highlight.refined`, then update the digest prefix `10a3e07ea04f00e5` at `main.tex:1302` and `:1586`, the manifest, the zip and the commit; or (b) delete both clauses, or write "(per the unbundled full report `ebbb9aac4ddd6503`; not recorded in the bundled summary)".

### R3-M3. The C3 total is attributed to the five new cuts, but it includes the baseline **[COI]**

*Where.* `main.tex:1297`: "… and `fsch` (+23 simulated; …), totaling 4,060 graph-simulated vanished declarations (23/1,887 surface landmarks) across all five cuts combined."

*Issue.* The four marginals listed in the same sentence add up to 231 + 14 + 41 + 23 = 309, which is `stacking.all_realistic_marginal` (`next_live_cuts_closures.json:157`). The figure 4,060 is `all_realistic_total_vanished` (`:158`) = 3,751 + 309, where 3,751 is the `S895` baseline cut P+F+cm+Hironaka (`:9`). Likewise 23 = 19 (`surface_1887_vanished_live_baseline`, `:181`) + 4 (`new_surface_landmarks_removed_by_new_cuts`). As written, the sentence credits the five further cuts with thirteen times their simulated effect. The effect of the four cuts that are still open is 14 + 41 + 23 = 78 declarations (`stacking["unused33+litloc+litaut+fsch"].marginal`), which a reader should be able to see: it is what the remaining work would buy.

*Fix.* Replace the clause by: "…, i.e. +309 simulated declarations for the five cuts combined (+78 for the four not yet live-compiled), giving a stacked DAG-simulated total of 4,060 = 3,751 + 309 with the `S895` baseline included, and 23 = 19 + 4 of the 1,887 surface names."

### R3-M4. The Tier (A*, reported) boundary omits the unbundled project layer and no longer says the runs are not reproducible from the bundle

*Where.* `main.tex:80`, `:1271`, `:1389`; `lean/archive_linked/README.md:42`; `AI_DISCLOSURE_AND_PROVENANCE.md:65`; `README.md:39`, `:81`. The underlying dependence predates `v1.1.0`; the wording regressed in `v1.1.0`.

*Issue.*

1. **A whole component is missing from the list of what is not bundled.** `main.tex:80` and `:1271` list three things: the 897 recompiled archive objects, the archive patch diffs and the 94 GB archive. But the bundled live-cut sources import modules that belong to neither the bundle nor the upstream archive: `CutClosedRH_PFCM.lean:1` and `CutClosedRH_PFCM_Stick.lean:1` import `PrincipalSupply`; `PrincipalThmBcOne.lean:2–3` imports `PrincipalCounts` and `PrincipalLog`. These are the author's own project layer. The evidence in the bundle: the C3 receipt gives the paths of `PrincipalDirect`, `PrincipalVWinIII`, `PrincipalCountWindow` and `PrincipalVWin` under `…\Documents\Codex\2026-11-22\ov\outputs\Alpoge_aritmetika\lean\` while archive modules sit under `…\leanprover-community-rh\src\`; `PrincipalThmBcOne.lean:185` speaks of the "Project layer (PRJ = Alpoge_aritmetika/lean)"; `tools/SliceFrontendV2_OSS.lean:85–92` lists `Principal*`, `Reduction`, `ArchivePrincipal`, `WindowTransport`, … separately from the eight archive prefixes. The root theorem `PrincipalSupply.hSup` lives in this layer. So the three bundled files cannot be compiled even by a reader who has the full upstream archive and all patch diffs.
2. **The explicit non-reproducibility statement was dropped.** `v1.0.0` said the run "is reported from its archived receipts rather than independently reproducible from the release bundle alone", and gave as reason that "its cut diffs and source files are not bundled". That disclosure is what closed finding M5 of review R2a. In `v1.1.0` the word "reproducible" no longer occurs in the remark, and "source files" has become a list of archive items only.
3. **`main.tex:1389` now understates what is needed:** "reproducing the Tier (A*)/(B) archive audits requires a local build of revision `79c751e0`". For the live cuts it also requires the project layer, the patch diffs and the producer build of the frontend.
4. **"Project" is never defined.** The manuscript uses "archive-and-project", "project-layer module", "4 project modules" and "two project consumers" (`:70`, `:1269`, `:1291`) without saying what the project layer is. `:1168` still calls `PrincipalSupply.hSup` a specialization "in revision `79c751e0`", and `:80` says the six core modules were checked "against unmodified read-only `.olean` objects of revision `79c751e0`" although `CertificateGrounding.lean:2–5` imports `PrincipalSurface`, `PrincipalDirect`, `PrincipalSupply` and `ArchivePrincipal`. I did not raise this in Rounds 1 and 2; that omission is mine.
5. **`PrincipalDirect` was edited for Stage 3, not only recompiled.** Its `source_sha256` is `1b39bda82ebb6dc5…` in the Stage-2 receipt and `ef83bc1d8fb51a4e…` in the Stage-3 receipt; `PrincipalSupply` keeps `a04b78f1978285d6…`. The text (`:1269`) speaks of "recompiling only 4 project modules".

*Fix.* (a) Define the project layer once at `:70`: the author's `Principal*` modules in which `PrincipalSupply.hSup` is derived from the archive; not part of revision `79c751e0`; not bundled. (b) At `:80`, `:1271`, erratum README `:42` and `AI_DISCLOSURE:65` extend the list: "… and the author's project layer (`PrincipalSupply`, `PrincipalDirect` [edited for each stage; source digests `1b39bda8…` and `ef83bc1d…` are in the receipts], `PrincipalCounts`, `PrincipalLog`, …) are not bundled; the runs are reported from their receipts and are not reproducible from the release bundle, nor from the bundle together with the public archive." (c) At `:1389` add the project layer, the patch diffs and the frontend build to what a reproduction needs. (d) At `:1168` write "built on revision `79c751e0`". Bundling the project layer would be the real cure and would let a reader at least read the proof of `hSup`.

---

## 5. Minor findings

**R3-m1. Stage 2: the receipted run did not compile 897 archive modules.**
*Where.* `main.tex:1268` ("this run … live-compiling exactly 897 archive modules … reusing cached P|F objects at `pf_sec` = 0.01 s"); `LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json:4`, `:8–10`.
*Issue.* With `pf_sec = 0.01` the receipted invocation compiled the 402 cm modules and three project modules; the 495 P|F objects were already present. No bundled receipt covers their compilation: `slice_frontend_receipt_P.json` (7 modules) and `…F_bench15.json` (15 of 489) wrote to other output directories (`ol_flat`, `ol_F_bench`), not to `cut_PFCM_hironaka\ol`. So 495 of the 897 are evidenced by a count field only, and `total_wall_sec` is not the cost of an 897-module build. The reuse itself is disclosed; what is missing is that the reused objects have no receipt. The outcome (15 dead F-landmarks absent) does corroborate that cut objects were loaded.
*Fix.* "the Stage-2 build comprises 897 recompiled archive modules; the receipted invocation compiled the 402 cm modules (28,357 s) and reused 495 P|F objects from an earlier invocation for which no receipt is bundled."

**R3-m2. Table `tab:live-cut-progression`: first column and caption.**
*Where.* `main.tex:1282–1288`, `:1291`.
*Issue.* (a) Column "Arch. mods" reads 7, 897, 0. The delta rows read +890, 0, +890. A value 0 for Stage 3 gives 0 − 897 and 0 − 7, so the deltas treat Stage 3 as 897 (cumulative) while the cell shows 0 (newly compiled). (b) The caption says "every count read directly from" the three audit JSONs. The columns "Arch. mods" and "Proj. mods" are not in those files: 7 comes from `slice_frontend_receipt_P.json`, 897 and the Stage-2/3 project lists from the two live receipts, and the Stage-1 "3" from the unarchived producer log.
*Fix.* Write the Stage-3 cell as "897 (0 new)"; name the additional sources in the caption.

**R3-m3. Two different sets of size 402; bridge names in no receipt.**
*Where.* `main.tex:1255`, `:1268`.
*Issue.* The sentence at `:1255` cites `exact_import_closures.json`, whose `LitAut (CM/RankN)` closure has 402 modules = 400 archive modules + `PrincipalDirect` + `PrincipalSupply` (I checked the list). The live `cm_modules = 402` is, per the manuscript, 400 + two non-DAG archive bridges. `v1.0.0` wrote "closure 402 modules", which matched the receipt; `v1.1.0` rewrote it as "402 archive modules including two non-DAG import bridges", which is the other set. P and F are still given in the receipt's convention (9; "491 …, of which 489 are archive modules"). The names `CarFillE` and `WindowBoundOfLiteratureLevel` and the clause "imported by `TopMainZj`" (`:1268`) occur in no bundled receipt, tool or Lean file, only in the manuscript; the list of the 897 modules is not bundled. The C3 numbers are compatible with the story (`LitAut`: `full_graph` 408 against 402 inside the DAG). The phrase "baseline `S895` of 400 DAG cm modules" is garbled.
*Fix.* `:1255`: "DAG-induced closure 402 modules, of which 400 are archive modules; the live Stage-2 build compiled 402 archive modules, these 400 plus two non-DAG import bridges". `:1268`: "`S895` (495 P|F + 400 DAG cm modules)"; mark the bridge names "(producer log)" or add the module list to the bundle.

**R3-m4. The six new landmarks have no measured "before"; two have no positive control.**
*Where.* `main.tex:1269` ("whose Stage-1 statuses were not measured"), table row "+6 new" (`:1287`), `:1295` ("kernel-verified elimination of 27 … landmarks"); `tools/SliceFrontendV2_OSS.lean:192`.
*Issue.* The six names were audited only at Stage 3; their Stage-2 status was not measured either, so "+6" between Stage 2 and Stage 3 is not a measured difference. The absence test is `visited.contains lm`, so a name that never occurs in the environment is also "absent". For four of the six, other receipts show the names in the uncut graph (`phase1c_global_dead_and_continents.json`; `new_surface_landmarks_removed_by_new_cuts` in the C3 receipt). For `UpperTheory.V.Odd.stickBound` and `UpperTheory.V.Odd.StickBound` no bundled receipt other than the Stage-3 audit (and its copy inside the Stage-3 receipt) records the name, so nothing in the bundle shows either one as present before the cut. I have no reason to think the names are wrong; the bundle just does not show it. Separately, the kernel checks the two theorems; absence is established by the BFS, not by the kernel.
*Fix.* Re-audit the Stage-2 environment with the 27-name list (the tool has an `--audit-only` mode; expected result 21 absent, 6 present) and ship that JSON; or write "whose Stage-1 and Stage-2 statuses were not measured live" and cite the DAG evidence. Replace "kernel-verified elimination" by "elimination confirmed by live reachability audit, with both roots re-checked by the kernel".

**R3-m5. Details of §5.4 that are in no receipt, or are named differently in the receipt.** **[COI for the C3 items]**
*Where.* `main.tex:1271`, `:1282`, `:1295`, `:1297`; erratum README `:42`.
1. The `≥ 25/27` threshold and the "existence and nonzero size" check are properties of an unbundled runner; no receipt has a threshold field. Say "(runner source, not bundled)", and say why a fail-closed check tolerates two present landmarks.
2. "`TopMainZj` hit a Windows file-read ceiling": `next_live_cuts_closures.json:715–719` records `exit: 1`, `errors: 1` and no cause.
3. "+231 graph-simulated" is the JSON's `realistic_marginal`; its `graph_sim_marginal` is 220 (likewise 41 vs 35 and 23 vs 17). Name the quantity.
4. Simulated removals carry a plus sign and live removals a minus sign in one sentence ("+231 … vs. the −222"). Use one convention.
5. The "conservative closure" figures 17,308 and 3,146 are the DAG-capped values (`full_graph_cap_DAG`). Stage 2 itself needed two modules beyond the DAG-capped set, and the JSON's uncapped per-root values are 20,877 and 6,458. Say that the quoted figures can undercount.
6. `:1295`: the 869 declarations between the DAG baseline and Stage 1 are cut effect plus classifier difference; the bundle has no live audit of the uncut root, so the two cannot be separated. One clause would say so.

**R3-m6. §5.5: precision of the scan description.** **[COI]**
*Where.* `main.tex:1302`, `:1304–1308`, `:1389`; `mathlib_extraction_summary.json:165–333`.
1. The 14 subgraphs are not pairwise disjoint: `…QuotientShiftIrreducible.NoetherianQuotientCalc` (525 declarations) lies inside `…QuotientShiftIrreducible` (573). There are 13 non-nested ones, covering 5,343 declarations (0.42 % of the DAG). Two of the 14 are single modules. "De-duplicated" suggests otherwise.
2. "led by" names the entries ranked 1, 2, 5 and 6 by size and skips ranks 3 and 4 (the nested `Formalism` pair). Write "including".
3. "non-private", "Mathlib-side" and "from a Mathlib `.congr_simp` artifact" are not in the summary.
4. Only 10 of the 14 were import-cross-checked (`ObjPol`, `SemilocalAlgebras`, `IsCyclotomicExtensionQI`, `FlagBundles` are not among the 19 rows). For 9 of those 10 the files import archive modules outside the subgraph (1 to 17 direct imports; the recorded examples are same-directory siblings outside the cone), so "zero dependency" holds for declarations, not for import headers.
5. The scanner `mathlib_extraction_scanner.py`, both full reports, `MATHLIB_EXTRACTION_SCAN.md` and the script that produced the compact summary are not bundled. The list at `:1389` of receipts "without bundled generator scripts" omits `mathlib_extraction_summary.json`, `next_live_cuts_closures.json` and both live receipts.

**R3-m7. The C3 receipt labels its DAG projection as the live run.** **[COI]**
*Where.* `next_live_cuts_closures.json:7–15`, and eight `closure_list_file` keys (`:15` … `:385`); erratum README `:36–37`.
*Issue.* `meta.live_baseline` reads `"cut": "P+F+cm+hironaka12 (live-PFCM-hironaka)"`, `"vanished": 3751`, `"archive_modules_compiled": 895`. The measured Stage-2 run compiled 897 and removed 3,862 archive-and-project declarations relative to Stage 1. The file was generated on 25 November 16:33, before that run. The manuscript handles this correctly ("historical DAG-derived … comparison baseline"), but a reader of the receipt finds two bundled files that give different values for the same key name. The eight `closure_list_file` values point to `.txt` files that are not bundled.
*Fix.* Add an item to the erratum README: in this receipt, `live_baseline` and every `…_on_live_baseline` key denote the pre-run DAG projection `S895`, superseded by the Stage-2 receipt; the closure list files are not shipped.

**R3-m8. `PrincipalThmBcOne.lean`: one docstring erratum is missing, and "re-points" needs a qualifier.** **[COI]**
*Where.* `PrincipalThmBcOne.lean:185`, `:196`, `:284`; `main.tex:1269`; erratum README `:39–42`.
*Issue.* Erratum item 9 is accurate about line 15 and about the imports on lines 1–4 (lines 1 and 4 archive, lines 2–3 project layer). It does not cover line 185: "the three consumers re-pointed". The file contains two (`UpperTheory.V.principal_vwin_no_caseIII_at`, `PrincipalSelmer.window_of_principal_counts_at`). According to the C3 receipt the third consumer is the private `AlpogePrincipalDirect.principal_host_bound`, which is in the unbundled `PrincipalDirect.lean`. The file does not re-point anything: it restates the two theorems under new names with the weaker hypothesis `C3Check.ThmBcAt`; the switch of the call site happens in the edited `PrincipalDirect.lean` (R3-M4, point 5). Also, `M : AbF` ranges over the archive's `AbF` data, of which `AbF.ofChar PChar.one` is one; "all abelian characters" is loose.
*What I checked in the file.* `C3Check.deg_ofChar_one : (AbF.ofChar Formalism.HC.PChar.one).deg = 1` (`:32`); `thmBcFreeAt_of` takes `M.deg = 1` and derives that no odd prime divides `finrank ℚ E`, so the filtered sum is empty (`:101–106`, `:151–154`); `thmBcAtOne_of_psiBound` (`:177–181`) uses `deg_ofChar_one`, `UpperTheory.V.Odd.deg` and `primeBound_of`, and no `stickBound`; `ThmBc.toAt` (`:163`) shows the new hypothesis is implied by the old one. No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `set_option`. This matches §5.4 apart from the points above.
*Fix.* Add line 185 to erratum item 9. In `:1269` write "restates the two project consumers … under the weaker hypothesis; the remaining consumer, the private `principal_host_bound`, is switched in the unbundled `PrincipalDirect.lean`" and "all `M : AbF`".

**R3-m9. Erratum README, line 3, claims more than holds; the module that turns `hSup` into RH has no recorded digest.**
*Where.* `lean/archive_linked/README.md:3`.
*Issue.* "every `source_sha256` digest in the verification receipts reproduces cleanly": 21 of the 32 `source_sha256` fields equal the digest of a bundled file. Eleven do not: seven patched archive modules in `slice_frontend_receipt_P.json` (already so in `v1.0.0`) and four new ones (`PrincipalDirect` twice, `PrincipalSupply` twice). "All `.lean` source files under `lean/` … recorded in `receipts/`": no receipt contains the digest of any of the seven support modules. That includes `AlpogeSimplified/ArchitectureSimplified.lean`, which supplies `riemannHypothesis_of_simplified_alpoge` for both `closedRH` entry files; the live receipts pin the entry file, `PrincipalDirect`, `PrincipalSupply` and `PrincipalThmBcOne`, not this module. The link between `closedRH` and the bundled support source is by module name only.
*Fix.* "every `source_sha256` digest that refers to a bundled file"; list the eleven exceptions; say that the support modules are pinned by `SHA256SUMS.txt` only. On the next live run, record `source_sha256` for the five `AlpogeSimplified` modules.

**R3-m10. "live decls" and "897-module build" are unlabelled shorthand.**
*Where.* `main.tex:60`, `:139`; Hexagon file `:22`; `README.md:28`; `.zenodo.json:6`.
*Issue.* No document calls an `archive_and_project_*` count archive-only. But the abstract, Table 1 and the Hexagon abstract say "−4,084 live decls" and `README.md:28` says "−3,862 live decls" without saying which of the two measured quantities is meant (total reachable: −4,131 and −3,906). "Reaching an 897-module … build" can be read as a build of 897 modules; the cone has 151,014.
*Fix.* Write "−4,084 arch+proj decls" and "897 recompiled archive modules". The plain-text abstract has 15 characters of headroom below 1,920, so a few characters must be saved elsewhere, for example by dropping "tracked".

**R3-m11. One notational difference between the TeX abstract and the plain-text abstract.**
`main.tex:60` has "P+F+cm+Hironaka+Stickelberger"; the Hexagon file `:22` and `.zenodo.json:6` have "PF+CM+Hironaka+Stickelberger". Unify. All other differences are rendering (`\pi\sum 1/\lambda_j` against `pi * sum(1/lambda_j)`).

**R3-m12. The review log does not say that none of the six reviews covers the `v1.1.0` additions.**
*Where.* `main.tex:1358`, `:1363`, `:1372–1377`, `:1384`; `AI_DISCLOSURE_AND_PROVENANCE.md:20`, `:26–35`; `reviews/README.md:3`.
*Issue.* The last archived review is dated 09:33; the Stage-3 receipt 10:11; the `v1.1.0` text 11:00. A reader of Table `tab:review-history` sees two ACCEPT verdicts and no hint that §5.4 (Stages 2–3), §5.5, the new table and the C3 paragraph were not reviewed. The "consistency auditing of the Stage 2–3 live-cut receipts and runners" credited to Codex has no archived report. The internal label "final v5" (`main.tex:1377`, `AI_DISCLOSURE:28`, `:35`) stands next to release `v1.1.0` without explanation.
*Fix.* Add rows R3a and R3b with verdicts and counts; add one sentence that R1a–R2c predate the `v1.1.0` additions; archive the Codex audit or call it unarchived; write "v5 (= release v1.0.0)". Archiving this report changes the counts everywhere (six reviews, 106 tracked files, 105 manifest entries); `finalize_release.py:383` already derives the expected total from the number of review files.

**R3-m13. The C3 receipt publishes local directory names that were not in `v1.0.0`.**
`next_live_cuts_closures.json` contains 17 absolute paths. Two directory names do not occur anywhere in `zenodo_release_v1.0.0.zip`: `…\scratch\alpoge_riemann_trading_20261121\downloaded_proof\…` (13 times) and `<user profile>\Documents\Codex\2026-11-22\ov\outputs\Alpoge_aritmetika\lean\…` (4 times). Erratum README §8 covers the file generically, so the "no leak outside §8" check passes. Confirm that publishing these names is intended; a DOI is permanent. The only alternative is to redact and re-hash this one receipt. This report quotes both directory names (here and in R3-M4), so it needs the same redaction if it is archived under `reviews/`.

**R3-m14. The release repository has no `v1.0.0` ancestor and is not published.**
`git log --all` shows a single root commit (`8cb7d11`, "commit (initial)") carrying tag `v1.1.0`. The published `v1.0.0` is neither an ancestor nor a tag, although every document says `v1.1.0` "extends" it. No document gives a repository URL, so "verified against `git archive HEAD`" (`main.tex:1389`, `README.md:55`) refers to a repository readers cannot reach; what they can verify is the manifest inside the zip. If a public repository holding `v1.0.0` exists, pushing this history needs a forced update.
*Fix.* Keep the `v1.0.0` commit as parent of `v1.1.0`, or say that each release is a squashed root commit; give the repository URL or drop the `git archive` clause from reader-facing text.

---

## 6. Mission checklist: outcome per item

| # | Item | Outcome |
|---|---|---|
| 1 | Counts, deltas (−3,862, −3,906, −544, −222, −225, −42, −4,084, −4,131, −586), 0.323 %, 0.392 %, landmark sets (3/21, 21/21, 27/27, the six new names), wall-clock times, digest prefixes | **All reproduce** (§3.3, §3.4) |
| 1 | Any number in `main.tex`, `README.md`, `.zenodo.json`, `CITATION.cff`, `AI_DISCLOSURE…md`, Hexagon file that disagrees with the JSONs or the manifest | **One**: "36 JSON receipts" in the Hexagon file (R3-M1). A sweep of every numeric token in the five metadata files, the erratum README and the reviews README found no other |
| 2 | `S895` vs 897 | Distinguished in `main.tex`; never conflated in the metadata. Two soft spots: R3-m3 (two sets of size 402), R3-m7 (receipt label) |
| 2 | `archive_and_project_*` never called archive-only | Holds; partly unlabelled (R3-m10) |
| 2 | 21 → 27 explained, no "+24" | Holds (R3-m4 on what "+6" measures) |
| 2 | Cache-reuse caveats and Tier (A*, reported) boundary accurate and uncontradicted | Caveats present and consistent across documents. Boundary incomplete (**R3-M4**); Stage-2 wording (R3-m1); threshold unrecorded (R3-m5) |
| 2 | Erratum README item 9 vs `PrincipalThmBcOne.lean` (line 15, lines 1–4) | Accurate; line 185 missing (R3-m8) |
| 2 | `closedRH : RiemannHypothesis` in both entry files, exact `source_sha256`; issues in `PrincipalThmBcOne.lean` | Declarations and digests confirmed; no `sorry`; description matches apart from R3-m8; support module unpinned (R3-m9) |
| 3 | Every §5.5 number vs the summary JSON | All numbers match (§3.6). Not recorded: the two `sorry`/`axiom` statements (**R3-M2**) and three qualifiers (R3-m6) |
| 3 | Every C3 number vs the C3 JSON | All numbers match (§3.5). 4,060 and 23/1,887 misdescribed (**R3-M3**); failure cause unrecorded (R3-m5) |
| 4 | 33 files / 15,420 lines; 42 strict JSON, 0 `sorryAx`; 106 tracked; archive / zip / manifest parity | **All hold** (§3.1, §3.2) |
| 4 | Workstation user name outside the receipts documented in erratum §8 | **0** (new path strings inside them: R3-m13) |
| 4 | Abstract < 1,920 and synchronised | 1,904; one notational difference (R3-m11) |
| 4 | 0 Overfull, 0 LaTeX warnings, 0 first person | **Hold** |
| 4 | No regression in Sections 2–4 or in `v1.0.0` verification items | **None**: text byte-identical; 89 files byte-identical to `zenodo_release_v1.0.0.zip` |

---

## 7. Observations not counted as findings

1. **Chronology is internally consistent.** `CutClosedRH_PFCM.lean` is dated 08:20:38 and the Stage-2 receipt 09:06:22, a gap of 2,744 s against `final_sec` 2,743.43. The Stage-3 receipt (10:11:38) minus `stack_wall_sec` gives a start at about 09:06:41, 19 s after the Stage-2 receipt, and Stage 3 embeds that receipt's digest. Nothing in the timestamps contradicts the reported sequence.
2. **Simulation against measurement.** From `joint_multicut_bfs.json` the DAG simulation attributes 3,680 declarations to F + cm (3,751 minus 11 for P and 60 for the two Hironaka leaves). The live Stage 1 → 2 difference is 3,862, that is 182 more. The manuscript quotes both families of numbers but never sets them side by side. One sentence would help; the lazy-lemma effect described in §5.5 is a plausible cause.
3. **Object sizes.** `PrincipalSupply` has the same `source_sha256` in Stages 2 and 3, yet its `.olean` is 20,160 B and then 24,792 B; the two entry files differ only in the namespace name, yet their `.olean`s are 6,352 B and 10,384 B. A changed import closure can explain this. If the two stages were compiled by different builds of the frontend, the manuscript should say so; at present it says only "an earlier build than the cleaned" source.
4. **Cone of `closedRH` against cone of `hSup`.** At every stage `closedRH` adds exactly 30 constants and 2 modules. A static count over the bundled `AlpogeSimplified` sources gives roughly 30 to 40 project-level declarations between the two, so the figure is plausible but tight. It cannot be settled from the bundle; the digests asked for in R3-m9 would settle it.
5. **`.zenodo.json`** has no relation to the `v1.0.0` record. Zenodo adds it when a new version is created through its interface, so this matters only for a fresh upload.

---

## 8. Patch list, in order

1. **R3-M1** — Hexagon file `:33`: 42 receipts; add the three Claude-authored components, the Stage 1–3 runs, the Codex audit; mention Round 3.
2. **R3-M4** — define the project layer; add it to the "not bundled" lists (`main.tex:80`, `:1271`; erratum README `:42`; `AI_DISCLOSURE:65`); restore the sentence that the runs are not reproducible from the bundle; correct `:1389` and `:1168`.
3. **R3-M3** — `main.tex:1297`: +309 for the five cuts (+78 for the four open ones); 4,060 = 3,751 + 309; 23 = 19 + 4.
4. **R3-M2** — regenerate the summary with real counts, or remove the two `sorry`/`axiom` clauses (`main.tex:1306`, `:1307`).
5. **R3-m1, m2, m3** — Stage-2 wording, table cell and caption, the two 402s.
6. **R3-m4, m5** — positive control for the six landmarks; mark the unrecorded details.
7. **R3-m6, m7, m8, m9** — §5.5 wording; three erratum items (C3 labels, line 185, line 3).
8. **R3-m10, m11** — labels in the abstract; one notation.
9. **R3-m12** — review table: rows R3a and R3b, one sentence on coverage.
10. **R3-m13, m14** — decide on the path strings and on the git lineage before the DOI is minted.

After any edit to a tracked file, run `finalize_release.py` last; its parity checks re-establish everything in §3.1. Edits to the Hexagon file are outside the manifest and need a manual re-read.
