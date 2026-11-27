# Round 4a Referee Report — Paper #2 v2.0.0 (tag `8926a8b`, ZIP `38ef2950…`)

## COI disclosure
I am a Claude model, so I have a conflict of interest on ClaudeAutopsy, KLevelChainIIArcs, CertificateGroundingFamP, PrincipalizationCertRepro, PrincipalThmBcOne, `mathlib_extraction_scanner.py` and `next_live_cuts_closures.json`. For those I checked only hashes, counts and text-versus-source agreement, not mathematical merit; E1, M1(e–g) and M8 touch them and need independent R4b confirmation.

Method: read-only throughout, and no Lean, Lake or leanchecker was run. I ran `--verify-bundle` and the scanner's `--help`; `git status` is still clean. I also read the local upstream checkout (HEAD = `79c751e0…`), the live-cut build directory and the Stage 1 producer log, all outside the repository. The 0-byte `WIKI/REFEREE_AUDIT_CLAUDE_FABLE_R4.md` was left untouched.

## Overall verdict: REVISE (tooling and text only) — E 1 / M 8 / m 14
No mathematical error and no wrong table entry was found. The audit-first restructuring largely resolves the "kočkopes" criticism: findings, anatomy, live cuts and extraction now lead. The paper was not split, and the two case studies are still about 40% of the body. No theorem statement was weakened and the shortened Tier (C) proofs still close, but one bundled tool is broken, several reproducibility claims overstate, and a number of v1.1.0 qualifiers were lost (M6). Every fix changes hashed files, so `SHA256SUMS.txt`, both ZIPs and the tag must be regenerated.

**Verified with no discrepancy:**
- **Counts:** 65 files / 19,547 lines per group; 0 forbidden tokens in `lean/`; 0 <WORKSTATION_USER> paths in `lean/`, `tools/`, `patches/` and the new TSVs.
- **Patches:** 124 lines, 5 files, +2/−50 (Stage 1: 2 files, +1/−15); both apply cleanly to real upstream.
- **TSV:** 897 rows, 5 modified, `upstream_sha256` correct for 897/897; no upstream file is redistributed.
- **`.olean` manifests:** 900 + 4 rows match the on-disk build objects (size and SHA) and the receipts.
- **Sources:** 25/32 `source_sha256` match directly; all 8 cut sources equal the build sources; project-layer imports are complete (0 unresolved).
- **Tables:** all 15 (the paper has 15, not 11) match receipts, including the 27-landmark matrix, extraction shortlist, ledger and export total 2,870,657,457.
- **Packaging:** `SHA256SUMS.txt` 148/148; ZIP identical to the tree; Hexagon abstract 1,796 chars and identical to `main.tex`; 0 undefined refs or cites.

Not verifiable offline: Sutherland's 1,468,418, Slijepčević Prop 2.2, Miller–Stanton journal numbering.

## @Rob checklist
The m3–m15 numbering follows the order of the list in the review file.

| Item | Status | Note |
|---|---|---|
| M1 genre split | PARTIAL | Restructured, not split |
| M2 title / 170-word abstract | PARTIAL | 241 words; identifiers gone, jargon remains ("leaves", "landmarks", "zero-commit", "refined-DAG") |
| M3 glossary | PASS | §1.2 |
| M4 clean-machine `--external-check` | FAIL | Still open; disclosed at `main.tex:843` |
| M5 project layer, diffs, types, counts, manifests | PARTIAL | Delivered and verified; see M1, M2, m9; `closedRH` type only via source |
| M6 SHAs/timings to appendix, findings first | PASS | |
| M7 arXiv human statement | PARTIAL | Responsibility stated, but no explicit "human checked text and references"; verdict column removed |
| M8 Kozma–Oravecz, Behrend, Ruzsa | PASS | 9.99 and 2.35 correct |
| m1, m2, m3, m4, m5 | PASS | |
| m6 Stage 1 remainder | PASS | Matches the producer log, which is not bundled |
| m7 27-row matrix, m8 count table, m9 units | PASS | |
| m10 split [1], m11 bibliography | PASS | 27 entries, all cited |
| m12 Slijepčević Prop 2.2 | Not verifiable | Citation unchanged |
| m13 Miller–Stanton numbering | PARTIAL | Still arXiv numbering; "v1, §7" pin dropped |
| m14 Ingham vs. Kaczorowski, m15 K+1 ≥ 4/ε+16 | PASS | |

## Findings

### E — blocker
**E1. The bundled extraction scanner crashes on every invocation.** `tools/live_cuts/mathlib_extraction_scanner.py:43` uses `os.environ` before `import os` at line 56, giving `NameError` even for `--help`. `main.tex:107`, `:135`, `:410` and `README.md:21` cite it as the relocatable basis of the Tier (B) scan.
- Fix: `import os, sys` at line 41.
- Fix: line 44 → `if TRUSTED_SITE and TRUSTED_SITE not in sys.path:` (it currently appends `""`, i.e. the CWD, defeating `-I`).
- Fix: add a `--help` smoke test to `finalize_release.py`, and state that the DAG cache is not bundled.

### M — major
**M1. The "verbatim" Lean excerpts differ from the staged sources.**
- (a) `main.tex:167–174`: `R` stands for both ℝ and the bound `R : ℕ` (`exists (R K : N) (Ct C_bal C_tw : R)`, `Exc.card <= R`), so the displayed type is ill-typed as written.
- (b) `:172` shows `[AddCommGroup H] [Fintype H] [DecidableEq H]`; `ArchitectureSimplified.lean:51` has `(_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)`.
- (c) `:177–180` drops `(K : ℝ)` and `(1 : ℝ) / 2` (source `:57–58`).
- (d) `:164`/`:185`: `closedRH` is in neither file named; it is `AlpogeLiveCut{P,PFCM,PFCMStick}.closedRH` in `live_cuts/CutClosedRH_*.lean:6–7`.
- (e) `:319` shows `rw [hsub.elim x 1]`; `PrincipalThmBcOne.lean:40–41` has `have hx : x = 1 := hsub.elim x 1` then `rw [hx]`. The printed script was never compiled.
- (f) `:323` uses `l != 2`, `not (…)`, `l | …`; in Lean 4 `!=` and `not` are Boolean, and source `:102` is `l ≠ 2 → ¬ l ∣ …`. This block has no ASCII disclaimer.
- (g) `:309` says "17 lines"; the source has 16 (32–42, 102–106) and the excerpt shows 15.
- Fix: typeset the staged text itself (or spell `Real`/`Nat`/`Complex`/`Ne`), replace "have exact types" with "ASCII transliteration", and correct the file attribution and count.

**M2. "Byte-for-byte upon applying the Stage-1 patch" is not exact.** Upstream is LF (`* -text`), while every `cut_source_sha256` is the hash of a CRLF copy. As a result 0 of 897 TSV rows have equal hash columns, including the 892 marked `verbatim`. Of the 7 P-slice digests, 2 equal patch + LF→CRLF and 5 are untouched upstream files + CRLF; none match with LF.
- Affects: `main.tex:390`, `:130`, `:334`; `lean/archive_linked/README.md:3`; `README.md:16`; `.zenodo.json:6`; `AI_DISCLOSURE…md:38`; `patches/live_cuts/README.md:9`.
- Fix: add a `cut_source_lf_sha256` column or document the CRLF convention.
- Fix: reword to "2 via the Stage-1 patch and 5 unmodified, all after LF→CRLF conversion".
- Fix: correct the comment at `run_live_cuts_repro.py:261`.

**M3. `--verify-bundle` checks far less than claimed.** It checks four row counts, 7 Stage 2–3 source hashes and that 27 files exist (`run_live_cuts_repro.py:184–234`). It never opens a patch, never hashes the project layer or Stage 1 sources, and never compares manifests with receipts. The docstring (`:8–11`) advertises `--slice-frontend` and `--archive-oleans`, which do not exist. `--stage 1` skips SHA verification (`:258`), contrary to `patches/live_cuts/README.md:37`.
- Affects: `main.tex:842`, `:393`; `README.md:40`; `lakefile.toml:18`.
- Fix: implement those checks (patch file and line counts, SHA256SUMS for project layer and Stage 1 sources, manifest ↔ receipt ↔ TSV), or reword the claims.

**M4. The replay recipe cannot be executed as documented.** `SliceFrontendV2.lean:319–342` requires `<setup.json> <manifest.tsv>`. The setup JSON (51.8 MB in the original run) is neither bundled nor generated, and `patches/live_cuts/README.md:41` does not mention it. The `ALPOGE_*` environment variables, `--audit-only` mode and original producer runners are also undocumented or absent. `README:35` points to "Sutherland's mirror", whereas upstream `verification/CACHE.md` documents a different `.olean` source.
- Fix: bundle a setup generator and exact invocations, or soften "independently auditable and reproducible" at `main.tex:388` and `:842`.

**M5. The tagged artifact states things that are not yet true.**
- "Round 4 reviews … archived alongside this release" (`main.tex:1139`, `:832`, `:835`; `AI_DISCLOSURE…md:21–22`, `:43`; Hexagon metadata `:33`), but `reviews/` holds only R1a–R3b.
- `main.tex:840` hyperlinks v1.1.0's DOI `10.5281/zenodo.24558569` as the v2.0.0 versioned DOI ("placeholder").
- Fix: add R4a/R4b and update `reviews/README.md:3`, reserve and stamp the Zenodo DOI, then rebuild and re-tag. Do not publish the current ZIP.

**M6. The restructuring dropped v1.1.0 provenance and epistemic qualifiers.** Restore each:
- "Local cache / unarchived producer logs" on 1,484,202, 1,477,692, 1,264,895 and the unbundled 1,887 catalogue (`main.tex:200–205`).
- Same qualifier on 10,569 (`:244`), on 244,592 / 1,020,256 (`:248`), and "verified on the local DAG cache" (`:299`).
- `dag_names.tsv` is not bundled, so the "Uncut" column has no bundled evidence (`:974`, `:1014`). I confirmed 27/27 locally.
- "Unarchived" producer log (`:1114`).
- Remark 2.1 (`:286–287`): "ignores `hLit`", the dummy `PUnit.{2}` family, and "source-plus-subcone reachability, distinct from logical necessity".
- §3.3 (`:395`): no receipt hashes `ArchitectureSimplified.lean` or the other project and support `.olean`s loaded by each stage; the original runners are unbundled.
- Prop 6.4 proof end (`:743`): "This construction concerns general Laplace transforms rather than ζ(s) itself."
- The Stage 2 simulated-versus-live gap (3,680 vs 3,862).

**M7. `lean/archive_linked/README.md` still uses v1.1.0 numbering.**
- `:22` "§4.2" → §6.2.
- `:25` "§2.3" → §5.2.
- `:29` "§5.3 and Remark 5.1" → §2.4 and Remark 2.1 (5.1 is now a Lemma).
- `:34` "§1.1" → §1.3.
- `:37` "unbundled project-layer directory" is stale.

**M8. Apache-2.0 is claimed over upstream text that has no licence.** Upstream's README says it was "published without a license … for verification only". The patches carry about 106 upstream lines, and `PrincipalThmBcOne.lean:44–80` is a self-declared verbatim copy, with `:83–155` an adaptation.
- Affects: `README.md:57`, `AI_DISCLOSURE…md:7`, `CITATION.cff:2`, `.zenodo.json:6`.
- Fix: add a NOTICE carving these excerpts out of the Apache grant.

### m — minor
1. `main.tex:1115`: 28,357.04 + 2,743.43 = 31,100.47, not 31,103.44. Write "within 31,103.44 s total (≈2.96 s overhead)".
2. `main.tex:57` and Hexagon metadata `:22`: "4,084 declarations" needs "relative to Stage 1" (it is 4,953 against the uncut cache).
3. `main.tex:92`, `:813`: only 18 of the 27 project files are in the import closure of `hSup`. Say "18 + 9 auxiliary".
4. `main.tex:392`, `README.md:20`: "complete" manifests cover only the 900 + 4 recompiled objects. Scope the wording.
5. `main.tex:295–298`: `LiteratureCMHypothesis` is not one of the twelve `fat_structures`; v1.1.0 said so.
6. `main.tex:712`: v1.1.0 Theorem 4.1 (`bohr_positive_syndetic`) and its proof became one sentence. Restore it or mark "proof omitted (Lean)".
7. `main.tex:1120`: the colleague review is not in `reviews/`, and "all implemented" overlooks the split, the clean-machine run and the arXiv statement.
8. `.zenodo.json:6`, `AI_DISCLOSURE…md:32`: "+2/−50 lines across 175,181 files" → "across 5 of 175,181 files".
9. `main.tex:200`: the "+15,784 reflects…" explanation compares two different roots and has no receipt. Soften it.
10. `tools/SliceFrontendV2_OSS.lean` sits beside the real frontend with no note; `tools/live_cuts/SliceFrontendV2.lean` is byte-identical to the one used.
11. `main.tex:130`, `:395`: 18 of the 25 direct matches are Tier (A) or diagnostic receipts; `PrincipalDirect_P.lean` and `CutClosedRH_P.lean` have no receipt hash.
12. `main.tex:91`: add "excluding `Challenge.lean`" (`src/` holds 175,182 files).
13. `main.tex:113`, `:578`: give the Miller–Stanton journal theorem number or restore "arXiv v1, §7"; keep the Jaswal PDF digest somewhere, since page references depend on it.
14. `requirements.txt:1–2` and `run_live_cuts_repro.py:19–22`: mention the new tools' dependencies and remove the unused imports.
