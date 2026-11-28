# R6a sign-off report: Release v2.1.0 (revised bundle `491aa3f1…c79630c5`)

## Verdict: MINOR REVISION (text-only, no new execution, no further review round)

The Blocking issue and all Major issues from R5a and R5b are resolved in substance. No Blocking or Major issue remains. Four small factual or wording defects are still in the bundle (N1–N4 below). Because a Zenodo deposit is immutable, fix them, rebuild the PDF, `SHA256SUMS.txt` and zip, then commit and tag.

## Bundle integrity (all recomputed)

- **Zip:** SHA-256 `491aa3f1…c79630c5` matches; 218 file entries; `testzip` clean; no duplicates.
- **Zip against tree:** byte-identical to `github_zenodo_release/` (excluding `.git`).
- **Checksums:** `SHA256SUMS.txt` has 217 lines, all verify; only itself is unlisted.
- **JSON:** 63/63 strict (no BOM, no duplicate keys, no NaN/Infinity).
- **Leaks:** 0 hits for user name, `C:\Users`, `/home/<name>`, IPs, host names or MACs, in the tree and in the PDF bytes.
- **Bundle tools:** `--verify-bundle` gives `BUNDLE_VERIFIED` (217 cross-checks); the redaction check gives `REDACTION_VERIFIED` (7 receipts, 53 paths); both runner dry-runs exit 0.
- **PDF:** 39 pages, no `??`, text matches the shipped `main.tex` (pure ASCII, 0 CR).

## Disposition of R5a and R5b items

### Blocking and Major

| Item | Status | Evidence |
|---|---|---|
| R5a B1 / R5b B1 (elan proxy shim) | CLOSED (code) | Lines 92–119 probe three candidates and require both `con-leche` and `con-ron`. I ran the shipped lines 95–114 in memory against 8 mocked layouts: the shim directory is rejected, each of the three routes can win, and a missing tool exits 1. `bash -n` exits 0; 0 CR, 153 LF. A live Linux run is still absent, disclosed as open item (i). |
| R5b m7 (cache not tied to revision) | CLOSED | Stamp conditions (lines 74, 93, 123) run in memory over 5 states: unstamped or stale caches rebuild, current ones skip. |
| R5a M1 / R5b M1 (528/900, 7/7, cause) | PARTIAL | Recomputed from the TSVs: 469/495, 56/402, 3/3 = 528/900, and 4/4. Reference columns equal the v2.0.0 manifests row for row. Control JSON shows 4/4 standalone runs at `21f0abe8…`, 122,816 B. The 892/892 wording is now "disk presence, existence check only". Residual: N4. |
| R5a M2 (six fixes, not seven) | CLOSED | "Six" in `main.tex`, `README.md`, `.zenodo.json`, `AI_DISCLOSURE`; 0 hits for "seven fixes"; `.zenodo.json` lists exactly six. The C4b route is now in `patches/live_cuts/README.md`. |
| R5b M2 (complete Linux pack) | CLOSED | `01_default_replay/` has 34 files, byte-identical to the handover; its `SHA256SUMS.txt` verifies 33/33; inventory matches `VERIFICATION_REPORT.md`, including `extra_axioms/gen.py`, probes and `.out` files. Phase B has 8 files, both `git apply --check` logs end `rc=0`. |
| R5a M3 (no receipt from shipped runner) | CLOSED | `WIN_V21_RUNNER_RECEIPT.json` has the shipped runner's exact schema: `wall_sec` 1898.14, 24/24 `olean_sha256`, axiom audit PASS 151/151 with 8 axiom-free and `pp_full_names` true, exports 14/14, `drifted_modules` empty. Runner mtime (12:22:35) precedes the implied run start (about 12:29:19). |
| R5a Minor 19 (support digests single-sourced) | CLOSED | I recomputed 24/24 matches between that receipt and the Linux `modules_olean_compare.tsv`; the comparison JSON mirrors both. |
| R5a M4 (receipts without producers) | PARTIAL | Phase labels are defined in §7.4; environment is in the receipts README; 72,823.24 + 1,620.0 + 1,447.81 = 75,891.05 checks out. Residual: N3. |

### R5a Minor items

| # | Status | Evidence |
|---|---|---|
| 1 | CLOSED | `main.tex:870` and Table 10 say `cli_exit` 0, 0, 1, with one expected negative diagnostic. |
| 2 | CLOSED | "Existence check only" (`main.tex:864, 871`). |
| 3 | CLOSED | README no longer says "full independent". |
| 4 | CLOSED | `f645d4143390634b` matches the file; the old prefix is gone. All 64 hex digests in the paper resolve except 6 unbundled binaries/PDF. |
| 5 | CLOSED | `main.tex:1164` and `AI_DISCLOSURE` §1 restrict the claim to producer runs and workstation replays. |
| 6 | CLOSED | See R5b M2. |
| 7 | CLOSED | `lakefile.toml` has `version = "2.1.0"`. |
| 8 | CLOSED | Six items under "six fixes". |
| 9 | CLOSED | `main.tex:881` states that drift still exits 0 by design. |
| 10 | CLOSED | `-u` and `PYTHONUNBUFFERED` in the `.sh`; every non-dry-run `print` has `flush=True`. |
| 11 | CLOSED | Header says "151-target"; `gen.py` is bundled. |
| 12 | CLOSED | Step 5 reports stdout+stderr, asserts 151, records `axiom_free_count`. |
| 13 | CLOSED | Pin described as "not yet run to completion on Linux"; Windows binary as "earlier unrecorded checkout". |
| 14 | CLOSED | "Estimated, not yet timed to completion on Linux". |
| 15 | PARTIAL | See N1. |
| 16 | PARTIAL | Paper §7.3 attributes the v2.1.0 work and acknowledges the collaborator. The `AI_DISCLOSURE` table was not updated: see N2. |
| 17 | CLOSED | Phase B logs bundled. |
| 18 | CLOSED | Row B reads "Indep. Linux; plus Win C pre-step". |
| 20 | CLOSED | Itemised; the 1,620/1,447.81 split is narrative, only the 3,067.81 total is derivable from the receipt. |
| 21 | OPEN (deferred) | HEAD and the only tag are still `v2.0.0` (`ec3c973`), as you planned. |
| 22 | PARTIAL | The `D:\CodexWork` path is now disclosed (`main.tex:1183`). The session UUID in `reviews/R1b` remains: see N6. |
| 23 | CLOSED | 14 reviews, R1a–R5b, in the table, `reviews/README.md` and `AI_DISCLOSURE`. |
| 24 | CLOSED | `paper/` holds only `main.pdf` and `main.tex`. |

### R5b Minor items

| # | Status | Evidence |
|---|---|---|
| m1 | CLOSED | Same as R5a Minor 1. |
| m2 | CLOSED | `main.tex:81`: "unformalized Tier (C) hand proof of the all-K Smith normal form". |
| m3 | CLOSED | Matches the Lean source: `hT : 12*n₀+12 ≤ T` with `1 ≤ n₀` (line 198) and `hqU : q ≤ U` (lines 566, 626). |
| m4 | CLOSED | 15,876 / 8,249 / 96 match `mathlib_extraction_summary.json`. |
| m5, m6 | CLOSED | Same as R5a Minor 5 and 7. |
| m8 | CLOSED | Path kept and disclosed as a non-user drive path. |

## Remaining issues

**Minor, please fix before deposit**

- **N1. The leanchecker timing claim does not match the bundled Linux data** (`paper/main.tex:879`, the PDF, `tools/run_linux_clean_replay.sh:5-6`).
  - The text says 54–62 s on "the 18 primary/support modules" and 10–21 s on the rest.
  - The Linux TSV shows 19 modules at 54.0–62.3 s. The other five took 15.4, 17.4, 17.5, 27.1 and 37.5 s.
  - Suggested wording: "54–62 s on 19 of 24 modules; 15–38 s on the other five".
- **N2. The AI-systems table in `AI_DISCLOSURE_AND_PROVENANCE.md` (lines 19–22) is stale.**
  - The ChatGPT row stops at R4b and the Claude row at R4a.
  - No row mentions the v2.1.0 replays, control experiment or runner fixes.
  - Paper §7.3 has all of this; copy it across.
- **N3. `tools/live_cuts/phaseC_clean_replay.py` is not the script that produced the Phase C receipts, and nothing says so.**
  - `PHASE_C_REPLAY_SUMMARY.json` contains `olean_sha_mismatches_sample` and `olean_sha_mismatches`, which the shipped script never writes.
  - The docstring (lines 13–14) and the comment at line 297 say it writes the per-object TSVs; no code does.
  - The 1,620 s queue behind Phase A2 sits inside the receipt's wall time, and the shipped script has no wait logic.
  - Fix: state in the receipts README (line 14) and `main.tex:871` that it is a relocated restatement not run end-to-end, and correct the docstring.
- **N4. The cause of the 372 mismatches is stated more strongly than one control supports.**
  - Where: `main.tex:104, 871`, `README.md:13`, `patches/live_cuts/README.md:25`, `AI_DISCLOSURE:38`, receipts README line 18.
  - The control covers one P|F module; 346 of the 372 mismatches are cm.
  - `SliceFrontendV2` compiles a manifest sequentially in one process (lines 333–338), so each chunk's first module is built in the same fresh state as the standalone control.
  - The cm block needs at least 67 chunks (402/6), yet only 56 cm objects match, and 29 of those are the consecutive run 495–523.
  - So the v2.0.0 cm references must themselves carry batch state. The comparison is batch against batch, which the control does not test.
  - This assumes the executed driver chunked as the README describes (size 6, auto-tuned 3–5).
  - The pattern fits a chunk-boundary shift, so the explanation is plausible. Write "attributed to" or "consistent with" rather than "localizes the 372".
  - Also add the "not a byte-reproducibility oracle" clause to `README.md:20`, the one place it is missing.

**Optional**

- **N5.** `linux_runner_elan_proxy_test.json` is a bare summary with no harness or log. Its case `elan440_which_resolves_real_toolchain` ran against a mock; the real-elan evidence is R5b's.
- **N6.** `reviews/R1b_OpenAI_Codex_Audit.md` still contains the session UUID `336a26df-…`. It is harmless but not covered by the redaction note.
- **N7.** `reviews/README.md` says all reports are archived verbatim. R5b is 8 KB against 30–40 KB for earlier ChatGPT rounds and merges sections 4–7 under one heading. If it was condensed, say so. I could not see the original.
- **N8.** If you archive the R6 reports, the counts change again (14 reviews, 218 entries, 217 sums). "All resolved prior to final sign-off" (`main.tex:1206`) and "all addressed prior to R6" (`reviews/README.md:19-20`) become true once N1–N4 are in.

## Disclosures

- **Conflict of interest.** I am a Claude model and wrote R5a. The bundle contains Claude-authored components.
- **Not verified.** This host has no Lean or elan, so nothing was recompiled. Replay-side hashes in the TSVs and receipts are as reported by the author. The Zenodo DOIs were not checked. Real-elan behaviour rests on R5b's test and on the collaborator's `ext_manual_fix.txt`, which is in the handover folder, not the bundle.
- **Read-only compliance.** No tool call created or modified a file. The file count is 500 before and after, the zip hash is unchanged, and `.git/index` still has mtime 12:00:25. I ran no `git` commands. The 0-byte `reviews_v21\R6a_Claude_Fable_v21_Signoff.md` already existed at 13:05:58; I did not write to it.
