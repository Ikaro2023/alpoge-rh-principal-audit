# R5a referee report: Release v2.1.0, "Auditing the Principal-Character Cone of Alpöge's Lean Proof of the Riemann Hypothesis"

## Verdict: MAJOR REVISION — do not deposit the current zip

Every number that has a bundled receipt reconciles, and the bundle is byte-clean. The verdict rests on the v2.1.0 delta:

- One of the "seven fixes" very probably still fails on Linux, on exactly the path needed to close open item (i).
- One "fix" changed nothing; both of its parts already shipped in v2.0.0.
- The explanation of the 372/900 Stage-2 `.olean` mismatches is stated as confirmed fact, with no receipt behind it.
- None of the new runner code has been executed in any bundled receipt.

All of this can be fixed in about a day, but two items need new execution evidence, and a Zenodo deposit is immutable.

## Blocking issue

**B1. Runner fix (1) is very probably ineffective on Linux, and its fallback is unreachable** (`tools/run_linux_clean_replay.sh:86-99`). Confirmed by source inspection; not executed, because the review host has no elan or Lean.

- elan's `set_path` (master) prepends only `$ELAN_HOME/bin` to PATH on non-Windows; the toolchain's own `bin` is added only on Windows.
- So `elan run leanprover/lean4:v4.36.0 which lean` returns the proxy shim `~/.elan/bin/lean`.
- The shim is executable, so `V36_BIN` becomes `~/.elan/bin`, which has no `con-leche` or `con-ron`.
- The script then hits `ERROR: Expected …/con-leche` and exits 1. The direct-path `else` branch runs only if `which` prints nothing.
- The only route validated in practice is the direct toolchain path, which the collaborator used for the manual fix (`ext_manual_fix.txt`).
- The paper's evidence for this fix is "verified via `bash -n`, pure LF" (`main.tex:866`). I reproduced both, but they are syntax checks only.

Required: probe candidate directories for `con-leche` itself, direct path first, then run step [3b/4] once on Linux and bundle the log. An untested sketch:

```bash
for cand in "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin" \
            "$(elan run leanprover/lean4:v4.36.0 lean --print-prefix 2>/dev/null || true)/bin"; do
  [ -x "$cand/con-leche" ] && [ -x "$cand/con-ron" ] && { V36_BIN="$cand"; break; }
done
```

## Major issues

**M1. The 528/900 explanation is not verified, and part of it is not receipted** (`main.tex:860`, Table 10).

- **Receipted:** `528/900` and Stage-3 `4/4`, both in `PHASE_C_REPLAY_SUMMARY.json`.
- **Not in any receipt:**
  - the breakdown `469/495`, `56/402`, `3/3`;
  - the list of 372 mismatches (only a 20-item sample is given);
  - the "forensic byte inspection";
  - `LEAN_NUM_THREADS=4` on the workstation.
- **Consequence for "7/7":** it is 4/4 receipted plus 3/3 asserted. The arithmetic and group sizes are consistent (469+56+3=528; the TSV gives 495 and 402).
- **The stated cause is a hypothesis.** "Identical declaration strings" is a weak equivalence test. Three observations sit badly with a thread-level cause:
  - The match rate is 94.7% for P|F against 13.9% for cm.
  - All 20 sampled mismatches fall in runs of consecutive manifest positions (165–170, 226–230, 261, 265–270, 296, 358). That fits a per-invocation or batch effect at least as well; the bundle's own README recommends batches of about 6 modules.
  - The 24 archive-free modules are byte-identical across operating systems, with `LEAN_NUM_THREADS=4` recorded on the Linux side.
- **Selective summary:** §1.3 (`main.tex:104`) cites the 7/7 and omits the 372. The abstract mentions neither.
- **Required:**
  - Bundle the 900-row comparison TSV.
  - Either run a control (same module compiled twice; one thread; different batch composition; a semantic comparison via `lean4export`) or label the cause as conjecture.
  - State wherever the manifest is described that it is not a byte-reproducibility oracle.

**M2. Fix (7) is not a v2.1.0 change** (`main.tex:872`, `.zenodo.json`, `AI_DISCLOSURE` §2.3).

- `.gitattributes` (`* -text`, SHA `705fd4d6…`) is line 1 of the v2.0.0 `SHA256SUMS.txt`, and the Linux collaborator's post-replay check of the v2.0.0 zip lists it as OK.
- `tools/ReadonlyArchive_portable.c` is byte-identical to v2.0.0 and already said "not yet compiled or tested on Linux".
- The "recommend stock Lake C4b" text exists only in the paper and metadata.
- So six fixes changed the artifact, not seven.

**M3. No bundled receipt exercises the v2.1.0 runner code.**

- `WIN_EXTERNAL_REPLAY_RECEIPT.json` lacks `olean_sha256`, `axiom_audit` and `export_compare_summary`, so it came from the v2.0.0 script.
- `WIN_A4_AXIOMS_151.json` has a different schema from the runner's `axiom_audit` object, so it came from an unbundled script.
- The Linux run also used the v2.0.0 runner.
- Fixes (4)–(6) are therefore code-reviewed only. Partial mitigation from this review is listed under strengths.
- Required: one real run of the shipped runner with its receipt bundled, or an explicit statement that the fixes are unexecuted.

**M4. The workstation replay receipts are summaries without producers, logs or environment.**

- Eight of the ten files in `v2_1_replay_20261127/` come from scripts that are not bundled.
- There is no driver, log, per-step telemetry or deviations record for the 21-hour Phase C run.
- The protocol that defines the phase labels (A1–A5, B, C4b, D1–D4) is not bundled either; "C4b" is used four times in the paper and never defined.

## Minor issues

**Wording that overstates a receipt**
1. `main.tex:859` says `verify_lean5.py` "passed on all 3/3". The receipt shows `cli_exit: 1` for `PrincipalizationCertRepro` (2/2/0, `all_five_passed=false`). It is the documented outcome, but it is not a pass.
2. `main.tex:860` says "verified all 892/892 verbatim upstream `.olean`s". The receipt is `total 892, missing 0`, which is an existence check.
3. README line 13 says "full independent … Linux verification". It was default mode only; the collaborator's report lists three items as not executed.

**Wrong or stale statements**
4. `main.tex:1173` gives `CutClosedRH_PFCM_hironaka.audit.json` as `f645d41450c9f9e9`. The actual prefix is `f645d4143390634b`. The error is inherited from v2.0.0.
5. `main.tex:1154` says "All verification runs were executed on a 32 GB Windows workstation", and `AI_DISCLOSURE` §1 says the same. Both are untrue as of v2.1.0.
6. The bundled Linux `VERIFICATION_REPORT.md` refers to `results/`, `tools/` and `extra_axioms/`, none of which are bundled.
7. `lakefile.toml` still says `version = "2.0.0"`.
8. `.zenodo.json` lists eight items under "seven fixes".

**Runner details**
9. "`--allow-export-drift` never masks drift" (`main.tex:870`) is too strong. Drift is listed in `drifted_modules`, but `status` stays `ALL_CHECKS_PASSED` and the exit code stays 0 (`reproduce_lean4.py:332`).
10. `PYTHONUNBUFFERED=1` is set in the `.sh`, not in `reproduce_lean4.py` as `main.tex:869` says. The `[diagnostic]` print at `reproduce_lean4.py:228` still lacks `flush=True`.
11. The `.sh` header (lines 11–12) promises an "all-constant axiom audit". Step 5 checks only the 151 targets, and the collaborator's `gen.py` is not bundled, so the 1,712-constant result cannot be reproduced from the bundle.
12. Step 5 reports `res_ax.stderr` on failure, but Lean writes diagnostics to stdout. It does not assert a count of 151 and does not record the axiom-free count.
13. The nanoda pin `0da9f98…` is the HEAD the collaborator happened to build. No receipt shows a completed check with it, and the commit of the Windows `nanoda_bin.exe` is unrecorded.
14. The "~70–100 min" estimate for `--auto-external` has no completed run behind it.
15. "55–62 s per module" for `leanchecker` holds for 18 of 24 modules.

**Provenance and traceability**
16. The paper does not say who or what executed the Linux audit (human, AI agent, which model), and there is no acknowledgement. The v2.1.0 work is not attributed in the AI-systems table.
17. For Phase B, only a 210-byte summary is bundled. I verified the `git apply --check` outputs (rc 0 twice) and the 1,801-row TSV (all OK) in the off-bundle handover.
18. Table 10's row B says "Indep. Linux + Win", but there is no Windows receipt for B.
19. The Windows digests for the 7 support modules exist only in the author-computed comparison JSON.
20. The stage times sum to 72,823.24 s against a total of 75,891.05 s; the 3,067.81 s difference is not itemised.

**Release hygiene**
21. Git HEAD is still the `v2.0.0` commit: 156 tracked files, 9 modified, 21 untracked, no v2.1.0 tag. "176 tracked files" is not yet true.
22. `reviews/R1a` quotes the path `D:\CodexWork\Alpoge26_1122\ol`, and `reviews/R1b` contains a session UUID.
23. The review table stops at R4c. Adding R5 reports will change the 176/177 counts.
24. `paper/main.log` predates the final PDF, so no compile log exists for the shipped build.

## Verified strengths and numeric reconciliation

- **Separation of independent and author-run checks:** clean. Table 10, its caption and the two receipt directories keep them apart. The eleven bundled Linux receipts are byte-identical to the collaborator's handover.
- **Open items:** honestly stated in the paper, README, `.zenodo.json` and `AI_DISCLOSURE`. The preliminary draft also labelled runs as RUNNING or QUEUED honestly.
- **Step 5 parser:** run in memory against the collaborator's real Lean 4.33.1 output, it checks 151 targets, finds 8 axiom-free, and reports no problems.
- **Runner smoke tests:** both dry-run modes exit 0. `--verify-bundle` passes on the v2.1.0 tree with 176 cross-checks, and the redaction check passes.

| Claim | Paper / metadata | Receipt or recomputation | Status |
|---|---|---|---|
| v2.0.0 zip SHA-256 | `d94603cd…8739b59f` | Linux `SUMMARY.json` | Verified |
| Linux wall, peak, RSS, OOM | 49m55s, 12.07 GiB, 7.24 GiB, 0 | 49:55.38, 12.07, 7.24, 0 | Verified |
| Bundle and redaction checks | 155; 7 receipts, 53 paths | same | Verified |
| Toolchain, Mathlib, cache | `819816b2`, `0df444a3`, 8,690 | same | Verified |
| 24/24 `lean` + `leanchecker` | exit 0 | recomputed 926.5 s and 1,213.7 s | Verified |
| Axiom targets | 151; 18 = 14+4; 8 axiom-free; 14 `choice` | TSV recount 119/18/14 | Verified |
| Constants audited | 1,712 | 497+594+503+118 | Verified (summary only) |
| Windows replay | 1,611.61 s, 24/24 | 1611.608 | Verified |
| External exports | 14/14; 147+4 targets | re-read against v2.0.0 receipts; 2,870,657,457 B | Verified |
| Cross-platform `.olean` | 24/24, 7 prefixes | Linux side matches collaborator TSV; 17 match v2.0.0 receipts | Verified (7 single-sourced) |
| `verify_lean5.py` | "3/3 passed" | exits 0, 0, 1 | Wrong wording |
| Windows axioms | 151/151, 8, 42.87 s | same | Verified |
| Stage 1–3 sources | 897/897; 7/897/897 | `stage123_summary.json` | Verified |
| Phase C wall time | 75,891.05 s | same | Verified |
| Verbatim upstream `.olean`s | 892/892 "verified" | total 892, missing 0 | Existence only |
| Reachable constants | 1,477,330 / 1,473,424 / 1,473,199 | same; audit JSONs byte-identical to v2.0.0 | Verified |
| Archive-and-project constants | 1,263,979 / 1,260,117 / 1,259,895; −3,862, −222, −4,084 | same | Verified |
| Landmarks, `addDeclCore`, axioms | 3/21, 21/21, 27/27; 6/6 | same | Verified |
| Stage-2 and Stage-3 `.olean` match | 528/900; 4/4 | same | Verified |
| Stage-2 breakdown, "7/7" | 469/495, 56/402, 3/3 | arithmetic only | Not receipted |
| Cause of the 372 mismatches | threading / layout | none | Unverified |
| Phase D | 16/16, 1,887, F1–F3, D4 exact | same | Verified |
| Lean sources | 65 files, 19,547 lines | recounted per directory; `lean/` unchanged since v2.0.0 | Verified |
| Version and date | 2.1.0, 2026-11-28 | consistent in paper, README, CITATION, `.zenodo.json`, `AI_DISCLOSURE` | Verified (not `lakefile.toml`) |
| Hex digests in paper | 64 distinct | 57 resolve; 6 are unbundled binaries; 1 wrong | See minor 4 |
| Zip against tree | 177 entries | byte-identical; 176 sums verify; no `.git/`; SHA `9873da20…f06df504` | Verified |
| Path leaks | none | 0 hits for `C:\Users`, `<WORKSTATION_USER>`, `<WORKSTATION_WORK>`, `/home/<name>` | Verified (see minor 22) |
| LaTeX | pure ASCII, no broken references | 0 non-ASCII bytes; 0 undefined refs or cites; PDF 38 pages, no `??` | Verified |

The replay matrix is Table 10 in the PDF (p. 28), not Table 4.

## Disclosures

- **Conflict of interest.** I am a Claude model. The bundle contains Claude-authored components and earlier Claude reviews. Three findings touch them: M2 (`ReadonlyArchive_portable.c`), the `choice` printing in `KLevelChainIIArcs`, and minor 4, where a Claude review (R3a) records the correct digest. Weigh those accordingly.
- **Read-only compliance.** One side effect: `github_zenodo_release/.git/index` has mtime 12:00:25, inside this session, most likely a stat-cache refresh from my `git diff --stat`. Its content is identical to HEAD, and the tree, zip and `SHA256SUMS.txt` are unchanged. Separately, the harness saved one oversized tool output under the user's `.claude` session folder, outside the audit directory.
- **Not verified.** The Zenodo DOIs, anything that requires running Lean, the six checker-binary digests, and raw logs that are not bundled.
