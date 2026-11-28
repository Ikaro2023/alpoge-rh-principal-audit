# Paper #2 v2.0.0 — Independent Linux Clean Replay (default mode)

Release: `zenodo_release_v2.0.0.zip` (SHA-256 `d94603cdedbc587bc8622a545753a685b3b3af966d906182b3987e638739b59f`), unpacked unchanged.
Runner: `bash tools/run_linux_clean_replay.sh`. This is the default mode, without `--auto-external`.
Date of run: 2026-11-27, 11:44:28 – 12:34:24 UTC.

## Verdict

**PASS.**
- All four runner steps finished. The runner exit code is 0 and the replay receipt has `status: ALL_CHECKS_PASSED`.
- `lean` and `leanchecker` exit 0 for all 24 archive-free modules: 7 support, 8 core, 6 companion and 3 checker diagnostics.
- 17 of the 17 compiled `.olean` files that have a hash in the bundled receipts are **byte-identical** to that hash. The other 7 (support) modules have no recorded `.olean` hash.
- All 151 receipt targets depend only on `propext`, `Classical.choice` and `Quot.sound`; 8 of them depend on no axioms. The same holds for all 1,712 constants defined in the 24 modules.
- No OOM. Peak memory of the whole run was 12.07 GiB.

## Environment

| | |
|---|---|
| OS / kernel | Ubuntu 26.04.1 LTS, Linux 7.0.0-38-generic, x86_64 |
| CPU / RAM | AMD EPYC 7713P (64 threads), 62 GiB RAM, no swap |
| Limits of the run | systemd transient unit: MemoryHigh=20G, MemoryMax=24G, MemorySwapMax=0, CPUQuota=800 %, Nice=10 |
| Lean | elan 4.4.0 (pre-installed); `leanprover/lean4:v4.33.1` installed fresh by step 2 (commit `819816b2`), Lake 5.0.0 |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (from `lake-manifest.json`), fresh clone; all 8,690 cache files downloaded by `lake exe cache get` |
| Python | 3.14.4 |
| Threads | `LEAN_NUM_THREADS=4` |
| Home file system | NFSv4. The repository, `.lake` and the elan toolchain all lived on it. |
| cargo | absent, so `--auto-external` could not build `nanoda_bin`; it was not requested anyway |

## Steps

| Step | What | Start → end (UTC) | Duration | rc | Result |
|---|---|---|---|---|---|
| 1/4 | `run_live_cuts_repro.py --verify-bundle`, `verify_receipt_redaction.py` | 11:44:28 → 11:44:29 | ~1 s | 0 | `BUNDLE_VERIFIED` (155 SHA-256 cross-checks, 897 modules, 900 + 4 `.olean` rows); `REDACTION_VERIFIED` (7 receipts, 53 paths, Stage-3 → Stage-2 linkage) |
| 2/4 | `elan toolchain install leanprover/lean4:v4.33.1` | 11:44:29 → ~11:47:17 | ~2 min 48 s | 0 | Lean 4.33.1 |
| 3/4 | `lake exe cache get && lake build Mathlib` | ~11:47:17 → ~11:58:44 | ~11 min 27 s | 0 | 8 packages cloned; 8,690 cache files; `Build completed successfully (8705 jobs)` |
| 4/4 | `reproduce_lean4.py --packages-dir .lake/packages --json-out LINUX_CLEAN_REPLAY_RECEIPT.json` | ~11:58:44 → 12:34:24 | 35 min 40 s (`wall_sec` 2140.2) | 0 | `ALL_CHECKS_PASSED`, 24 modules |
| extra | independent axiom check (below) | 12:37:49 → 12:40:02 | ~2 min | 0 | 151/151 targets standard-only |

How the times were obtained:
- The step 2 and 3 boundaries are approximate. They come from file modification times (toolchain directory, receipt).
- The step 4 start is the receipt modification time minus its `wall_sec`.
- Totals from `/usr/bin/time -v`: wall clock 49:55, user 791 s, system 761 s.
- Peak memory was 12,958,310,400 B (12.07 GiB), read from cgroup `memory.peak`. The largest single process had 7.24 GiB RSS. `oom_kill` = 0.

## Per-module results (step 4)

| Module | `lean` s | `leanchecker` s | `.olean` vs receipt |
|---|---:|---:|---|
| AlpogeSimplified.CoreGeometricLemmas | 159.1 | 54.0 | no hash in receipts |
| AlpogeSimplified.Footnote7NoBehrend | 55.6 | 59.1 | no hash in receipts |
| AlpogeSimplified.ZetaAnalyticEngine | 55.1 | 62.3 | no hash in receipts |
| AlpogeSimplified.ZetaCharacterCollapse | 32.7 | 56.5 | no hash in receipts |
| AlpogeSimplified.ArchitectureSimplified | 33.3 | 57.9 | no hash in receipts |
| RHPrimeCounting | 77.2 | 59.0 | no hash in receipts |
| AlpogePrimeCountingBridge | 33.0 | 59.4 | no hash in receipts |
| SphereFreeBehrend | 41.5 | 58.3 | MATCH |
| KLevelPAdicInterpolation | 33.2 | 57.5 | MATCH |
| KLevelChainIIArcs | 43.5 | 56.9 | MATCH |
| SelbergPositiveWindowRH | 55.1 | 58.3 | MATCH |
| DedekindAndDirichletWindows | 32.7 | 57.2 | MATCH |
| AbelianDedekindWindows | 34.4 | 59.1 | MATCH |
| SubPolynomialWindowRH | 35.6 | 57.5 | MATCH |
| SubPolyZetaDensityBarriers | 35.7 | 57.4 | MATCH |
| AlpogeHumanCore.TextbookCatalogue | 2.0 | 15.4 | MATCH |
| AlpogeHumanCore.FormalismDecompressed | 11.4 | 37.5 | MATCH |
| AlpogeHumanCore.PrincipalReductionEngine | 34.5 | 57.9 | MATCH |
| AlpogeHumanCore.RHAndSharpPrimes | 31.2 | 56.7 | MATCH |
| CertificateGroundingFamP | 30.6 | 55.8 | MATCH |
| GeneralizedWindowRH | 53.1 | 58.1 | MATCH |
| ConLecheNestedRepro | 1.9 | 17.4 | MATCH |
| ConLecheMutualRepro | 2.0 | 27.1 | MATCH |
| PrincipalizationCertRepro | 2.0 | 17.5 | MATCH |

- **Sources:** all 24 source SHA-256 digests in the replay receipt equal the entries in the release `SHA256SUMS.txt`.
- **Release integrity:** after the replay, `sha256sum -c SHA256SUMS.txt` reports 155/155 OK. The runner only adds new files (`.olean`/`.ilean` next to the sources and three receipts in the root); none of the 155 listed files changed.
- **Full table:** `results/modules_olean_compare.tsv` lists every module with full hashes.

## Axioms

The default mode does not record axioms in its JSON receipt. They only appear on stdout, from the `#print axioms` lines contained in the sources. Those lines cover 133 of the 151 targets listed in the bundled five-kernel and diagnostic receipts. To close the gap, a separate, read-only check was run with the same toolchain and the same freshly built `.olean` files (`results/extra_axioms/`). It has two parts:

1. **Every target:** `#print axioms` for each of the 151 targets.
   - 151/151 are printed. 143 depend only on a subset of {`propext`, `Classical.choice`, `Quot.sound`} and 8 depend on no axioms.
   - 119 match the axiom text in the bundled receipts exactly. 18 have no axiom text in the receipts: 14 clean-layer targets of `GOAL_B_DUAL_LAYER_VERIFICATION.json` and the 4 diagnostic targets.
   - The remaining 14 (all in `KLevelChainIIArcs`) match up to the printed name: the receipt and the source-level output both say `choice` instead of `Classical.choice` (see note 2).
2. **Every constant:** `Lean.collectAxioms` over all 1,712 constants defined in the 24 modules, including auxiliary and private ones.
   - Axiom union for the support, core and companion modules: {`propext`, `Classical.choice`, `Quot.sound`}. For the diagnostic modules: {`propext`}.
   - No `sorryAx`, no `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`) and no custom axiom.

The first attempt for the diagnostic group failed: the generated check file lacked `import Lean`, because the diagnostic modules do not import Lean meta code. That attempt is kept as `diag.first_attempt.out`. It was rerun after adding `import Lean` and passed (`diag.out`).

## Notes for the author

1. **The runtime estimate in `tools/run_linux_clean_replay.sh` is optimistic.** The header says "Default (fast, ~3-5 min)". On this host the whole run took 49:55, and step 4 alone took 35:40 with 4 threads.
   - `leanchecker` takes 55–62 s for almost every module, independent of module size, and accounts for 1,214 s of the 2,140 s.
   - Steps 2–3 depend on the network and on the file system (NFS here).
   - A realistic range would be "~40–60 min on a fresh machine, depending on network and disk".
2. **Pretty-printed axiom name `choice` in `KLevelChainIIArcs`.** The file has a file-level `open Finset Classical`, so `#print axioms` prints `choice` for 14 targets, both in the bundled receipt and on Linux. The independent check confirms the constant is `Classical.choice`. A strict string-based allowlist (as in the `nanoda_bin` config `permitted_axioms`) would not accept the printed form. That config acts on the export, not on this text, so it is unaffected. Still, adding `set_option pp.fullNames true` before the `#print axioms` block, or noting this in the receipt, would avoid confusion.
3. **18 receipt targets have no `#print axioms` in the sources** (14 in GOAL_B clean layer, 4 diagnostics), so the default replay does not show their axioms. Recording them, or having `reproduce_lean4.py` print axioms for the receipt target lists, would make the default receipt self-contained.
4. **The 7 support modules have no `.olean` hash in any bundled receipt.** Their Linux hashes are in `modules_olean_compare.tsv` and can serve as a reference.
5. **Python output buffering in `reproduce_lean4.py`.** With stdout redirected to a file, the section headers (`=== 1. Support modules ...`) appear only at the end of the log, after all Lean output. `print(..., flush=True)` or `python3 -u` would keep the log in order.
6. **`--auto-external` was not executed.** It needs `cargo`, which this host lacks, and it was not requested. The three-kernel / five-run claim (lean4export, con-leche, con-ron, nanoda_bin) is therefore **not** re-verified here.
7. **This is not the live replay.** The run does not re-execute the Stage 1–3 live-cut replay against the external upstream archive `79c751e0`, and it does not check `lean/archive_linked` / `lean/project_layer`, including the GOAL_B `grounded_layer`. The README statement that the full live replay "has not yet been re-executed on an independent clean machine" still stands.

## Contents of this package

- `SUMMARY.json`, `SUMMARY.md`, `steps.tsv`: machine- and human-readable summary.
- `results/`:
  - `run.log`: full runner output, anonymized;
  - `run.time.txt`: `/usr/bin/time -v`;
  - `run.sh`: wrapper;
  - `LINUX_CLEAN_REPLAY_RECEIPT.json`, `linux_verify_bundle.json`, `linux_verify_redaction.json`: produced by the release's own tools;
  - `modules_olean_compare.tsv`, `axioms_targets_compare.tsv`, `axioms_and_olean_summary.json`: comparisons;
  - `release_SHA256SUMS_check_after_replay.txt`;
  - `environment.txt`;
  - `extra_axioms/`: generator, check files and outputs of the independent axiom check;
  - `RESULT_SHA256SUMS.txt`.
- `tools/`: scripts used to collect, summarize and package the results.
- `SHA256SUMS.txt`: SHA-256 of every file in the package.

Host name, user name, IP addresses and home-directory paths were replaced by `<host>`, `<user>`, `<ip>` and `/home/<user>`. No other content was changed.
