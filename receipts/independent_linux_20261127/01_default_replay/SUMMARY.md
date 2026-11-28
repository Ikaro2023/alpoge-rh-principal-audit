# Paper #2 v2.0.0 - Linux clean replay: SUMMARY

**Overall: PASS** - runner rc=0, `ALL_CHECKS_PASSED`, OOM kills: 0

| Item | Value |
|---|---|
| Release zip SHA-256 | `d94603cdedbc587bc8622a545753a685b3b3af966d906182b3987e638739b59f` |
| Mode | default (tools/run_linux_clean_replay.sh, no --auto-external) |
| Start / end (UTC) | 2026-11-27T11:44:28Z / 2026-11-27T12:34:24Z |
| Wall clock | 49:55.38 (user 791 s, sys 761 s) |
| Peak memory (cgroup) | 12.07 GiB of 24 GiB limit; max single-process RSS 7.24 GiB |
| Bundle check | BUNDLE_VERIFIED, 155 SHA-256 entries cross-checked |
| Redaction check | REDACTION_VERIFIED, 7 receipts, 53 redacted paths |
| Mathlib | `0df444a360ea`, 8690 cache files, build 8705 jobs OK |
| Lean replay | 24/24 modules, `lean` and `leanchecker` exit 0 for all |
| `.olean` vs bundled receipts | 17 byte-identical, 0 different, 7 support modules without a recorded hash |
| Axioms (151 receipt targets) | 151/151 only propext / Classical.choice / Quot.sound (8 with no axioms) |
| Axioms (all 1712 constants of the 24 modules) | union = standard three (diagnostics: propext only) |
| Release files after replay | 155/155 unchanged (`sha256sum -c` exit 0) |

## Steps

| Step | What | Start | End | rc | Result |
|---|---|---|---|---|---|
| 1/4 | bundle integrity + receipt redaction (Python only) | 2026-11-27T11:44:28Z | 2026-11-27T11:44:29Z | 0 | BUNDLE_VERIFIED; REDACTION_VERIFIED (7 receipts, 53 paths) |
| 2/4 | elan toolchain install leanprover/lean4:v4.33.1 | 2026-11-27T11:44:29Z | 2026-11-27T11:47:17Z | 0 | Lean 4.33.1 (commit 819816b2), Lake 5.0.0 |
| 3/4 | lake exe cache get && lake build Mathlib (0df444a3) | 2026-11-27T11:47:17Z | 2026-11-27T11:58:44Z | 0 | clone of 8 packages; 8690 cache files; build completed (8705 jobs) |
| 4/4 | reproduce_lean4.py: lean + leanchecker on 24 modules | 2026-11-27T11:58:44Z | 2026-11-27T12:34:24Z | 0 | ALL_CHECKS_PASSED; modules_checked=24; wall_sec=2140.241 |
| extra | independent #print axioms for 151 receipt targets + collectAxioms over all module constants | 2026-11-27T12:37:49Z | 2026-11-27T12:40:02Z | 0 | 151/151 targets standard-only; 1712 constants; diag group rerun after adding `import Lean` to the generated check file |

## Not executed

- --auto-external (lean4export@15f6055, con-leche/con-ron v4.36.0, nanoda_bin): not requested; cargo absent on host
- Stage 1-3 live-cut replay against upstream archive 79c751e0 (external 94 GB archive)
- archive-linked modules (lean/archive_linked, lean/project_layer) incl. GOAL_B grounded_layer
