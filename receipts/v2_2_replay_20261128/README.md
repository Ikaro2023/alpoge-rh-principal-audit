# Release `v2.2.0` Live 31-Module Three-Kernel Replay Receipts (2026-11-28)

This directory archives the clean-copy Windows workstation execution of the shipped `v2.2.0` reproduction runner (`tools/reproduce_lean4.py --external-check`) across all **31/31** standalone archive-free Lean `4.33.1` modules (`7` support + `8` core + `6` companion + `7` `v2.2.0` upgrades + `3` checker diagnostics).

## Files & Verified Outcomes

- `WIN_V22_RUNNER_RECEIPT.json`:
  - `status`: `"ALL_CHECKS_PASSED"`, `wall_sec`: `3323.238` (`55m 23s`), `runner_sha256`: `44e1e479b4ddd213...` (matching shipped `tools/reproduce_lean4.py`), `modules_checked`: `31` (`lean` exit `0`, `leanchecker` exit `0` on all `31/31` modules).
  - `axiom_audit`: `"PASS"`, `252/252` receipt targets checked with `set_option pp.fullNames true` (`8` axiom-free; axiom union strictly `["Classical.choice", "Quot.sound", "propext"]`).
  - `export_compare_summary`: `21/21` external `lean4export` bundles (`18` primary covering `248` targets + `3` diagnostic; `4,732,546,928` bytes total) matched archived receipts **byte-for-byte and SHA-256-identically** (`drifted_modules: []`), passing `con-leche --verified`, `con-ron --verified`, and `nanoda_bin` (with expected `2/2/0` diagnostic exits on `PrincipalizationCertRepro`).
- `CROSS_PLATFORM_24_OLEAN_COMPARE_v22.json`:
  - Compares all `24` baseline `.olean` SHA-256 digests from `WIN_V22_RUNNER_RECEIPT.json` against the independent clean-machine Ubuntu 26.04.1 LTS Linux build (`receipts/independent_linux_20261127/01_default_replay/results/modules_olean_compare.tsv`): **`24/24` exact cross-platform byte-identical matches**.
- `UPGRADE_7_OLEAN_COMPARE_v22.json`:
  - Compares all `7` `v2.2.0` upgrade `.olean` SHA-256 digests (`SubPolySuperoscSeries`, `PostRHAbelianClosure`, `T6Growth`, `T6Coefficients`, `T6LocalEuler`, `T6Rankin`, `PostRHNonAbelianFrontier`) against their archived five-kernel receipts in `receipts/five_kernel/`: **`7/7` exact byte-identical matches**.

*(Note: Clean-machine Linux replay of the `7` new `v2.2.0` upgrade modules and external-machine Linux `--auto-external` remain open verification items; see Section 7.4 of the manuscript.)*
