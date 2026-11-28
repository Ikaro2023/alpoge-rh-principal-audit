# Auditing and Reconstructing Stages 1–3 Live Zero-Commit Cuts Against Revision `79c751e0`

This directory contains the minimal unified diffs and exact module manifests for the three live zero-commit cuts of Levent Alpöge's Lean 4.33.1 Riemann Hypothesis archive (`leanprover-community/riemann-hypothesis`, pinned commit `79c751e0b0a5ea3bbfc20198c852fa85f28661e6`) at the principal character (`PrincipalSupply.hSup -> closedRH : RiemannHypothesis`). See `NOTICE` at repository root regarding upstream diff context lines.

## Contents

- `stage1_P_archive_2files_vs_79c751e0.patch`: Exact unified diff (`+1/-15` lines across **2** archive files) for Stage 1 (`cut_P_hironaka`: `14` dead fields removed from `UnitaryGroupThirdPlaceHypotheses` + `1`-line `trivial` replacement in `MemberBundlesLargeUnramifiedExponents`).
- `stage2_PFCM_archive_5files_vs_79c751e0.patch`: Exact unified diff (`+2/-50` lines across **5** of `175,181` archive files) for Stages 2–3 (`cut_PFCM_hironaka` and `cut_PFCM_hironaka_stick`: Stage 1 edits + `33` dead fields removed from `ThetaLocalInputs` + `cm` removed from `LiteratureRankNHypothesis` and `TopMainZj`). Stage 3 requires **0** additional archive edits.
- `stage2_897_modules.tsv`: Ordered topological manifest of all **897** archive modules recompiled in Stage 2 (`495` `P|F` + `400` DAG `CM` + `2` bridge `CM`), recording each module's upstream LF SHA-256 (`upstream_sha256`), cut LF SHA-256 (`cut_source_lf_sha256`, identical to `upstream_sha256` on all `892` verbatim modules), and Windows CRLF build-copy SHA-256 (`cut_source_crlf_sha256`, matching the producer Windows receipts).

## Line-Ending Convention (LF vs. CRLF)

Upstream `leanprover-community/riemann-hypothesis@79c751e0` stores source files with Unix LF endings (`* -text`), whereas the producer Windows live-cut scripts wrote build copies with Windows CRLF endings. Accordingly, `slice_frontend_receipt_P.json`'s `7` archive `source_sha256` digests reproduce byte-for-byte from `79c751e0` after applying `stage1_P_archive_2files_vs_79c751e0.patch` (modifying `2` files and leaving `5` untouched) and converting LF → CRLF; `tools/live_cuts/run_live_cuts_repro.py --stage {1,2,3}` performs and SHA-verifies this conversion automatically.

## Companion Bundled Files in This Release

1. **Author project layer (`lean/project_layer/`, 27 `.lean` files: 18 in the transitive import closure of `PrincipalSupply.hSup` + 9 auxiliary/bridge files)** + pure-Mathlib support modules (`lean/support/AlpogeSimplified/`, 5 `.lean` files). *Note:* `PrincipalSurface.olean` is an aggregate export used solely by `CertificateGrounding.lean` and is **not** imported by `PrincipalSupply`, `PrincipalDirect`, or any live cut.
2. **Exact Stage 1–3 live-cut project sources (`lean/archive_linked/live_cuts/`, 8 files):**
   - Stage 1: `PrincipalDirect_P.lean`, `PrincipalSupply_live.lean`, `CutClosedRH_P.lean`
   - Stage 2: `PrincipalDirect_PFCM.lean`, `PrincipalSupply_live.lean`, `CutClosedRH_PFCM.lean`
   - Stage 3: `PrincipalThmBcOne.lean`, `PrincipalDirect_PFCM_Stick.lean`, `PrincipalSupply_live.lean`, `CutClosedRH_PFCM_Stick.lean`
3. **Per-object `.olean` provenance manifests (`receipts/archive_linked/`):**
   - `stage2_900_oleans_sha256.tsv` (`897` Stage-2 archive `.olean`s + `3` Stage-2 project `.olean`s)
   - `stage3_4_oleans_sha256.tsv` (`4` Stage-3 project `.olean`s)
   - *Provenance note (`v2.1.0`):* These manifests record the exact producer `.olean` digests, not a universal byte-reproducibility oracle across differing multi-module batch boundaries. In the `v2.1.0` clean workstation replay (`receipts/v2_1_replay_20261127/phaseC_stage2_900_olean_compare.tsv`), `528/900` Stage-2 objects (`469/495` `P|F`, `56/402` `cm`, `3/3` Stage-2 project) and `4/4` Stage-3 project objects matched byte-for-byte. A single-module control on `s_0165` (`TwistedPeriodIdentityLocal`, a `P|F` module; `phaseC_olean_diff_control.json`) reproduced the `v2.0.0` digest (`122,816 B`) on `4/4` standalone runs across `1` and `4` threads; this supports multi-module batch state (chunk-boundary shift) inside `SliceFrontendV2` as a plausible working hypothesis, while leaving the general cause of all `372` archive-level differences (of which `346` are `cm` modules in a batch-vs.-batch comparison) unproven by this single-module test.
4. **Tooling (`tools/` and `tools/live_cuts/`):**
   - `tools/ReadonlyArchive_portable.c` (zero-commit read-only `.olean` mapper; POSIX branch not yet compiled or tested on Linux)
   - `tools/live_cuts/SliceFrontendV2.lean` (exact producer zero-commit frontend + live kernel-BFS auditor; distinct from the earlier `tools/SliceFrontendV2_OSS.lean` packaging copy)
   - `tools/live_cuts/run_live_cuts_repro.py` (relocatable bundle verifier and patched-source preparer)
   - `tools/live_cuts/phaseC_clean_replay.py` (relocatable, hardened portable Phase C reference driver derived from the workstation execution script; enforces clean-dir vs. `--resume` separation, writes both `900+4` comparison TSVs, and validates all baseline kernel/axiom/BFS invariants before returning `PASS`; verified via synthetic positive/negative tests in `receipts/v2_1_replay_20261127/PHASE_C_DRIVER_SELF_TEST.json`, not itself re-executed across a second 20-hour full build)
   - `tools/live_cuts/mathlib_extraction_scanner.py` (refined-DAG Mathlib extraction scanner; requires local unbundled DAG caches `dag_cache.npz`, `dag_names.tsv`, and `dominators_cache.npz` [`10,119,294` B, SHA-256 `5b53a40cfce587e3`, `int32` arrays `idom` and `dom_size` of shape `(1264848,)`] + `numpy>=1.26`)

## Quick Bundle Verification (No External Archive Required)

```bash
python -B tools/live_cuts/run_live_cuts_repro.py --verify-bundle
```

## Notes for Full Live-Cut Replay (External Prerequisites)

Full live recompilation of Stages 1–3 additionally requires external components not bundled here:
1. Obtain `leanprover-community/riemann-hypothesis` at commit `79c751e0b0a5ea3bbfc20198c852fa85f28661e6` and its prebuilt Lean 4.33.1 `.olean` archive (`~94 GB`; see upstream `verification/CACHE.md` and Andrew Sutherland's verification page `https://math.mit.edu/~drew/grh/index.html`).
2. Compile `lean/support/` and `lean/project_layer/` against the read-only archive using Lean 4.33.1 (`lean-toolchain`).
3. Materialize and SHA-verify the patched archive sources without modifying your upstream clone:
   ```bash
   python -B tools/live_cuts/run_live_cuts_repro.py --stage 2 --archive-src /path/to/riemann-hypothesis/src --work-dir ./work
   ```
4. Generate a Lean `ModuleSetup` JSON (`<setup.json>`, mapping all archive, Mathlib, project-layer, and overlay module names to local `.olean` paths; `~51.8 MB` in the producer build, not bundled due to size).
5. Compile `tools/live_cuts/SliceFrontendV2.lean` linked against `tools/ReadonlyArchive_portable.c` and invoke either:
   - Compilation + optional live kernel audit: `SliceFrontendV2 <setup.json> <manifest.tsv>`
   - Audit-only mode on prebuilt `.olean`s: `SliceFrontendV2 --audit-only <setup.json> <rootMod> <targets.txt> <landmarks.txt> <out.json>`
   with environment variables `ALPOGE_READONLY_ARCHIVE` (archive `.olean` root), `ALPOGE_OVERLAY_DIR` (compiled cut `.olean` dir), `ALPOGE_PRELOAD` (`1` or `0`), `ALPOGE_PRELOAD_THREADS` (e.g. `8`), `ALPOGE_FORCE_REBUILD` (`0` or `1`), and `ALPOGE_LIVE_AUDIT_DIR` (directory containing `<Mod>.targets.txt` and `landmarks.txt`, where `<Mod>.audit.json` is written). On a 32 GB Windows machine, chunk the 897-module archive manifest into small batches (e.g. 6 modules per invocation with `ALPOGE_PRELOAD=0`) before running the final project-module build with `ALPOGE_PRELOAD=1`, or invoke `tools/live_cuts/phaseC_clean_replay.py`.
6. **Recommended independent Linux route (`C4b`, stock Lake without `SliceFrontendV2`):** Because the POSIX branch of `tools/ReadonlyArchive_portable.c` has not yet been compiled or tested on Linux, independent Linux verifiers with `>= 64 GiB` RAM should copy the clean upstream `79c751e0` checkout, apply `stage2_PFCM_archive_5files_vs_79c751e0.patch`, add the project-layer and live-cut modules as a Lake library, and run stock `lake build CutClosedRH` + `lake env leanchecker CutClosedRH` + `#print axioms` directly against the upstream cache.
