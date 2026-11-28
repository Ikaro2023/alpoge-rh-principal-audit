# Round 8 final confirmation: Release v2.1.0 (bundle `5e77f868…c5527532`)

## Verdict: ACCEPT

0 Blocking, 0 Major, 0 required Minor. `R7-m1`/O3 and O1, O2, O4 are all closed, and the frozen bundle needs no further change.

## 1. Bundle integrity (all recomputed)

| Check | Result |
|---|---|
| ZIP SHA-256 | `5e77f86800faae2b35ea2da6e3b98925bf60e9e2dbed666bf31ddcf6c5527532`, matches |
| ZIP entries | 223 files, `testzip` clean, no duplicates or unsafe paths |
| ZIP against tree | Byte-identical to `github_zenodo_release/` (excluding `.git`) |
| `SHA256SUMS.txt` | 222 entries, 222/222 verify; only the manifest itself is unlisted |
| JSON | 64/64 strict (no BOM, duplicate keys or NaN/Infinity) |
| Linux handover | 34 files byte-identical to `colleague_handover_20261127/01_default_replay/`; internal sums 33/33, result sums 24/24 |
| Leaks | 0 hits for user name, real `C:\Users\…` or `/home/…` paths, IPs, MACs, host names, private e-mail or tokens, including inflated PDF streams |
| Disclosed residuals | `D:\CodexWork`, the R1b UUID, `(dev01)` and the author's institutional e-mail remain, as documented |
| Bundle tools | `--verify-bundle` gives `BUNDLE_VERIFIED` (222 cross-checks); redaction check gives `REDACTION_VERIFIED` (53 paths); `reproduce_lean4.py --dry-run` exits 0; `bash -n` on all 5 shell scripts exits 0 (0 CR) |
| `main.tex` | SHA-256 `63b40732…684ff147`, matches; pure ASCII, 0 CR; 53 labels, 0 duplicates, 0 undefined refs; 27/27 bibitems cited |
| `main.pdf` | SHA-256 `dfe81e72…8bd0ca3b`, matches; 38 pages, 0 `??`, page footers 1–38 |
| Change since R7 | 2 files added (R7a, R7b) and 8 changed (`main.tex`, `main.pdf`, `phaseC_clean_replay.py`, the self-test JSON, three READMEs/disclosure, `SHA256SUMS.txt`); 213 unchanged, including all 66 `lean/` files and all 4 patch files |

## 2. `R7-m1`/O3 and O2 in `phaseC_clean_replay.py`

I ran the unmodified shipped driver (SHA-256 `c36ea243…fa4237c`, equal to `script_sha256` in the self-test JSON) as a real subprocess in `%TEMP%`. The frontend was a mock and the source step a stub, so these tests cover the driver's control logic, not Lean compilation.

Counters are `reused / detected / project_rebuilt / stale_audits_removed`.

| Scenario | Exit | Status | Counters | Observed |
|---|---|---|---|---|
| Clean run | 0 | `PASS` | 0 / 0 / 0 / 0 | 152 chunk calls, 3 final calls, 900-row and 4-row TSVs |
| 10 project `.olean`s, `--resume` | 0 | `PASS_RESUMED` | **0 / 10 / 10 / 0** | 904 archive objects built; 10/10 project files overwritten; recorded under `project_detected_and_force_rebuilt` |
| Same 10 files, no `--resume` | 1 | refused | n/a | 0 frontend calls, files untouched |
| Full prior run (904 archive, 10 project, 3 audits), `--resume` | 0 | `PASS_RESUMED` | 904 / 914 / 10 / 3 | 0 archive calls; R7 reported 914 as reused here |
| 904 archive objects only, `--resume` | 0 | `PASS_RESUMED` | 904 / 904 / 0 / 0 | Matches bundled Case 4 |
| 100 archive and 4 project objects, `--resume` | 0 | `PASS_RESUMED` | 100 / 104 / 4 / 0 | 804 built |
| Stale audit only (stage 1, 2 and 3 separately), no `--resume` | 1 | refused | n/a | 0 frontend calls in each of the three runs |
| Stale valid audits in all stages, `--resume`, frontend writes no audit | 1 | hard error | n/a | Stage 1 stale audit deleted; no summary written |
| Same, frontend skips the audit only at stage 3 | 1 | hard error | n/a | Fails at stage 3; this is the O2 scenario that gave PASS in R7 |
| Stale corrupted audits, `--resume`, normal frontend | 0 | `PASS_RESUMED` | 0 / 0 / 0 / 3 | Fresh audits equal the baselines |
| Corrupted audit (R6b triple) | 1 | `VALIDATION_FAILED` | 0 / 0 / 0 / 0 | 4 errors, identical to bundled Case 2 |
| `--resume` on an empty directory | 0 | `PASS` | 0 / 0 / 0 / 0 | `resume_flag: true` recorded |

- **Bundled self-test:** all six cases in `PHASE_C_DRIVER_SELF_TEST.json` agree with my runs, including Case 5 (`0 / 10 / 10`) and Case 6 (both exits 1).
- **Scope of the code change:** the diff against the R7 driver is 49 insertions and 10 deletions, all in `main()` from line 372 on. The validator and TSV writer are byte-identical, so R7a's 123 mutation tests still apply.
- **R7b's conditions:** all three are met: the counter now sums the real `reused_existing_count` values, a project-object test case exists, and the self-test hash, manifest and ZIP are updated.

## 3. O1, O4 and the archived R7a and R7b

| Item | Status | Evidence |
|---|---|---|
| **O1** UUID label | CLOSED | `main.tex:1206`, the PDF and `reviews/README.md:26` say "opaque Antigravity producer-session UUID" quoted in R1b; "Codex session UUID" has 0 hits |
| **O4** review archive wording | CLOSED | `main.tex:845`, `:1206`, `:1235`, `reviews/README.md:3` and `AI_DISCLOSURE` line 45 say all 18 reviews through Round 7b are under `reviews/` and that Round 8 notes go in the release notes; the PDF carries the same text |
| Review count | Consistent | 18 report files plus the README; 18 table rows in both `reviews/README.md` and the paper's catalogue |
| Archived R7a | Consistent | Equals my original output minus the 8-line CLI banner, with CRLF normalized to LF; verdict and counts match the README and `main.tex:1231` |
| Archived R7b | Consistent (author-stated verbatim) | Verdict MINOR REVISION, 0 B, 0 M, single item `R7-m1`, 4/4 driver, 14/14 validator and 38 pages, all matching the README row and `main.tex:1232`; no original on this host to compare |
| Stale references | None | 0 hits outside `reviews/` for the R7 hashes (`32fa8cbb`, `3b24c728`, `97e9a4ce`, `64c71f28`) or "16 reviews" |
| Metadata | Consistent | Version 2.1.0 and date 2026-11-28 in both `.zenodo.json` and `CITATION.cff` |

## Optional note (no bundle change needed)

- **Stale summary file.** The clean-directory guard does not cover an old `PHASE_C_REPLAY_SUMMARY.json`. If a run then fails hard, the driver exits 1 with a traceback but the old summary stays in place. The driver never reports PASS in that case, so this is cosmetic; a line in the release notes is enough if you want to mention it.

## Disclosures

- **Conflict of interest.** I am a Claude model; R5a, R6a and R7a were Claude reports, and the bundle contains Claude-authored components.
- **Not verified.**
  - Nothing was recompiled: this host has no Lean toolchain or upstream archive.
  - The PDF was checked by text extraction and stream positions, not rendered visually.
  - DOIs and the git state were not examined.
- **Read-only compliance.**
  - All scripts, extractions and test outputs live under `%TEMP%\r8_check_20261128`.
  - The project tree holds 509 files; none changed in size or timestamp during this check, and the ZIP hash is unchanged.
  - I did not write to the empty `reviews_v21\R8a_Claude_Fable_v21_FinalConfirm.md`.
