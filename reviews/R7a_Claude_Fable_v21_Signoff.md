# R7a sign-off report: Release v2.1.0 (bundle `32fa8cbb…51741ae1`)

## Verdict: ACCEPT

Every R6a item (N1–N8) and every R6b item (R6-M1, R6-M2 A–D, R6-m1–m3) is closed. No Blocking, Major or required Minor issue remains. Four optional notes are listed at the end; none requires touching the frozen bundle, so the verified hashes stay valid for the commit and tag.

## 1. Bundle integrity (all recomputed)

| Check | Result |
|---|---|
| ZIP SHA-256 | `32fa8cbbd9c715e060b98799c7ea4fbc937c10061413f677a0ea227051741ae1`, matches |
| ZIP entries | 221 files, no duplicates, `testzip` clean, no unsafe paths |
| ZIP against tree | Byte-identical to `github_zenodo_release/` (excluding `.git`) |
| `SHA256SUMS.txt` | 220 entries, 220/220 verify; only the manifest itself is unlisted |
| JSON | 64/64 strict (no BOM, no duplicate keys, no NaN/Infinity) |
| Linux handover | 34 files, byte-identical to `colleague_handover_20261127/01_default_replay/`; internal sums 33/33, result sums 24/24 |
| Privacy | 0 hits for user name, `C:\Users\…`, `/home/…`, IPs, MACs, host names, private e-mail or tokens, including inflated PDF streams |
| Disclosed residuals | `D:\CodexWork`, the R1b UUID and `(dev01)` remain, all documented |
| Bundle tools | `--verify-bundle` gives `BUNDLE_VERIFIED` (220 cross-checks); the redaction check gives `REDACTION_VERIFIED` (7 receipts, 53 paths); `reproduce_lean4.py --dry-run` exits 0; `bash -n` on the Linux runner exits 0 (0 CR) |
| `main.tex` | SHA-256 `64c71f28…486c929c`; 0 non-ASCII bytes, 0 CR; 53 labels, 0 duplicates, 0 undefined refs; 27/27 bibitems cited |
| `main.pdf` | SHA-256 `97e9a4ce…4660454f`; 38 pages, 0 `??`; all revised phrases present, old wording absent |
| PDF layout | Not rendered (no renderer on this host). Text positions parsed from the content streams stay inside the margins on all 38 pages, with the footer lowest on each |
| v2.0.0 preservation | 66/66 `lean/` files, 44/44 receipts and 3/3 patch files are blob-identical to tag `v2.0.0`; only the 12 expected files changed, 65 are new |

## 2. Execution tests of `tools/live_cuts/phaseC_clean_replay.py`

I ran the unmodified shipped file (SHA-256 `3b24c728…d115af6d`, equal to `script_sha256` in `PHASE_C_DRIVER_SELF_TEST.json`) as a real subprocess in a temp directory.

Two components were stand-ins, because this host has neither Lean nor the 94 GB archive:
- **Frontend:** a mock `SliceFrontendV2` executable that writes `.olean` files and emits the bundled baseline audits.
- **Source step:** a stub for `run_live_cuts_repro.py --stage`, driven by the real 897-module TSV.

So the tests cover the driver's control logic, not Lean compilation.

| Case | Exit | Status | Observed |
|---|---|---|---|
| Clean positive | 0 | `PHASE_C_ALL_STAGES_PASS` | 152 chunk calls (2+83+67), all with force-rebuild on; 3 final calls; 900-row and 4-row TSVs with the bundled TSVs' header and reference columns; 3 audit copies |
| Corrupted audit, R6b's exact triple (extra axiom, `absent_landmarks_count=0`, `total_reachable_constants=1`) | 1 | `PHASE_C_VALIDATION_FAILED` | 4 errors, identical to the bundled self-test |
| Stage 3 `accepted=false` | 1 | `PHASE_C_VALIDATION_FAILED` | 1 error |
| Stage 2 landmark flipped | 1 | `PHASE_C_VALIDATION_FAILED` | 1 error |
| One pre-existing `s_0165.olean`, no `--resume` | 1 | refused | 0 frontend calls |
| R6b scenario: all 7+897 archive objects pre-populated, no `--resume` | 1 | refused | 0 frontend calls |
| Only a project `.olean` pre-existing | 1 | refused | 0 frontend calls |
| `--resume`, fully pre-populated | 0 | `PHASE_C_ALL_STAGES_PASS_RESUMED` | 0 archive calls, 3 final calls; objects recorded with path, size and SHA-256 (one spot-checked) |
| `--resume`, 100 objects pre-existing | 0 | `PHASE_C_ALL_STAGES_PASS_RESUMED` | 100 reused, 797 compiled |
| `--resume` on an empty directory | 0 | `PHASE_C_ALL_STAGES_PASS` | `resume_flag: true` recorded, nothing reused |
| Frontend exits 0 but one project `.olean` missing | 1 | `PHASE_C_VALIDATION_FAILED` | 3 "missing" errors |
| Frontend writes no audit (fresh directory) | 1 | hard error | fails closed |
| Final stage returns non-zero | 1 | hard error | fails closed |
| One verbatim archive `.olean` missing | 1 | hard error | fails closed |

In-memory tests of `validate_stage_audit()`:
- **Mutations:** 123 across the three stages, covering `main_module`, `accepted`, axiom sets, every exact BFS field, landmark flips, and missing entries or keys. All 123 were rejected.
- **Baselines:** all three carry every validated field, so no check is vacuous.
- **Historical receipt:** the audits embedded in the archived `PHASE_C_REPLAY_SUMMARY.json` pass the hardened validator with 0 errors. The three `phaseC_stage{1,2,3}_CutClosedRH.audit.json` files are byte-identical to the v2.0.0 baselines.

## 3. Disposition of R6a and R6b items

| Item | Status | Evidence |
|---|---|---|
| **R6-M1 / N4** causal claim | CLOSED | 0 hits outside `reviews/` for "rules out thread-count nondeterminism" or "localizes the 372". `main.tex:104` and `:871`, `README.md:13`, `AI_DISCLOSURE` §3, `patches/live_cuts/README.md:25` and the receipts README now say the control shows repeatability of one standalone P\|F module at 1 and 4 threads, supports batch state as a hypothesis, and leaves the 372 differences (346 cm, batch against batch) unproven. `README.md:20` carries the "rather than a byte-reproducibility oracle" clause. `.zenodo.json` mentions only "a single-module s_0165 control". Recomputed from the TSVs: 469/495, 56/402, 3/3 = 528/900, and 4/4; first mismatch is index 165. |
| **R6-M2 A** validation before PASS | CLOSED | See section 2: R6b's own negative test now exits 1. |
| **R6-M2 B** TSVs written | CLOSED | Both TSVs and the mismatch fields are written; the schema matches the archived TSVs. |
| **R6-M2 C** clean versus resume | CLOSED | Refusal without `--resume`, distinct `_RESUMED` status with it. Reused objects are hashed and recorded, not origin-verified (note O3). |
| **R6-M2 D / N3** historical versus portable producer | CLOSED | The docstring, receipts README, `patches/live_cuts/README.md:30`, `README.md:21` and `main.tex:871` all describe a relocated, hardened reference driver verified by synthetic tests, not re-run end to end. The historical summary keeps its original schema. The workstation script and its post-comparison step are identified, not bundled. |
| **N1** leanchecker timings | CLOSED | Linux TSV: 19 modules at 54.03–62.28 s; five at 15.4, 17.4, 17.5, 27.1 and 37.5 s. `main.tex:879`, the PDF and `run_linux_clean_replay.sh:5-6` say "19 of 24" and "15–38 s on the other five". |
| **N2** AI-systems table | CLOSED | Lines 19–22 now cover the v2.1.0 replays, the `s_0165` control, runner fixes, R5a–R6b and the collaborator credit, matching paper §7.2. |
| **R6-m1** wall-time attribution | CLOSED | Stage fields sum to 72,823.24 s; `total_wall_sec` is 75,891.05 s; residual 3,067.81 s. The paper and receipts README label the 1,620 s / 1,447.81 s split as author-reported. |
| **R6-m2** `(dev01)` | CLOSED | Pack preserved byte-identically; the Linux README line 3 and Appendix C explain the comment and no longer claim zero host identifiers. |
| **R6-m3 / N8** closure wording, counts | CLOSED | `reviews/README.md` separates "verified closed in R6a/R6b" from "author-revised for R7"; `main.tex:1206` says "author-revised prior to Round 7 verification". 16 reviews, 221 entries, 220 sums; no stale counts found. |
| **N5** elan proxy test scope | CLOSED | Receipts README and `main.tex:877` call it a mocked-layout test and point to R6b's real-elan check. |
| **N6** UUID in R1b | CLOSED | Documented in `reviews/README.md` and Appendix C (label nit: O1). |
| **N7** R5b verbatim | CLOSED (author-stated) | README explains the concise format. No R5b original exists on this host to compare. |
| R6 archiving | CLOSED | Archived R6a equals the original minus exactly the 8-line CLI banner, which contained a local user path. |

## 4. Optional notes (none requires a bundle change)

- **O1. UUID label.** `main.tex:1206` and `reviews/README.md` call `336a26df-…` a "Codex session UUID". R1b line 149 shows it inside `%USERPROFILE%/.gemini/antigravity/brain/…`, so it is the Antigravity producer-session directory quoted by the Codex report. It is non-identifying either way.
- **O2. Stale audit file.** The clean-directory guard covers `.olean` targets only. With a stale `stageN/CutClosedRH.audit.json` and a frontend that exits 0 without writing an audit, the driver reported PASS. The shipped `SliceFrontendV2.lean` (lines 262–276) always writes the audit or throws, so this needs a substituted frontend.
- **O3. Resume counter.** `preexisting_oleans_reused_total` includes pre-existing project `.olean` files, which the final stages force-rebuild. My run reported 914 where 904 were actually reused. The error is on the conservative side.
- **O4. R7 reports.** `main.tex:846` says all pre-release AI reviews are archived under `reviews/`, and Appendix C mentions Round 7. The R7 reports cannot be inside the bundle they verify. Attaching them as separate release assets, or naming them in the Zenodo description, covers this without changing any hash.

## Disclosures

- **Conflict of interest.** I am a Claude model, and R5a and R6a were Claude reports. The bundle contains Claude-authored components.
- **Not verified.**
  - Nothing was recompiled: this host has no Lean toolchain or upstream archive available to me.
  - Replay-side hashes, timings and the "no cached `.olean` reuse" statement for the historical Phase C run are as reported by the author. The 17.3 h stage times and 372 differing objects are consistent with it.
  - DOIs were not checked.
- **Read-only compliance.**
  - All scripts, extractions and test outputs live under `%TEMP%\r7audit.akX6u1`, outside the project tree.
  - The project tree holds 505 files and none was modified by this audit; the ZIP hash is unchanged.
  - `.git/index` still has mtime 12:00:25. The only git command was a lock-free `ls-tree` on tag `v2.0.0`.
  - HEAD and the only tag are still `v2.0.0`, as planned.
