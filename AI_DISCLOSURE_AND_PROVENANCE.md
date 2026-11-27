# Pure-AI Disclosure and Research Provenance (`v2.0.0`)

**Manuscript Title:** Auditing the Principal-Character Cone of Alpöge's Lean Proof of the Riemann Hypothesis  
**Author (Direction & Supervision):** Robert Kadlec, Masaryk University, Brno, Czech Republic (ORCID: `0009-0003-9245-8130`, `kadlecr@mail.muni.cz`)  
**Date:** November 27, 2026  
**Artifact DOI (Zenodo `v2.0.0`):** `10.5281/zenodo.24584643` (under all-versions concept DOI `10.5281/zenodo.24555198`, superseding `v1.0.0` `10.5281/zenodo.24555199` and `v1.1.0` `10.5281/zenodo.24558569`)  
**License:** CC BY 4.0 (manuscript and documentation); Apache License 2.0 (original Lean 4 formalizations, native Lean tools, C libraries, and Python scripts, subject to `NOTICE` carving out short upstream `79c751e0` diff-context and adapted excerpts).

---

## 1. Nature of Pure-AI Execution and Human Authorial Responsibility

This work reports **pure AI-generated research** directed, scoped, and supervised by the human author (**Robert Kadlec**, Masaryk University, Brno, Czech Republic), who accepts full authorial responsibility for the published manuscript, claims, and references. It forms part of a broader research project investigating the respective competencies of humans and large language models. No mathematical derivation, Lean 4 module, DAG/kernel audit script, numerical computation, or paragraph of manuscript prose was manually written by the human author; all technical execution and pre-release auditing were executed across four AI systems operating with role separation on a single `32 GB` Windows workstation plus independent web review, keeping Levent Alpöge's pinned upstream archive (`leanprover-community/riemann-hypothesis`, commit `79c751e0b0a5ea3bbfc20198c852fa85f28661e6`) strictly read-only.

### Contributing AI Systems

| AI System | Model / Build | Concrete Technical & Audit Roles |
|---|---|---|
| **Antigravity / Gemini** | `Gemini 4 Neon` | Built the `1,264,848`-node DAG & Lengauer–Tarjan pipeline, `SliceFrontendV2` zero-commit orchestration, `LeanXRayDump`, verification/packaging harnesses (`verify_lean5.py`, `reproduce_lean4.py`, `run_live_cuts_repro.py`), `12` archive-free Lean `4.33.1` modules + `7` pure-Mathlib support modules, manuscript synthesis, `v2.0.0` audit-first restructuring and reproducibility-pack bundling, and Tectonic/Zenodo/Hexagon packaging. |
| **OpenAI Codex** | `gpt-6.1-terra` / `gpt-6.2-astra` (`codex-cli 0.171`) | Authored the `27`-file principal-character project layer (`lean/project_layer/`), performed independent edge/cut audits, identified key prior art (`Jaswal`, `Slijepčević`, `Kozma–Oravecz`), derived sub-polynomial/superoscillation analyses and FLINT/Arb frontier checks, drafted initial Case Studies I–II, and performed Round 1b non-self-auditing review. |
| **OpenAI ChatGPT (Web)** | `6 Pro -> Latest` (`4/4`; `R1c` unlogged ID) | Conducted independent non-Claude pre-release reviews (Rounds `R1c`, `R2c`, `R3b`, and `R4b`), identifying Moser (1953), exact closed-form Cramér threshold `sigma_rate(delta)`, Miller–Stanton (2018), Kaczorowski–Pintz (1986/1987), Appendix calibration/signatures tables, and auditing all Claude-authored components without COI. |
| **Anthropic Claude Code** | `sonnet-5-5` / `opus` / `fable` (`claude-cli 2.1.332`) | Conducted the A1–A3 archive autopsies (`ClaudeAutopsy`), authored `KLevelChainIIArcs.lean`, `133` FLINT `PhiData` SNF runs, `CertificateGroundingFamP.lean`, POSIX `ReadonlyArchive_portable.c`, `PrincipalizationCertRepro.lean`, the Stage-3 Stickelberger bypass (`PrincipalThmBcOne.lean`), post-PFCM closure autopsy (`next_live_cuts_closures.json`), refined-DAG Mathlib extraction scanner (`mathlib_extraction_scanner.py`), and deep pre-release verification audits (`R1a`, `R2a`, `R2b`, `R3a`, `R4a`) with declared COI on Claude-authored components. |

---

## 2. Deterministic Verification and Complete Release Inventory (`v2.0.0`)

No LLM output is treated as proof:
1. **Three independent kernel lineages (five checker runs) on `14` archive-free modules (`8,066` L, `147` targets):** `lean 4.33.1` + `leanchecker 4.33.1` (Lean C++ kernel), `con-leche --verified` (Lean 4) + `con-ron --verified` (Rust port; Lean `v4.36.0` binaries matching Sutherland's verification page), and `nanoda_bin` (independent Rust kernel with `unpermitted_axiom_hard_error: true`, whitelist `[propext, Classical.choice, Quot.sound]`), consuming one shared export from `lean4export` (commit `15f6055`, export format `3.1.0`).
2. **All `65` staged `.lean` files (`19,547` lines) under `lean/`** pass comment-stripped static scans with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `ofReduceBool`, and `0` `trustCompiler`:
   - `lean/core/` (`8` files, `5,670` L, `103` targets), `lean/companion/` (`6` files, `2,396` L, `44` targets), `lean/support/` (`7` files, `5,976` L), `lean/project_layer/` (`27` files, `2,550` L), `lean/archive_linked/` (`14` files, `2,868` L: `CertificateGrounding`, `5` `ClaudeAutopsy`, and all `8` Stage 1–3 live-cut sources), and `lean/checker_diagnostics/` (`3` files, `87` L).
3. **Full live-cut auditability (`v2.0.0`):** In addition to all `42` strict-JSON receipts (`0` `sorryAx`), release `v2.0.0` bundles the complete `27`-file author project layer (`18` in `hSup` import closure + `9` auxiliary/bridge), exact `5`-file unified archive diffs vs. `79c751e0` (`+2/-50` lines across `5` of `175,181` files), the ordered `897`-module list (LF & CRLF digests), per-object `.olean` SHA-256 manifests covering all `900` Stage-2 + `4` Stage-3 compiled cut objects (`stage2_900_oleans_sha256.tsv`, `stage3_4_oleans_sha256.tsv`), `SliceFrontendV2.lean`, `run_live_cuts_repro.py`, and `mathlib_extraction_scanner.py`.

---

## 3. Explicit Epistemic Boundaries

- **Tier `(A*, reported)` for live cuts:** Although `v2.0.0` bundles the entire project layer, unified archive patches, and per-object `.olean` SHA-256 manifests (`25/32` receipt `source_sha256` hashes match directly and `7/32` reproduce via the Stage-1 patch [2 modified, 5 untouched] after LF->CRLF conversion), full live replay still requires fetching the external `94 GB` upstream archive `79c751e0` and generating the local `ModuleSetup` JSON map and has not yet been re-executed on an independent clean machine.
- **Conditional GRH transfers & Dedekind bridge:** `PositiveLFunctionData` records are constructed unconditionally in Lean `4.33.1`; GRH transfers on the open critical strip are conditional on cofinal one-sided `lambda`-windows, zero symmetry, and primitivity; Dedekind identifications are external to Mathlib.
- **Interface reduction (`AlpogeHumanCore`):** The `12` theorems in `RHAndSharpPrimes` are interface reductions from an RH-equivalent `PrincipalArithmeticEngine S` record (`0/60` `TextbookSchema` projections in the archive-free layer), not standalone proofs of RH.
- **Sub-polynomial windows:** The unattained-supremum case and the regime `W(U)/log U -> inf, W(U)/U -> 0` for `zeta(s)` remain open beyond finite constant-coefficient trigonometric polynomials.
- **Mathlib extraction scan:** Declaration-DAG modularity is a necessary filter, not a standalone Lake compilation guarantee (headers, notations, attributes, and `import Mathlib` cleanup remain open).
- **Peer review:** All `12` pre-release AI reviews (`R1a–R4c`, including the two PDF-only Claude.ai reviews `R3c` and `R4c`) reside under `reviews/`; formal journal peer review has not yet been performed.
