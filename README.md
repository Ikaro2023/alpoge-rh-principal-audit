# Auditing the Principal-Character Cone of Alpöge's Lean Proof of the Riemann Hypothesis

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24555198.svg)](https://doi.org/10.5281/zenodo.24555198)
[![License: Apache-2.0](https://img.shields.io/badge/Code_License-Apache--2.0-blue.svg)](./LICENSE)
[![License: CC BY 4.0](https://img.shields.io/badge/Manuscript_License-CC_BY_4.0-lightgrey.svg)](./LICENSE-CC-BY-4.0.txt)
[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-purple.svg)](https://leanprover.github.io/)
[![Three Kernels](https://img.shields.io/badge/Verified-3_Kernels_(5_Runs)-brightgreen.svg)](./receipts/five_kernel/)

**Release:** `v2.1.0` — archived under all-versions Zenodo concept DOI [`10.5281/zenodo.24555198`](https://doi.org/10.5281/zenodo.24555198) (supersedes `v1.0.0` [`10.5281/zenodo.24555199`](https://doi.org/10.5281/zenodo.24555199), `v1.1.0` [`10.5281/zenodo.24558569`](https://doi.org/10.5281/zenodo.24558569), and `v2.0.0` [`10.5281/zenodo.24584643`](https://doi.org/10.5281/zenodo.24584643))  
**Author (Direction & Supervision):** Robert Kadlec, Masaryk University, Brno, Czech Republic ([ORCID 0009-0003-9245-8130](https://orcid.org/0009-0003-9245-8130), `kadlecr@mail.muni.cz`)  
**Research provenance:** Pure AI-generated research directed and supervised by the author, who scoped the project and accepts full authorial responsibility for the published manuscript, claims, and references. All technical work and pre-release auditing were executed by four AI systems (Antigravity/Gemini `Gemini 4 Neon`, OpenAI Codex `gpt-6.1-terra`/`gpt-6.2-astra`, OpenAI ChatGPT Web `6 Pro -> Latest` `4/4`, and Anthropic Claude Code `sonnet-5-5`/`opus`/`fable`; see [`AI_DISCLOSURE_AND_PROVENANCE.md`](./AI_DISCLOSURE_AND_PROVENANCE.md) and [`reviews/`](./reviews/)). **Formal journal peer review has not yet been performed.**

This `v2.1.0` release builds on `v2.0.0` by incorporating an **independent clean-machine Linux verification** of the default archive-free suite and Stage 1–3 source reconstruction (Ubuntu 26.04.1 LTS, `24/24` archive-free modules `PASS` in `49m 55s` default runner, peak `12.07 GiB`, `0` OOM; separate exhaustive axiom audit across `151/151` targets + `1,712` constants standard axioms only; Stage 1–3 source reconstruction `PASS` against `79c751e0`; complete `01_default_replay/` pack bundled under `receipts/independent_linux_20261127/`), a **clean three-kernel Windows replay using the shipped `v2.1.0` runner** (`14/14` exports byte- and SHA-256-identical, `151/151` targets standard axioms only, **`24/24` cross-platform byte-identical `.olean` files** between Linux and Windows), full **computational and structural receipt replays (D1–D4 `ALL_PASS`)**, a **clean patch-driven workstation live replay of Stages 1–3** against the read-only `94 GB` upstream archive `79c751e0` (`75,891 s` wall time, exact constant-for-constant reproduction, `528/900` Stage-2 [`469/495` `P|F`, `56/402` `cm`, `3/3` project] and `4/4` Stage-3 per-object `.olean` SHA-256 matches, plus a single-module `s_0165` control supporting multi-module batch state inside `SliceFrontendV2` as a plausible hypothesis while leaving the general cause of all `372` archive-level differences unproven), and **six runner and documentation fixes** discovered during the Linux and R5 audits (an independent external-machine Linux `--auto-external` run and independent stock-Lake `C4b` Stage 1–3 rebuild remain open verification items):
- **`65` staged Lean `4.33.1` source files (`19,547` lines)** under `lean/` (`0` `sorry`, `0` custom axioms, `0` `native_decide`):
  - `lean/project_layer/` (**27 files, `2,550` lines**: `18` in the transitive import closure of `PrincipalSupply.hSup` + `9` auxiliary/bridge files): Author project layer (`PrincipalSupply`, `PrincipalDirect`, `PrincipalCounts`, `PrincipalLog`, `PrincipalSelmer`, `PrincipalHost`, `PrincipalVWinIII`, `Reduction`, `ArchivePrincipal`, `WindowToSupply`, `WindowTransport`, etc.) built atop pinned upstream commit `79c751e0b0a5ea3bbfc20198c852fa85f28661e6`.
  - `lean/archive_linked/` (**14 files, `2,868` lines**): `CertificateGrounding.lean`, five `ClaudeAutopsy` files, and **all 8 Stage 1–3 live-cut project sources** under `live_cuts/` (`PrincipalDirect_{P,PFCM,PFCM_Stick}.lean`, `PrincipalSupply_live.lean`, `CutClosedRH_{P,PFCM,PFCM_Stick}.lean`, `PrincipalThmBcOne.lean`), matching `25/32` receipt `source_sha256` digests directly (`18` Tier A/diagnostic + `7` Stage-2/3 entries), while the remaining `7/32` (`slice_frontend_receipt_P.json`) reproduce from `79c751e0` via the Stage-1 patch (`2` modified, `5` untouched) after LF->CRLF conversion.
  - `lean/core/` (**8 files, `5,670` lines, `103` targets**) + `lean/companion/` (**6 files, `2,396` lines, `44` targets**) + `lean/support/` (**7 files, `5,976` lines**): Complete standalone three-kernel (five-run) archive-free suite (`14` primary modules, `147` exported targets).
  - `lean/checker_diagnostics/` (**3 files, `87` lines**): Two five-checker controls plus minimal reflexive-inductive `con-leche` reproducer `PrincipalizationCertRepro.lean`.
- **`patches/live_cuts/`**: Minimal unified archive diffs against `79c751e0` (`stage1_P_archive_2files_vs_79c751e0.patch` and `stage2_PFCM_archive_5files_vs_79c751e0.patch`, touching only **5 of 175,181** upstream files, `+2/-50` lines total) + the ordered **`897`-module manifest** (`stage2_897_modules.tsv`) + step-by-step replay guide (`README.md`).
- **`receipts/`**: All `42` original `v2.0.0` strict-JSON verification, structural, and computational receipts **plus** per-object `.olean` provenance SHA-256 manifests (`900` Stage-2 + `4` Stage-3 objects; artifact provenance manifests rather than a batch-invariant byte-reproducibility oracle), the anonymized independent clean Linux verification receipts (`receipts/independent_linux_20261127/`), and the complete `v2.1.0` workstation replay receipts (`receipts/v2_1_replay_20261127/`).
- **`tools/` & `tools/live_cuts/`**: Relocatable runners (`reproduce_lean4.py`, `run_linux_clean_replay.sh`, `verify_receipt_redaction.py`, `verify_lean5.py`, `joint_multicut_bfs.py`, `probe_alpoge_frontiers.py`, `w4_superosc_density_check.py`), zero-commit C mapper (`ReadonlyArchive_portable.c`), `LeanXRayDump.lean`, exact producer `tools/live_cuts/SliceFrontendV2.lean` (distinct from earlier `tools/SliceFrontendV2_OSS.lean`), `run_live_cuts_repro.py`, hardened portable Phase C reference driver `phaseC_clean_replay.py` (derived from the workstation script; verified via synthetic positive/negative tests in `PHASE_C_DRIVER_SELF_TEST.json`), and `mathlib_extraction_scanner.py` (requires unbundled local DAG caches `dag_cache.npz`, `dag_names.tsv`, and `dominators_cache.npz` [int32 arrays `idom`, `dom_size`] + `numpy`).

---

## Core Findings & Summary Table

| Section | Core Result | Footprint | Tier |
|---|---|---|---|
| **§2 Anatomy, Autopsies & Interface** | `1,264,848`-decl DAG map, Lengauer–Tarjan chokepoints, exact `194 -> 60` leaf partition, A1–A3 autopsies (Hironaka leaves 1–2 redundancy, `K=2` word-predicate dichotomy, character-independent rank barrier `m >= 4 x^{1/2-3eps}`), `AlpogeHumanCore` interface decompression | `6` archive-linked mods + `5` clean three-kernel mods (`26` targets) | **(A\*)/(B)/(A)** |
| **§3 Live Zero-Commit Cuts & Stickelberger Bypass** | Zero-archive-edit Stickelberger elimination at `psi = 1` (`deg_ofChar_one : deg = 1`); minimal 5-file archive diff (`+2/-50` L) across `897` recompiled archive modules; `27/27` landmarks absent, `-4,084` `arch+proj` decls vs. Stage 1; full project layer, patches & `900+4` `.olean` SHA manifests bundled | `3` live `addDeclCore` runs exit `0` (`32/32` source SHAs accounted for) | **(A\*, rep.)** |
| **§4 Mathlib Extraction Map** | R1/R2 lazy-lemma refinement (`7 -> 0` uncapped not-covered); `14` zero-external-archive-dep subgraphs (`13` non-nested, `5,343` decls, `sorry=0, axiom=0`); Hironaka (`10,308` decls, `499` mods) has `1` external archive dep (`806` B) | Refined-DAG scan + relocatable `mathlib_extraction_scanner.py` | **(B)** |
| **§5 Case Study 1: Moser Host & `K`-Level Lifting** | Fixed-base (`B = 4Ld`) Moser construction for signed `NoRel` with explicit `C = 12` (vs. archive `C = 32`, Tier C; compared to Behrend `2.35 sqrt(log n)` vs. `9.99 sqrt(log n)` at `L=2`); `K`-level CRT lift (`varpi^{(K-1)d}`); all-`K` SNF of `Lambda_K` (specializing Miller–Stanton); `R`-general Chain II arcs | `3` pure-Mathlib mods (`1,325` L, `37` targets), `5/5` runs exit `0` + `133` FLINT SNF runs | **(A)/(C)** |
| **§6 Case Study 2: Positive `L`-Windows & Sub-Poly Barriers** | Arbitrary-pole (`m >= 1`) Landau engine, exact Cramér threshold (`-> 9/4`), unconditional records for `zeta`, `zeta L(chi_{-4})`, and `5` abelian products + conditional GRH; abstract one-sided Ingham, inductive superoscillation block series & pole-density transition, direct adaptation of Kozma–Oravecz (`W < pi * sum 1/lambda_j`) giving `O(log U)` & `O((log U)^2)` finite-band barriers | `6` archive-free mods (`5,760` L, `84` targets), `5/5` runs exit `0` | **(A)/(C)** |

---

## Quick Verification Commands

```bash
# 1. Verify bundled live-cut patches, 27-file project layer, 897-module list, and 900+4 .olean SHA manifests
#    (requires Python 3.10+ only, zero external downloads):
python -B tools/live_cuts/run_live_cuts_repro.py --verify-bundle

# 2. Preview or run the standalone archive-free Lean 4.33.1 suite (7 support + 8 core + 6 companion + 3 diagnostics):
#    (first fetch pinned Mathlib commit 0df444a3 via `lake exe cache get && lake build Mathlib`)
python -B tools/reproduce_lean4.py --packages-dir .lake/packages --dry-run
python -B tools/reproduce_lean4.py --packages-dir .lake/packages
```

For full Stage 1–3 live replay against an external clone of `leanprover-community/riemann-hypothesis@79c751e0`, see [`patches/live_cuts/README.md`](./patches/live_cuts/README.md). For preserved working-draft docstring errata across byte-frozen `.lean` files, see [`lean/archive_linked/README.md`](./lean/archive_linked/README.md).

---

## Citation & License

Cite [`CITATION.cff`](./CITATION.cff) alongside Levent Alpöge's Lean `4` formalization ([`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6), [`alpo.ge/remark.pdf`](https://alpo.ge/remark.pdf)).
- Original Lean 4, C, and Python code (`lean/`, `tools/`, `patches/`): **Apache License, Version 2.0** (`LICENSE`), subject to [`NOTICE`](./NOTICE) carving out short upstream diff-context and adapted excerpts from `79c751e0`.
- Manuscript (`paper/main.tex`, `paper/main.pdf`) and documentation (`*.md`): **Creative Commons Attribution 4.0 International (CC BY 4.0)** (`LICENSE-CC-BY-4.0.txt`).
