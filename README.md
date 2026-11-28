# Auditing the Principal-Character Cone of Alpöge's Lean Proof of the Riemann Hypothesis

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24555198.svg)](https://doi.org/10.5281/zenodo.24555198)
[![License: Apache-2.0](https://img.shields.io/badge/Code_License-Apache--2.0-blue.svg)](./LICENSE)
[![License: CC BY 4.0](https://img.shields.io/badge/Manuscript_License-CC_BY_4.0-lightgrey.svg)](./LICENSE-CC-BY-4.0.txt)
[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-purple.svg)](https://leanprover.github.io/)
[![Three Kernels](https://img.shields.io/badge/Verified-3_Kernels_(5_Runs)-brightgreen.svg)](./receipts/five_kernel/)

**Release:** `v2.2.0` — archived under all-versions Zenodo concept DOI [`10.5281/zenodo.24555198`](https://doi.org/10.5281/zenodo.24555198) (supersedes published Zenodo deposits `v1.0.0` [`10.5281/zenodo.24555199`](https://doi.org/10.5281/zenodo.24555199) and `v1.1.0` [`10.5281/zenodo.24558569`](https://doi.org/10.5281/zenodo.24558569), and subsumes the GitHub-tagged milestones `v2.0.0` and `v2.1.0` [commit `f847791`] at [`Ikaro2023/alpoge-rh-principal-audit`](https://github.com/Ikaro2023/alpoge-rh-principal-audit))  
**Author (Direction & Supervision):** Robert Kadlec, Masaryk University, Brno, Czech Republic ([ORCID 0009-0003-9245-8130](https://orcid.org/0009-0003-9245-8130), `kadlecr@mail.muni.cz`)  
**Research provenance:** Pure AI-generated research directed and supervised by the author, who scoped the project and accepts full authorial responsibility for the published manuscript, claims, and references. All technical work and pre-release auditing were executed by four AI systems (Antigravity/Gemini `Gemini 4 Neon`, OpenAI Codex `gpt-6.1-terra`/`gpt-6.2-astra`, OpenAI ChatGPT Web `6 Pro -> Latest` `4/4`/`Výkon`, and Anthropic Claude Code `sonnet-5-5`/`opus`/`fable`; see [`AI_DISCLOSURE_AND_PROVENANCE.md`](./AI_DISCLOSURE_AND_PROVENANCE.md) and [`reviews/`](./reviews/)). **Formal journal peer review has not yet been performed.**

This unified `v2.2.0` release combines the full verified `v2.1.0` independent-Linux and end-to-end workstation replay pack with all `v2.2.0` scientific and formalization upgrades:
- **Independent clean-machine Linux audit (`receipts/independent_linux_20261127/`)** of all `24/24` baseline `v2.0.0` standalone modules (Ubuntu 26.04.1 LTS, `49m 55s` default runner, peak `12.07 GiB`, `0` OOM, `151/151` targets + `1,712` constants standard axioms only, Stage 1–3 source reconstruction `897/897` `PASS`) and **`24/24` cross-platform byte-identical `.olean` files** versus Windows.
- **Complete workstation replays (`receipts/v2_1_replay_20261127/` & `receipts/v2_2_replay_20261128/`):** End-to-end from-scratch patch-driven Stage 1–3 live rebuilds against read-only `79c751e0` (`75,891 s` wall time, exact constant-for-constant audit reproduction, `528/900` Stage-2 [`469/495` `P|F`, `56/402` `cm`, `3/3` project] and `4/4` Stage-3 per-object `.olean` matches, plus single-module `s_0165` control and hardened `phaseC_clean_replay.py` with 6/6 self-tests), full `D1–D4` replays, and a clean live execution of the shipped `v2.2.0` `reproduce_lean4.py --external-check` across all **`31/31` standalone modules (`21/21` three-kernel exports, `252/252` receipt targets with `pp.fullNames=true`)**.
- **`72` staged Lean `4.33.1` source files (`22,674` lines)** under `lean/` (`0` `sorry`, `0` custom axioms, `0` `native_decide`):
  - `lean/core/` (**8 files, `5,670` lines, `103` targets**) + `lean/companion/` (**6 files, `2,396` lines, `44` targets**) + `lean/upgrades/` (**7 files, `3,127` lines, `101` targets**: `SubPolySuperoscSeries` [`1,676` L], `PostRHAbelianClosure` [`743` L], and the 5-module `T6` non-abelian Rankin–Selberg suite `T6Growth`, `T6Coefficients`, `T6LocalEuler`, `T6Rankin`, `PostRHNonAbelianFrontier` [`708` L]) + `lean/support/` (**7 files, `5,976` lines**): Complete standalone three-kernel (five-run) archive-free suite (**`21` primary modules [`11,193` L], `248` primary Tier-(A) targets, `4,732,546,928` B across `21` exports [`18` primary + `3` diagnostic]**).
  - `lean/project_layer/` (**27 files, `2,550` lines**: `18` in the transitive import closure of `PrincipalSupply.hSup` + `9` auxiliary/bridge files) atop pinned `79c751e0b0a5ea3bbfc20198c852fa85f28661e6`.
  - `lean/archive_linked/` (**14 files, `2,868` lines**): `CertificateGrounding.lean`, five `ClaudeAutopsy` files, and all `8` Stage 1–3 live-cut project sources.
  - `lean/checker_diagnostics/` (**3 files, `87` lines**): Two five-checker controls plus minimal reflexive-inductive `con-leche` reproducer `PrincipalizationCertRepro.lean`.
- **`v2.2.0` empirical audits, extracted Mathlib builds & Lean `4.35.0` bridge (`receipts/v2_2_upgrades/` & `tools/grh_compact_bridge/`):**
  - Retrospective `60`-cluster, `16`-dead-leaf, `27`-landmark, and `6`-wrapper audit against `lsernau/grh-lean@72fead10` (`15` survive / `21` substituted / `24` absent; cross-platform pure-LF `tools/audit_60_clusters_vs_condensed.py` -> `cluster_60_vs_condensed_cert.json` `9bec722793bf3473` + `4/4` negative self-test `audit_60_negative_self_test.json` `6badf9bbaa5f3486`).
  - Content-tied schema-v2 workstation compilation receipt for `89/89` verbatim `79c751e0` extracted upstream archive modules (`17,435` lines, `0` header edits, `0` external archive imports: `SaturationByPowers` `1/1`, `FunctionField` `12/12`, `RoS_Foundations` `20/20`, `TateCohomology` `56/56`; `23/23` `leanchecker` PASS; `STANDALONE_EXTRACT_BUILD_RECEIPT.json` `f140f722a3a5fea6`, Tier `(B)`, reported workstation build; relocatable runner `tools/reproduce_standalone_extracts.py`), plus `blueprint_psi1/` (`60` clusters, `145` leaves, `5` chokepoints, pure LF), `grh/src/Lib/` reusability audit (`LSERNAU_LIB_USABILITY_AUDIT.md`), and `MATHLIB_PR_MASTER_ROADMAP.md`.
  - Exact Python/FLINT certificate for conductor-23 `f_23 = eta(z)eta(23z)` and Ramanujan `Delta` (`tools/verify_f23_and_delta.py` -> `verify_f23_and_delta_receipt.json` `04f7f0b6c00e8c63`, `1,229` primes, `1,280` prime powers, `status: "PASS"`, byte-exact on `python-flint 0.9.0` / `FLINT 3.6.0`) + `NONABELIAN_S3_HECKE_BLUEPRINT.md`.
  - Uncompiled `77`-line Apache-2.0 Lean `4.35.0` bridge template (`tools/grh_compact_bridge/PostRHUnconditionalCompact.lean`, valid Lean 4 import order, explicit three-part theorem signature, complete `12`-module port list).
- **Explicit open verification items:** Independent external-machine Linux `--auto-external`, clean-machine Linux replay of the `7` new `v2.2.0` upgrade modules, cross-archive Lean `4.35.0` compilation of `PostRHUnconditionalCompact.lean` / `ArchiveSurface` against `lsernau/grh-lean/grh-compact/src/Main.lean` (`T6-M1`), and independent stock-Lake `C4b` Stage 1–3 rebuilds remain open.

---

## Core Findings & Summary Table

| Section | Core Result | Footprint | Tier |
|---|---|---|---|
| **§2 Anatomy, Autopsies & Interface** | `1,264,848`-decl DAG map, Lengauer–Tarjan chokepoints, exact `194 -> 60` leaf partition, A1–A3 autopsies (Hironaka redundancy in `79c751e0`, `K=2` words, rank barrier `m >= 4 x^{1/2-3eps}`), `AlpogeHumanCore` interface decompression | `6` archive-linked mods + `5` clean three-kernel mods (`26` targets) | **(A\*)/(B)/(A)** |
| **§3 Live Zero-Commit Cuts, Stickelberger & `lsernau/grh-lean`** | Zero-archive-edit Stickelberger elimination at `psi = 1` (`deg = 1`); 5-file archive diff (`+2/-50` L) across `897` recompiled archive modules; `27/27` landmarks absent, `-4,084` decls vs. Stage 1; `60`-cluster comparison vs. `lsernau/grh-lean` (`15/21/24`) | `3` live `addDeclCore` runs exit `0` + Phase C replay; `cluster_60` cert | **(A\*, rep.)/(B)/(C)** |
| **§4 Mathlib Extraction Map & Standalone Builds** | R1/R2 lazy-lemma refinement (`7 -> 0` not-covered); `14` zero-external-archive-dep subgraphs (`13` non-nested, `5,343` decls); Hironaka (`10,308` decls, `499` mods) has `1` external dep (`806` B); `89/89` verbatim standalone builds + `grh/src/Lib/` audit | Refined-DAG scan + `89/89` `lean` / `23/23` `leanchecker` (rep.) + `blueprint_psi1` | **(B, rep.)/(C)** |
| **§5 Case Study 1: Moser Host & `K`-Level Lifting** | Fixed-base (`B = 4Ld`) Moser variant for signed `NoRel` with explicit `C = 12` (vs. archive `C = 32`, Tier C); `K`-level CRT lift (`varpi^{(K-1)d}`); all-`K` SNF of `Lambda_K`; `R`-general Chain II arcs | `3` pure-Mathlib mods (`1,325` L, `37` targets), `5/5` runs exit `0` + `133` FLINT SNF runs | **(A)/(C)** |
| **§6 Case Study 2: Positive `L`-Windows, Post-RH & Sub-Poly** | Arbitrary-pole (`m >= 1`) Landau engine, Cramér threshold (`-> 9/4`), unconditional records + conditional post-GRH closure (`PostRHAbelianClosure`), 5-module non-abelian `S_3`/`Delta` Rankin–Selberg frontier (`T6`), Tier-(A) inductive superoscillation series (`SubPolySuperoscSeries`) & Kozma–Oravecz (`W < pi * sum 1/lambda_j`) | `13` archive-free mods (`8,887` L, `185` targets), `5/5` runs exit `0` + exact FLINT cert | **(A)/(B)/(C)** |

---

## Quick Verification Commands

```bash
# 1. Verify bundled live-cut patches, 27-file project layer, 897-module list, and 900+4 .olean SHA manifests
#    (requires Python 3.10+ only, zero external downloads):
python -B tools/live_cuts/run_live_cuts_repro.py --verify-bundle
python -B tools/verify_receipt_redaction.py

# 2. Preview or run the standalone archive-free Lean 4.33.1 suite (all 31 modules, 252 targets;
#    or pass --baseline-only for the 24 baseline v2.0.0 modules / 151 targets):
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
