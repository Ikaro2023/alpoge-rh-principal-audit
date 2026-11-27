# Adversarial Referee Audit — Paper #2, v3 — Claude Code (`fable`, max effort), Round 2

**Object reviewed:** `paper/main.tex` (1,684 lines, SHA-256 `270cb35b…`), `paper/main.pdf` (35 pp., `801a51bd…`), `github_zenodo_release/` (git `ae01206`, tag `v1.0.0`, 94 tracked files), `zenodo_release_v1.0.0.zip` (`03daddc9…`, 94 members), `hexagon_submission/`.
**Date of audit:** 2026-11-26. **Mode:** read-only. This file is the only file written. No `lean`, `leanchecker`, `lake`, export checker or `SliceFrontend*` binary was run. All Python ran as `python -B -I` on inline scripts; `git` ran with `--no-optional-locks`. The tree was re-checked during the audit: `git status` clean, `.git/index` untouched (03:17:30), no `__pycache__`, `.pyc` or temporary file anywhere under the project.

---

## 0. Executive verdict

### **ACCEPT WITH MINOR REVISIONS**

| Class | Round 1 | Closed | Partially closed | Open | New in v3 |
|---|---|---|---|---|---|
| **Critical (E)** | 2 | 2 | 0 | 0 | 0 |
| **Major (M)** | 12 | 11 | 1 (M8) | 0 | 0 |
| **Minor (m)** | 23 | 23 | 0 | 0 | 18 (R2-m1 … R2-m18; they include the M8 residue) |

**Remaining: `0 E / 0 M open, 1 M partially closed / 18 m`.**

Both release blockers of Round 1 are fixed, and I re-derived the fixes independently. The manifest now verifies byte-for-byte against the committed blobs, `git archive HEAD`, the working tree and the Zenodo zip (93/93 in each). The provenance statement names all four contributing systems, ships the four review reports and no longer claims that everything was resolved.

On the scientific side: the printed proof of Theorem 3.3 now follows the Lean proof step for step; all 11 signature-table rows carry correct fully-qualified names; no Lean identifier in the manuscript is nonexistent or unbundled; the Cramér receipt is numerically sound (I reproduced all 24 finite-`U` entries with an independent implementation); the `C = 32` comparison is pinned by a receipt whose digests I confirmed against the public upstream repository; and a number-by-number reconciliation of Sections 5–6 and Appendix B found **no mismatch** with the receipts.

What is left is minor. Two items should nevertheless be done **before** a permanent DOI is minted:

1. **R2-m1** — an archived review file contains a private, account-scoped ChatGPT link.
2. **R2-m2** — the documented reproduction runner has still never been executed (the manuscript now says so). One real run, with its log shipped, would close M8.

---

## 1. Conflict of interest and limits

**COI (unchanged from Round 1).** This referee is an Anthropic Claude model. Earlier Claude sessions authored `KLevelChainIIArcs.lean`, the five `ClaudeAutopsy` modules, `CertificateGroundingFamP.lean`, `tools/ReadonlyArchive_portable.c`, `PrincipalizationCertRepro.lean` and its two controls, the 133 `PhiData` SNF runs, the Round-1a review and the Round-2a review. Findings touching these are marked **[COI]**.

**COI (new in this round).** Round 2 verifies fixes that the same model proposed in Round 1, and parts of v3 *are* that proposal:

- The printed proof of Theorem 3.3 (`main.tex:680–717`) is, in substance and largely in wording, the replacement paragraph I wrote in the Round-1 report (79% of that paragraph's word tokens reappear in order). My check of it is a self-check. The independent anchor is the Lean proof, which five checkers accepted and against which I compared every step (§4.1).
- The absolute-budget variant of Corollary 4.4, the remark `t_+ > 1`, the expansion `(9/4)(1 + δ/6 + …)`, the RH-equivalence of the engine record, and the Ingham, Kaczorowski–Pintz and Ruzsa attributions all entered the manuscript from my Round-1 report. I re-derived the mathematics here. Three of those attributions turn out to need tightening (R2-m13); the imprecision originated with me.
- According to the online lookup, the READMEs of `con-leche` and `con-ron` say those checkers were written with Claude under supervision at the Lean FRO, and Sutherland's page says its checks were "run with Claude Code". One of the three kernel lineages (two of the five checker runs) is therefore not independent of this referee's model family. I did not read those READMEs myself.

A non-Claude reviewer should own the final sign-off on the Claude-authored components and on these Round-1-originated passages.

**What I did not do.**
- I ran no proof checker. Every statement about checker outcomes rests on the archived receipts.
- Alpöge's archive and `dag_cache.npz` are not in the bundle. I fetched two upstream source files and `verification/NOTES.md` from the public repository to test the new receipt (§3.8); everything else about the archive is unverified by me.
- Lake semantics in R2-m3 come from static reading (and, per the tools review, from Lake's sources at `v4.33.1`); Lake was not run.
- Three delegated sub-agents (also Claude) did (1) the number-by-number comparison of Sections 5–6 and Appendix B with the receipts, (2) a static review of the tools and packaging scripts, (3) online lookups of bibliographic and upstream sources. Their results are attributed where used. I re-derived myself everything in §3.1–§3.6 and §4, the receipt facts behind M11, and every fact cited in a finding of §5. Statements about the full text of Kaczorowski–Pintz, Ruzsa, Jaswal, Slijepčević and the announcement note are the lookup agent's readings (partly OCR); I did not read those texts.
- The lookup agent reports that its fetch tool saved copies of three PDFs in a session folder outside the project directory. Nothing was written inside the project.

---

## 2. Round-1 closure matrix (37 rows)

Line numbers refer to v3 (`paper/main.tex`) unless a file is named.

### 2.1 Critical

| ID | Round-1 finding | Status | Evidence on v3 |
|---|---|---|---|
| **E1** | Manifest unverifiable from git: 37 files committed with other line endings, 3 untracked `.pyc` | **CLOSED** | `.gitattributes` is `* -text` (8 bytes); `.git/config` has `core.autocrlf=false`. 94 tracked files = 93 manifest entries + `SHA256SUMS.txt`. All 93 digests reproduce from (a) the working tree, (b) `git ls-tree -r HEAD` + `git cat-file blob`, (c) `git archive HEAD` (also under forced `-c core.autocrlf=true` and `=false`), (d) the zip. `set(manifest) == set(git ls-files) − {SHA256SUMS.txt}`. No `.pyc`, `__pycache__`, `nanoda_*.json`, `.olean` or `.export` anywhere in the project; `.gitignore:7` adds `nanoda_*.json`. Details §3.1–§3.2. |
| **E2** | AI-provenance declaration contradicted by the project record | **CLOSED** (residue R2-m4, R2-m5) | Four systems/interfaces with the same model identifiers in `main.tex:1313–1318`, `README.md:9`, `.zenodo.json:6`, `AI_DISCLOSURE…md:12–21`, `HEXAGON…md:33`. ChatGPT web review listed as R1c. Review-history table at `main.tex:1321–1336` and `AI_DISCLOSURE…md:25–30`. v2/v3 additions attributed (`main.tex:1315`). "Both … all resolved" replaced by "all findings patched in v3 (pending R2 verification)" (`:1331`). Four reports shipped under `reviews/` and hashed; `R1a`, `R1b`, `R2a` are byte-identical to the originals in `WIKI/`. Prior m12 now backed by `host_thick_archive_ref.json`. |

### 2.2 Major

| ID | Round-1 finding | Status | Evidence on v3 |
|---|---|---|---|
| **M1** | Ingham 1936 omitted; Kaczorowski–Pintz 1986 under-credited | **CLOSED** (residue R2-m13) | Ingham cited in the abstract (`:59`), prior-art list and bullet (`:88`, `:92`), Table 1 (`:129`), §4.1 (`:827–835`, `:871`, `:883`, `:895`). Kaczorowski 1984 with the sentence on why a sign-change count does not settle one-sided windows (`:92`, `:831–833`). Kaczorowski–Pintz re-credited for arbitrary `λ > 1` (`:91`, `:497–504`). "No priority is claimed" at `:91`, `:92`, `:833`. Confirmed in zbMATH (queried by me): Ingham's hypothesis is that `θ` is attained and the conclusion is a sign change in every interval `(x, Ax)`, hence `liminf V(X)/log X > 0`; Kaczorowski 1984 proves `V_3(T) ≥ (γ_0/4π) log T` for `ψ(x) − x` unconditionally. The pinpoint and paraphrase for Kaczorowski–Pintz need tightening (R2-m13.1). |
| **M2** | Printed proof of Thm 3.3 diverges from Lean; undefined symbols | **CLOSED** | `main.tex:680–719` against `SelbergPositiveWindowRH.lean:882–1091`: norm plus real part as in Lean, window bound with `e^{ηU}`, single radius `r' = (d+r)/2`, constants `M + M'`, `η = ½ log(r'/d)`; no `e`, `E`, `D'`. Lemma 3.2 preamble corrected (`:625–627`). Step map §4.1. **[COI: the text originates from my Round-1 report]** |
| **M3** | Nonexistent identifier; statements stronger in TeX than in Lean | **CLOSED** | (1) `gaussian_mills_tail_le` (`:903`) = `SubPolynomialWindowRH.lean:375`. (2) `topCovolSlim2_use_without_res` (`:1230`, `:1264`) = `A1RedundancyTop.lean:40`. (3) Thm 4.1 now `∃ L_ap, η`, witness in the proof (`:840–842`; Lean `:308–311`). (4) `:528–530` says the type is existential and the witnesses are in the proof (`GeneralizedWindowRH.lean:100–124`: `l = 2 + 6/δ`, `σ = l(1+δ)(2+l)`, `C = e/(σ−2−l) + 1/(σ−2+l)`). (5) `:1024`, `:1033`: `blockPoleCount` "is defined as"; its identification with pole counts is Tier (C). Identifier scan §3.5: 0 unresolved. |
| **M4** | `C = 12` vs `C = 32` not verifiable from the release | **CLOSED** | New `receipts/computational/host_thick_archive_ref.json` (archive commit, two file digests, verbatim lines 13–16, 30–32, 181–184); text `:311–319` labels the comparison Tier (C). **Confirmed online by me:** both upstream files at commit `79c751e0…` have exactly the recorded sizes and SHA-256 digests (5,552 B `65122bf9…`; 16,802 B `11c13231…`), the quoted lines are verbatim, and the archive's `NoRel` is the same proposition as `AlpogeSphereFreeBehrend.NoRel` (`SphereFreeBehrend.lean:33–37`). |
| **M5** | Live-cut "Theorem" not reproducible; type unrecorded | **CLOSED** (by retitling and disclosure) | Now Remark 5.2, "Reported live … cut" (`:1262–1265`). It states that patch diffs, recompiled modules and `CutClosedRH.lean` are not bundled, that an earlier build of the tool was used, that the audit JSON does not record the type of `closedRH`, that the timings come from unarchived logs, and that the 14th field's consumer was adjusted. Abstract (`:60`), Table 1 (`:139`) and `README.md:26` say "reported". The underlying irreproducibility remains and is disclosed. Nit in R2-m6. |
| **M6** | Scope erratum incomplete | **CLOSED** (nit R2-m12) | `lean/archive_linked/README.md` items 2–6 cover every row of the Round-1 table and m20. I checked each cited line against the sources (e.g. `DedekindAndDirichletWindows.lean:439, 571`; `AbelianDedekindWindows.lean:18, 21, 388, 427, 818`; `SubPolyZetaDensityBarriers.lean:31, 34, 40` against the proved `(10*C+13)` at `:453` and `4*C₀` at `:569`; `KLevelChainIIArcs.lean:177–179`; `FormalismDecompressed.lean:297`). |
| **M7** | RH-equivalent hypothesis listed as headline; padded target count | **CLOSED** (nit R2-m7) | §5.3 states the equivalence and that the 12 theorems are interface reductions (`:1243`); the signature table separates the row (`:1495–1499`); `:79`, `:144`, `:1303` say the 147 targets span headline theorems and helper lemmas; the 21 names are in `receipts/five_kernel/GOAL_B_21_TARGETS.json` and all 21 exist in the sources. |
| **M8** | Reproducibility pins, runner defects, procedure never run | **PARTIALLY CLOSED** | Of 16 sub-items: 5 fixed, 7 partly fixed, 3 not fixed but now disclosed, 1 unchanged (not a defect). Table in §5.1; the residue is R2-m2, R2-m3, R2-m9, R2-m14, R2-m17, R2-m18. |
| **M9** | Archive-semantics claims without tier | **CLOSED** | `:1226` "Tier (C) source audit; the archive-free lemmas … formalize only the corresponding elementary integer properties"; `:1230`, `:1232` "Tier (C) source audit/reading"; `:1248` "Tier (C), as `windows_constant_one` is listed with `present: false`" (verified in the receipt); calibration table has an "Evidence" column (`:1454–1464`). `sizeWindows_m` does take the archive's `SizeWindows` (`A3Barrier.lean:111–112`). |
| **M10** | Five inaccurate upstream/bibliographic attributions | **CLOSED** (residue R2-m13) | (1) `:70` and bibitem `:1545–1550`; `verification/NOTES.md` at the pinned commit reads "175,187 `.lean` files … 17,374,215 lines"; the note is four pages, untitled, and says "working with Claude" (lookup). (2) Bibitem `:1672–1675` equals the page's `<h1>`; the row "con-leche and con-ron as bundled with Lean v4.36.0 — declined — exit 2, not a rejection: those older binaries do not support one reflexive inductive type" is on the page; `:1277`, `:1308` now explain `v4.36.0`. (3) `:1644–1648`; Crossref: *Monatsh. Math.* 187(1), 125–145, print 2018; Theorem 7 is in §7 of the arXiv version (lookup). (4) `:1552–1556`; GitHub: `ammkrn/nanoda_lib`, owner name "Chris Bailey". (5) `:1590–1594`; server `Last-Modified: Wed, 25 Nov 2026 15:58:21 GMT`; "Version 2, November 21, 2026", Theorem 3.2 and pp. 3, 40–42 as cited (lookup); `RecTExists` vs `recTExists` at `:1447`, `:1456`. Moser wording (`:88`, `:90`, `:318`), Kozma–Oravecz "Theorem 1, §§1–2" (`:1080`) and "Ferencz" (`CITATION.cff:112`) adjusted. |
| **M11** | Section 5 contradicts its receipts | **CLOSED** (residue R2-m6) | (1) `:1254`, `:1264`: 13 zero-projection fields plus the singly-projected `siegelEisensteinSimplePole`; receipts give `fields_proj_not_in_dag = 13`, `fields[51].proj_callers_count = 1` with the named caller, 14 names in `slim_P_fields_removed`, `cases.P.blocked_edges = 13`; the caller is one of the 7 recompiled modules. (2) `UnusedSlot33/80` flagged "local DAG cache (Tier (C))". (3) 105,506 and (4) "9 leaves" deleted; the two dominators now named (86,160; 11,578) are in `phase1_dag_xray_full.json`, and both are among the 37 `glue_adapters`. (5) X-ray wording matches the receipt (`kernel_proj_pairs_seen = 2074`, `structures_scanned = 4`, 3 audits). (6) "11 primary … receipts": the `Lean.Syntax (30 generated records` line is in con-leche and con-ron stderr of all 11. (7) `:1283` calls the archive revision and binary digests "author-recorded provenance". Full reconciliation (§3.7): **0 mismatches**. |
| **M12** | Cramér receipt mischaracterised and partly invalid | **CLOSED** (note R2-m8) | Receipt regenerated: strict JSON, no `-Infinity`, key renamed `psi_1e6_to_1e7_cumulative_max_abs`. `sigma_rate_closed_form_vs_theorem` (8 rows × 4 fields) agrees with my 50-digit recomputation to `7·10⁻¹⁴`. `sigma_min_table` (15 entries) and `subpoly_sigma_min` (9 entries, including the three `U = 800` rows) are reproduced **exactly** by an independent 40-digit implementation. The `U = 400` row now lies above `U = 100` and below `σ_rate`. Text `:566–575` describes what the receipt holds. §3.4. |

### 2.3 Minor

| ID | Round-1 finding | Status | Evidence on v3 |
|---|---|---|---|
| m1 | Lemma 3.2 tagged Tier (A) although its lemmas are `private` | **CLOSED** | `:623` "Tier (A) by dependency closure". |
| m2 | Six theorem headers without tier | **CLOSED** | Tiers and Lean names at `:231`, `:244`, `:275`, `:334`, `:508`, `:655`, `:837`, `:1066`; Tier (C) at `:415`, `:964`, `:1111`. |
| m3 | Prop 4.2: `U_0`, Fubini step, simplicity of poles, "strictly at", `max(n log 2, log 2)` | **CLOSED** | `:969` (`U_1 ≥ 1`, `U_n ≥ 2U_{n−1}` for `n ≥ 2`); `:1016` (domination by `e^{(1−Re s)u}`, Fubini); `:1020` (nonzero coefficients, pairwise distinct `b_n`, "exactly at"); `:1005` (`δ_nU_n ≥ n log 2`). Re-verified in §4.3. |
| m4 | `K` used for a compact set and for widths | **CLOSED** | Compact set is `\mathcal{K}` (`:1016–1019`). |
| m5 | Cor 4.4: `C_0 > 0`, boundary term, relative vs absolute budget | **CLOSED** | `:1114` (`C_0 > 0`), `:1115` (`N(q_0^−) = 0`), `:1116` ("relative budget"), `:1126–1128` and `:1137–1138` (absolute variant). Re-verified in §4.4. |
| m6 | Rate criterion presupposes `t_+ > 1`; "from above" unexplained | **CLOSED** | `:554–555`, `:566–569`. Both statements re-verified (§4.5). |
| m7 | `Φ_D` defined for `Re s > 1` with only `O(y²)` growth | **CLOSED** | `:656`; Lean `selberg_mellin_identity` is stated for `1 < s.re` (`:206`). |
| m8 | "Arbitrary-pole" has no instance beyond `ζ^m` | **CLOSED** | `:736`. |
| m9 | Overloaded letters | **CLOSED** | Bohr length is `L_ap` (`:840–868`, `:896`, `:1492`); multiplicity is `m_ρ` (`:875`) or `h` (`:676`). `m` is still reused across sections (splitting parameter `:577–588`, pole order `:609`); harmless. |
| m10 | Signature table: "exact" vs "abbreviated"; unqualified names | **CLOSED** | Caption and header say "fully-qualified … faithful paraphrase" (`:1474`, `:1481`, `:1499`); all namespaces checked (§3.5). |
| m11 | Bibliography unordered; `kozma2006` | **CLOSED** | 25 entries in strict alphabetical order (Alpöge, Bailey, Behrend, Bohr, de Moura, Ferreira, Ingham ×2, Jaswal, Johansson, Kaczorowski, Kaczorowski–Pintz, Kozma, Landau, Lean FRO ×2, Lengauer, mathlib, Miller, Moser, Ruzsa, Selberg, Slijepčević, Sutherland, Titchmarsh); key is `kozma2003`; all 25 cited, no undefined citation. |
| m12 | "Share" column has two meanings | **CLOSED** | Caption `:1207`. All 15 percentages recomputed. |
| m13 | No PDF metadata, keywords, MSC | **CLOSED** | `pdftitle`/`pdfauthor` at `:18–19` and in the PDF Info dictionary; MSC `:64`; keywords `:65`. Nit in R2-m11. |
| m14 | Abstract too long for arXiv | **CLOSED** | Hexagon plain-text abstract: 1,839 characters (1,842 UTF-8 bytes, 248 words); token-identical to the TeX abstract. arXiv's stated limit is 1,920. |
| m15 | README lags v2 | **CLOSED** | `README.md:9` (fable), `:20` (all-`K` proof + `K ≤ 8` tables), `:24` (multi-band); no "dual-referee". |
| m16 | Zenodo/CFF metadata incomplete | **CLOSED** | `.zenodo.json:4` (`publication_date`), `:31–50` (Moser, Miller–Stanton, Kozma–Oravecz, Ferreira–Kempf DOIs); `CITATION.cff:14–25` (`preferred-citation`). |
| m17 | Commit identity; duplicate commit messages | **CLOSED** | One root commit `ae01206f…`, author = committer = `Robert Kadlec <kadlecr@mail.muni.cz>`; 115 loose objects = 94 blobs + 20 trees + 1 commit, so no earlier history survives; no remote yet. |
| m18 | Caption narrates an internal correction | **CLOSED** | `15,940` no longer occurs; caption `:1207` gives the three cut figures. |
| m19 | Tier (C) computations not tied to named receipts | **CLOSED** | `:808` (`ALPOGE_FRONTIERS_RECEIPT.json`), `:1061–1064` (`w4_…json`, `x3_…json`). |
| m20 | `KLevelChainIIArcs.lean:177–178` docstring **[COI]** | **CLOSED** | Erratum item 5. |
| m21 | Further context to cite | **CLOSED** | Ferreira–Kempf (`:88`, `:943`) and Ruzsa (`:88`, `:318`) cited; `P_{N,M}` identified as the regularized incomplete-beta polynomial (`:940–941`; identity checked). The other suggestions were optional. The Ruzsa wording overstates (R2-m13.2). |
| m22 | "Zero compiler warnings" scope | **CLOSED** | `:79`, `:1285`, `:1296` restrict the claim to the 14 modules' archived receipts. |
| m23 | "5 files, 19 theorems" **[COI]** | **CLOSED** | "24 declared and 19 printed" at `:80`, `:1228`, `:1318`; counted: 24 `theorem` declarations, 19 `#print axioms`. |

---

## 3. Programmatic verification results

### 3.1 Release integrity (E1)

| Check | Result |
|---|---|
| `SHA256SUMS.txt` | 10,202 bytes, 93 entries, LF, sorted, no duplicates; SHA-256 `a963b484…` identical in working tree, blob, archive and zip |
| Working tree vs manifest | 94 files; 93/93 digests match; the only extra file is `SHA256SUMS.txt` |
| Committed blobs (`git ls-tree -r HEAD` + `git cat-file blob`) vs manifest | 93/93 |
| `git archive --format=tar HEAD` vs manifest | 93/93; same under `-c core.autocrlf=true` and `-c core.autocrlf=false` |
| `zenodo_release_v1.0.0.zip` vs manifest | 94 members under prefix `alpoge-rh-five-checker-lean4-v1.0.0/`; `testzip()` clean; 93/93 |
| All four sources byte-identical for every tracked path | yes (94/94) |
| `set(manifest) == set(git ls-files) − {SHA256SUMS.txt}` | true |
| `.pyc`, `__pycache__`, `nanoda_*.json`, `.olean`, `.export` in tree, archive, zip, or anywhere under the project | none |
| Manifest census | root 12, `lean/` 31 (30 `.lean` + erratum), `paper/` 2, `receipts/` 36, `reviews/` 4, `tools/` 8 |
| Text hygiene | 36 CRLF text files preserved as CRLF; no mixed line endings, no BOM, all valid UTF-8, no tabs |
| `FINAL_RELEASE_VERIFICATION.json` | zip, Hexagon zip and PDF sizes and digests all match the files; counts 30 / 14 / 147 / 36 / 4 / 93 / 94 confirmed |
| `hexagon_source.zip` | one member, `main.tex`, byte-identical to `paper/main.tex`; `AI_DISCLOSURE…md` identical in both locations |

The zip is content-exact but not bit-reproducible (85 distinct member timestamps); that is harmless.

### 3.2 Git state (E1, m17)

- `git log --all`: one commit, `ae01206fe735677e8509610dd8093f6c643e1660`, no parent; author and committer `Robert Kadlec <kadlecr@mail.muni.cz>`, `2026-11-26T03:17:29+01:00`; refs `HEAD -> main, tag: v1.0.0` (lightweight tag).
- `git status --porcelain --ignored --untracked-files=all`: empty.
- `git fsck`: clean. `count-objects`: 115 loose, 0 packed, 0 garbage. The reflog holds only the initial commit.
- `.gitattributes`: `* -text`. `.gitignore`: `.lake/`, `*.olean`, `*.olean.*`, `*.export`, `__pycache__/`, `*.pyc`, `nanoda_*.json`.
- No remote is configured.

### 3.3 Receipts

- 36 JSON files (12 + 5 + 3 + 10 + 6). All parse with `parse_constant` rejecting `NaN`/`Infinity`; no non-finite float, no duplicate key, no BOM. Zero occurrences of `sorryAx` and of the word `sorry`.
- Simulating the runner's extraction on the 11 primary receipts yields 14 + 5 + 13 + 21 + 18 + 19 + 8 + 13 + 10 + 15 + 11 = **147** targets and finds export `bytes`/`sha256` in every schema.
- `reviews/`: 4 files, all digests match the manifest; `R1a`, `R1b`, `R2a` are byte-identical to `WIKI/REFEREE_AUDIT_CLAUDE_PAPER2.md`, `…CODEX_PAPER2.md`, `…CLAUDE_FABLE_R1.md`.

### 3.4 `ALPOGE_FRONTIERS_RECEIPT.json` (M12)

I re-implemented the finite-`U` criterion independently (40-digit `decimal`, Stirling series for `ln k!`, direct Poisson-tail series; validated against 90-digit brute-force summation on three small cases to 25 digits) and replayed the tool's grid-and-bisection search.

| Table | Entries | Result |
|---|---|---|
| `sigma_rate_closed_form_vs_theorem` | 8 × 4 | max relative deviation from 50-digit values `6.9·10⁻¹⁴`; the `a_+` branch binds in all rows |
| `sigma_min_table`, `U = 20, 100, 400`, `δ = 1, ½, ¼, ⅛, 1/16` | 15 | identical to the last printed digit; each bracketed by 10 failing grid points below and 11 passing above |
| `subpoly_sigma_min`, `β = 0.6, 0.75, 0.9`, `U = 50, 200, 800` | 9 | identical; `k_needed` and ratios recomputed |
| `tilted_tail_theorem` | 16 | `k`, `σ`, `C` identical; log-ratios agree to `1.4·10⁻¹⁰`, all negative |

`U = 20 < U = 100 < U = 400 < σ_rate` holds in every column, e.g. `δ = 1`: 53.354 < 57.259 < 58.101 < 58.414. The printed values `58.413867`, `2.739076`, `67,426.443643`, `2.255912` and `σ(1/64) = 152,108.125` are correct. The key `psi_1e6_to_1e7_cumulative_max_abs` exists and equals the `[1e6,1e7]` extremum. The tools review reached the same result with a separate 60-digit recomputation and confirmed that the shipped script could have produced the shipped file (same keys, shapes and grids).

### 3.5 Identifier scan (M3) and signature table

- 1,045 `\texttt` spans; 277 distinct strings with an underscore, 384 without.
- Of the 277: 62 are declarations in bundled `.lean` files, 119 occur in bundled `.lean` text (archive names quoted in `CertificateGrounding.lean` and comments), 19 are archive names recorded only in receipts, 13 are tool-level names, 52 are file names, 12 are not identifiers (token names such as `native_decide`, external file names, a command line). **No nonexistent or unbundled Lean identifier.**
- `gaussian_mills_bound` and `topCovolSlim2_use_without_res_cut` no longer occur.
- All 11 rows of Table `tab:lean-signatures` (plus `arith_R`): namespace and statement match the source — `AlpogeSphereFreeBehrend` (`SphereFreeBehrend.lean:386`), `KLevelPAdicInterpolation` (`:205`), `KLevelChainIIArcs` (`:215`, `:315`), `SelbergPositiveWindowRH` (`SelbergPositiveWindowRH.lean:882`; `DedekindAndDirichletWindows.lean:168`, `:573`; `AbelianDedekindWindows.lean:392`; the last two files declare into the same namespace), `AlpogeGeneralizedWindows` (`GeneralizedWindowRH.lean:1014`), `AlpogeSubPolyWindows` (`SubPolynomialWindowRH.lean:326`), `SubPolyZetaDensityBarriers` (`:760`), `AlpogeHumanCore` (`RHAndSharpPrimes.lean:58`).
- Appendix A: 60 rows, 145 leaves, 18 singletons, 42 conjunctions, pillars 23/12/9/8/8; every row has the same leaves, in the same order, as `CertificateSchema`.
- Comment-stripped scan of the 30 files under `lean/`: 0 occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`. `tools/SliceFrontendV2_OSS.lean` has `unsafe` ×7, `extern` ×1, `opaque` ×1, as the manuscript says.
- Line counts: 5,670 / 2,396 / 5,976 / 972 / 87 = 15,101; every 16-hex `src`/`rcpt` prefix in the ledger is the prefix of the manifest digest of the named file.

### 3.6 Manuscript and PDF

| Check | Result |
|---|---|
| `main.tex` | pure ASCII, LF, no tabs, no trailing whitespace |
| First-person pronouns | 0 (the 18 capital-`I` hits are `Chain~I`, `I_n`, `Pillar~I`, `Cases~I`) |
| `main.log` | 0 `Overfull`, 0 `LaTeX Warning`, 0 undefined references; 26 `Underfull \hbox` (R2-m11) |
| Labels and citations | 34 labels, none duplicated, no undefined reference; 25 bibitems, all cited |
| PDF | 35 pages; abstract, MSC, keywords and the Section 1 heading are on page 1; no `??` |
| PDF Info dictionary | Title "Five-Checker Machine-Verified Results on Alpoge's Riemann Hypothesis Architecture"; Author "Robert Kadlec"; Creator "LaTeX with hyperref"; Producer `xdvipdfmx` |
| Abstract length | 1,839 characters in the Hexagon plain text (limit 1,920); 1,779 in the PDF text |
| Numbering | Theorem-like items 2.1–2.5, 3.1–3.3, 4.1–4.4, 5.1–5.2; Tables 1–10; the hard-coded "Theorem 3.3" and "Remark 5.1" are right |

### 3.7 Sections 5–6 and Appendix B against the receipts (M11)

A delegated agent compared every printed number with the receipts and staged files. I re-parsed the receipts myself for the items behind M11.1–M11.7 and for the live cut.

- **Mismatches: none.** All 15 rows of the continents table with their percentages, every ledger row (lines, targets, both declaration counts, export sizes, digest prefixes), the export total 2,870,657,457 bytes, all exit codes, the 21 landmarks with exactly 3 absent, 1,477,330 / 151,600, 1,477,360 / 151,602, 1,263,979 / 146,187, 3,751 / 3,722 / 4,006 / 4,037, 104.96 / 107.77 s, 139.43 s, 133 = 48 + 78 + 7 = 109 + 24, 111 labels, 17,983 / 429 / 6,005 all agree.
- Figures that are in no receipt and are not flagged where they appear are listed in R2-m6.

### 3.8 Checks against public sources

Run by me:

| Source | Result |
|---|---|
| Upstream `src/Formalism/FrobeniusOrbits/HostThickExists.lean` at commit `79c751e0…` | 5,552 bytes, SHA-256 `65122bf9…b707` = receipt; lines 13–16 and 30–32 verbatim |
| Upstream `…/FrobeniusOrbitsProofs/ThickExists.lean` | 16,802 bytes, `11c13231…7010` = receipt; line 183 is `refine ⟨32, by norm_num, ?_⟩` |
| Upstream `verification/NOTES.md` | "175,187 `.lean` files and 1,030,531,854 bytes of source: 17,374,215 lines" |
| `math.mit.edu/~drew/grh/index.html` | `<h1>` "Verification files for the Lean proof of the Riemann Hypothesis"; row on con-leche/con-ron "as bundled with Lean v4.36.0 … declined … exit 2, not a rejection" |
| Crossref | Miller–Stanton: *Monatsh. Math.* 187(1), 125–145, print 2018-09. Kozma–"Ferencz" Oravecz: *Real Anal. Exchange* 28(2), 447, 2003. Ferreira–Kempf: *IEEE TSP* 54(10), 3732–3740, 2006. Moser: *Canad. J. Math.* 5, 245–252, 1953 |
| zbMATH Open | Ingham: *Acta Arith.* 1, 201–211 (1936), review as quoted under M1. Kaczorowski: *Acta Arith.* 44, 365–377 (1984). Kaczorowski–Pintz I: *Acta Math. Hung.* 48, 173–185 (1986). Ruzsa: *Acta Arith.* 65(3), 259–282 (1993) |
| GitHub API | `ammkrn/nanoda_lib` (owner name "Chris Bailey", created 2020); `leanprover/con-leche` ("An external lean checker with a proof of consistency"); `leanprover/con-ron` ("A rust port of con-leche") |
| Jaswal PDF (headers and digest only) | HTTP 200, 899,971 bytes, `Last-Modified: Wed, 25 Nov 2026 15:58:21 GMT`, SHA-256 `58901a93…2fea` |

Reported by the lookup agent (not re-read by me): the announcement note is four pages, untitled, and says "I believe I have, working with Claude, discovered a proof of the Riemann Hypothesis"; Jaswal's PDF is "Version 2, November 21, 2026" with Theorem 3.2 and the passages on pp. 3 and 40–42 as cited; Slijepčević's Proposition 2.2 is the `λ > 1` window statement; Moser §2 (pp. 246–248) works "in the denary scale" with brackets of growing length; Kozma–Oravecz Theorem 1 has diameter `Σ 1/(2n_j)` and is proved by half-period translates; the remaining classical entries (Behrend, Bohr, de Moura–Ullrich, mathlib, Lengauer–Tarjan, Johansson, Selberg, Ingham's tract, Titchmarsh, Landau) match publisher or zbMATH records; arXiv's help page says "abstracts longer than 1920 characters will not be accepted"; upstream `main` was replaced on 25 November, so the cited counts exist only at the pinned commit (which the manuscript does pin). The discrepancies found are in R2-m13.

---

## 4. Mathematical and formal-statement re-audit

### 4.1 Theorem 3.3 against `SelbergPositiveWindowRH.lean` (M2) **[COI, see §1]**

| Printed step (`main.tex`) | Lean | Status |
|---|---|---|
| Setup: `ρ_0`, `C_0`, `σ`, `C_δ` (`:680–683`) | case split `:887–888`; `selbergG_growth`, `landau_tails_s` `:892–893` | agrees |
| `A_k(z)` as a Laplace integral for `Re z > 2` (`:684–685`) | `hcoeff` `:915–927` via `iteratedDeriv_laplace_s` | agrees |
| `|A_k(σ+iγ)| + Re A_k(σ) ≤ ∫(|G_D| + G_D)·u^k e^{−σu}/k!` (`:686–690`) | `hLnorm` `:956–962`, `hMre` `:963–967` | agrees (norm plus real part, as in Lean) |
| Window: `|G_D| + G_D ≤ 2|C|e^{θu}`, kernel `≤ (σ−θ)^{−k}`, integral `≤ 2|C|δU(σ−θ)^{−k} ≤ 2e^{ηU}(σ−θ)^{−k}` (`:691–695`) | `h2gu` `:992–994`, `hw_le` `:995–998`, `hWinInt` `:975–1020` | agrees |
| Tails `≤ 2C_0C_δσ^{−k} ≤ 2C_0C_δ(σ−θ)^{−k}` (`:695–697`) | `hTailInt` `:1021–1027`, `h2` `:1029–1031` | agrees |
| Key bound with `C_1 = 2 + 2C_0C_δ` (`:698–704`) | `hkey` `:898–901` (`2 + 2·C₀·|Ct|`) | agrees |
| Case (ii): `d = σ−β`, `r' = (d+r)/2 ≤ σ−θ`, `γ = 0` (`:706–709`) | `:1069–1091` | agrees |
| Case (i): `d = |z−ρ|`, `r' = (d+r)/2 < D`, Cauchy on `B(σ,D)`, `(M+M')` (`:710–715`) | `:1043–1068` (same `r'` in `landau_pole_asym_s` and `landau_cauchy_s`) | agrees |
| Contradiction with `η = ½ log(r'/d)` (`:716–717`) | `landau_contra_s` `:838–873` (`L/2`, `L = log(e/d)`, `e = r'`) | agrees |

`k = ⌈(1+δ/2)σU⌉` is the witness inside `landau_tails_s`; `hkey` uses only `U ≤ k`. Nothing in the printed proof is stronger than the formal one.

### 4.2 Lemma 3.2

(a) matches `landau_dichotomy_s` (`:729–774`). (b) matches `landau_nearest_s` (`:776–836`): `ε = min(D − (σ − Re ρ_1), σ − D)/2` at `:780`, finite ball `Z ∩ closedBall(σ + i Im ρ_1, D + ε)`, bisector ordinates excluded, `r ≤ D`. (c) matches `landau_pole_asym_s` (`:660–711`). The preamble now says correctly that `Z` is the zero set of `L` and the pole set of `Φ_D`.

### 4.3 Proposition 4.2 (m3, m4)

Every inequality re-derived: `δ_n = (b_n − b_{n−1})/4 = 1/[4(n+1)(n+2)]`; `Σ|c_{L,k}| = |P_{L,5L}(−1)| ≤ 2^{5L}·C(6L,L) ≤ 2^{11L}`; condition (1) gives `|f_n| ≤ 2^{−n}e^{b_nu}` and `e^{−4δ_nU_n} ≤ ¼a_n`; condition (2) gives the later-block bound `¼a_je^{b_ju}` on `I_j`; the sum on `I_n` is `≤ (−½ + ¼ + ¼)a_ne^{b_nu} = 0`; domination by `e^{(1−Re s)u}` justifies term-by-term transforms; `L_n/K_n ≥ n` makes all denominators `≥ 1` on a compact set once `n > max|Im s| + 1`; nonzero coefficients and distinct `b_n` give simple poles exactly at `b_n ± iℓ/K_n`. `δ_1 = 1/12` is a free choice (no earlier block exists). Correct.

### 4.4 Corollary 4.4 (m5)

Relative budget: `Σ1/λ_j = N(T)/T + ∫_{q_0}^T N(t)t^{−2}dt ≤ C_0(1+H) + C_0(H + H²/2)`. New absolute variant: `N(T)/T ≤ C_0 log T` and `∫ C_0 (log t)/t dt = ½C_0(log²T − log²q_0)`. Both are right; strictness is inherited from Theorem 4.3; the `U^A` form follows by monotonicity in `H ≥ 0`.

### 4.5 Cramér remarks (m6)

`J(a) < a − 1` for `a > 1`, so `J(a_+) ≥ 2a_+/σ` implies `a_+(1 − 2/σ) > 1`. Numerically `[σ/σ_rate ÷ (9/4) − 1]/δ → 1/6` (0.16669 at `δ = 2⁻¹²`, 0.166667 at `2⁻²⁰`) and `J(a_±)/(δ²/8) → 1`. Both remarks are correct.

### 4.6 Other statements touched in v3

- Theorem 4.1 matches `bohr_positive_syndetic` (`∃ L > 0, ∃ η > 0`).
- `blockPoleCount` in Lean is `if L ≤ ⌊TK⌋ then 2·min(5L+1, ⌊TK⌋−L+1) else 0`, equal to the displayed `2 max(0, min(…))`.
- `P_{N,M}(z) = I_z(N, M+1)` (negative-binomial identity) is right.
- RH-equivalence of the engine record: `famPSkelEngine : PrincipalWindowsCert → ∀ S, PrincipalArithmeticEngine S` (`CertificateGroundingFamP.lean:114`) and `humanCore_riemannHypothesis` give both directions for a trivial-slot schema, the reverse one after absorbing the constant of `RH_iff_Gz_rpow_bound` into a slightly larger exponent. The statement is true; it is not itself a Lean theorem (R2-m7).

---

## 5. Remaining and new findings

No Critical finding. No open Major finding.

### 5.1 M8 — partially closed: status of the 16 sub-items

Statuses combine my own reading of `reproduce_lean4.py`, `verify_lean5.py`, `ReadonlyArchive_portable.c`, `lakefile.toml`, `lake-manifest.json` and `requirements.txt` with the delegated tools review.

| # | Round-1 item | v3 status | Evidence |
|---|---|---|---|
| 1 | `lake-manifest.json` named for another package | fixed | `"name": "AlpogeFiveCheckerRelease"`; Mathlib `rev` `0df444a3…` in manifest and `lakefile.toml` |
| 2 | No library target | **partly** | two `[[lean_lib]]` stanzas that cannot build as written (R2-m3) |
| 3 | No receipt for the 7 support modules | **partly**, disclosed | the runner compiles and `leanchecker`-checks them but emits no receipt or log; `main.tex:79`, `:1296` say so |
| 4 | No tool version/digest/time in receipts | not fixed, disclosed | `verify_lean5.py` still writes none; `main.tex:1283` calls them author-recorded |
| 5 | `lean4export` is a single point of trust | fixed | stated at `:79`, `:1277`, `:1283` |
| 6 | `--external-check` compares nothing | **partly** | `reproduce_lean4.py:174–180` prints `bytes`/`sha256` match flags; a mismatch does not fail, and declaration counts are not compared |
| 7 | `all_five_passed` true with two checkers | fixed | `verify_lean5.py:189–200` |
| 8 | Checks were bare `assert`s | fixed in the runner | `reproduce_lean4.py:63–65`, explicit `fail()` → `sys.exit(1)`; nine `assert`s remain in three other tools (R2-m17) |
| 9 | `nanoda_*.json` left in the tree | **partly** | runner removes it in `finally` (`:204–206`), `.gitignore:7` covers it; `verify_lean5.py` still leaves `nanoda_<mod>.json`, an `.export` and a non-ignored `<mod>_VERIFICATION.json` in the module directory |
| 10 | Schemas differ; 21 targets hard-coded | fixed | `GOAL_B_21_TARGETS.json` read at `:93–97`; extraction works on all three schemas (§3.3) |
| 11 | Generators missing; 16 vs 17 cases | not fixed, disclosed | `main.tex:1343`; `−3,782` flagged as local-cache at `:1267` |
| 12 | Lean options and `leanchecker` for support modules | **partly** | `leanchecker` now runs on all 24 modules (`:149–162`) and the build order is a valid topological order of the real import graph (checked). The `-D` flags go to the five `AlpogeSimplified.*` modules only (`:20–24`, `:210`), while `README.md:33` and `main.tex:1343` speak of the 7 support modules |
| 13 | Procedure never executed | **not fixed, disclosed** | `main.tex:1343`, `README.md:79`, `AI_DISCLOSURE…md:61`. The "dry run" (`finalize_release.py:260–261`) is called with `--packages-dir .` and without `--external-check`: it prints commands, resolves no binary, checks no file and parses no receipt |
| 14 | `ReadonlyArchive_portable.c` signature, guards **[COI]** | **mostly** | two-argument signature (`:43`, `:118`) matching `@[extern "alpoge_read_module"]` with two parameters (`SliceFrontendV2_OSS.lean:8–9`); `_Static_assert` (`:20–21`); `MAP_NORESERVE` guard (`:32–34`); header says the POSIX branch is uncompiled. Residue in R2-m14 |
| 15 | Landmark test by `visited.contains` | unchanged, not a defect | `SliceFrontendV2_OSS.lean:192` |
| 16 | `finalize_release.py` verified little; no requirements file | **partly** | manifest built from `git ls-files` (`:309`), parity checks against `git archive HEAD` and the zip (`:348–363`), counts asserted (`:175–176`, `:214`, `:220`), abstract `< 1920` (`:133`); `requirements.txt` present with lower bounds (R2-m9); the companion staging script is stale (R2-m18) |

### 5.2 Minor findings (new in v3, or residue of Round 1)

**R2-m1. Private link and workstation paths in the archived reviews.**
*Where.* `reviews/R1c_Web_ChatGPT_Review_CZ.md:15`; `reviews/R1a_Claude_Sonnet_Audit.md:274`; `reviews/R1b_OpenAI_Codex_Audit.md:57`.
*Issue.* `R1c:15` embeds a `chatgpt.com/library?file_id=…&account_id=personal` URL: a private, account-scoped file link that no reader can open and that would be published permanently. `R1a:274` and `R1b:57` quote local absolute paths containing the workstation user name. The manuscript discloses retained paths for *receipts* (`main.tex:1285`), not for reviews.
*Fix.* Replace the URL by a neutral note ("private file link removed"), decide whether to redact the paths, state in `reviews/` that the files are verbatim except for these redactions, then regenerate manifest, zip and tag. **Do this before any public push or DOI.**

**R2-m2. The reproduction procedure has still not been executed (residue of M8.3, M8.6, M8.12, M8.13).**
*Where.* `main.tex:1343`; `README.md:33`, `:58–79`; `tools/reproduce_lean4.py`.
*Issue.* The text now says honestly that there has been no clean-clone run, and my static reading found no defect in the `lean` + `leanchecker` path. Five things still make a first real run uncertain or the description inexact:
1. `RHPrimeCounting` and `AlpogePrimeCountingBridge` are compiled without the `-D` options that the five `AlpogeSimplified.*` modules receive (`:210`), although `README.md:33` and `main.tex:1343` say the support modules are compiled "with matching `-D` options". Nothing in the release shows which options those two files were originally built with.
2. "`--dry-run`-verified" means only that the command list was printed (§5.1, item 13).
3. An export that differs from its receipt prints `match=False` and the run still ends with `ALL_CHECKS_PASSED` (`:177–180`, `:231`).
4. The runner requires exit code exactly 2 from `con-leche` and `con-ron` on `PrincipalizationCertRepro` (`:59`, `:200–201`); with the newer builds that `main.tex:1308` mentions, `--external-check` fails.
5. No receipt or log is written for any module; in the default mode no axiom list is checked.
*Fix.* Run the runner once on the staged tree (the producer machine is enough for a first pass) and ship the log under `receipts/`; align the sentence about `-D` options with the code or the code with the sentence; make an export mismatch a failure, or end with a distinct status; accept exit 0 or 2 for the diagnostic and report which occurred.

**R2-m3. The `[[lean_lib]]` targets in `lakefile.toml` are not functional.**
*Where.* `lakefile.toml:14–20`; `main.tex:1343`; `README.md:44`; `AI_DISCLOSURE…md:39`.
*Issue.* Two libraries are declared, `AlpogeSimplified` (`srcDir = "lean/support"`) and `AlpogeHumanCore` (`srcDir = "lean/companion"`), with no `roots` or `globs`. Lake's default root is the module named like the library, and neither `lean/support/AlpogeSimplified.lean` nor `lean/companion/AlpogeHumanCore.lean` exists. 15 of the 24 archive-free modules (all 8 core modules, `GeneralizedWindowRH`, `CertificateGroundingFamP`, `RHPrimeCounting`, `AlpogePrimeCountingBridge`, the 3 diagnostics) belong to no library, and `AlpogeHumanCore.RHAndSharpPrimes` imports `AlpogePrimeCountingBridge`, which is outside both. There is no `defaultTargets`, so a bare `lake build` builds nothing and reports success. `[leanOptions]` is package-wide, whereas the runner passes the options to five modules only. (Static reading; Lake was not run.)
*Fix.* Either declare working libraries (one per source directory, with `globs`), or delete the two stanzas and the words "`[[lean_lib]]` targets" from the three documents. The Python runner is the reproduction path either way.

**R2-m4. Provenance statement: remaining imprecision (residue of E2).**
*Where.* `main.tex:1315–1318`, `:1330`; `AI_DISCLOSURE…md:18–21`, `:29`; `HEXAGON…md:33`.
1. The v3 proof text of Theorem 3.3, the absolute variant of Corollary 4.4 and the two Cramér remarks were drafted in the Round-2a review (Claude `fable`) and transcribed; the documents credit all "v2/v3 mathematical additions" to Gemini.
2. No document says who wrote the 7 support modules (5,976 lines).
3. The ChatGPT reviewer is described only as "flagship reasoning model"; the archived file carries no model identifier.
4. "MAJOR REVISION (11 items)" cannot be traced: the priority table of `R1c` (`:503–512`) has 8 rows.
5. `AI_DISCLOSURE…md:19` cites `POST_AUDIT_PATCH_VERIFICATION.json`, which is not in the release.
*Fix.* One sentence each.

**R2-m5. Review-status statements must be updated after this round.**
*Where.* `main.tex:1328–1331`; `AI_DISCLOSURE…md:27–30`; `HEXAGON…md:33`.
*Issue.* "All findings patched in v3" becomes inaccurate as written: 36 of 37 are closed and M8 is partially closed. "Addressed in v1/v3" for a review *of* v1 is confusing. The file archived as `R2a_Claude_Fable_Audit.md` is titled "Round 1" inside. If this report is archived, the counts become 5 reviews, 94 manifest entries and 95 zip members in every document.
*Fix.* Add a row for this round with its verdict and counts; annotate the round labels; update the counts everywhere and re-run the packaging.

**R2-m6. Section 5 figures that are in no receipt and are not flagged where they appear (residue of M11.8, M5).**
`1,477,692` and `1,484,202` (`:1178`; the "local cache" qualifier attaches only to `1,264,895`); `1,887` (`:1178`, `:1267`; the catalogue file is not shipped); "all 21/21 live-audit landmarks vanish" with the two named landmarks (`:1267`; the JSON holds counts only); "zero consumer edits" (`:1267`); the DAG-cache digests and "hash-pinned" (`:81`, `:1172`; recorded only in a tool docstring); the second occurrence of `10,569` (`:1230`); "> 100,000 `.olean` files (≈ 94.3 GB)" (`:1259`); "was adjusted" (`:1264`); the counts `175,182` / `175,181` / `17,373,929` (`:70`). Also, Remark 5.2 carries the same tier label (A*) as the six modules whose sources and receipts are bundled.
*Fix.* Add "(local cache)" or "(producer log)" at each place, or add the values to a receipt; consider the label "(A*, reported)" for the live cut.

**R2-m7. The RH-equivalence is asserted as "established" but is not a Lean theorem (residue of M7).**
*Where.* `main.tex:1243`, `:1496`, `:1499`; `README.md:25`; `AI_DISCLOSURE…md:60`; `lean/archive_linked/README.md:27`.
*Issue.* No declaration of the form `Nonempty (PrincipalArithmeticEngine S) ↔ RiemannHypothesis` exists in the bundle. The statement is a correct two-step inference from `famPSkelEngine`, `humanCore_riemannHypothesis` and `RH_iff_Gz_rpow_bound` (§4.6), placed in the caption of a Tier (A) table.
*Fix.* Write "imply (hand corollary, Tier (C))", or add the ten-line theorem and re-run the five checks.

**R2-m8. `sigma_min_table` is a sign-change point of a sawtooth, not a minimum.**
*Where.* `receipts/computational/ALPOGE_FRONTIERS_RECEIPT.json` → `F2_windows.sigma_min_table`, `subpoly_sigma_min`; `tools/probe_alpoge_frontiers.py:260–284`.
*Issue.* Because `k = ⌈(1+δ/2)σU⌉` jumps, the criterion is not monotone in `σ`. Scanning both ends of each `k`-ramp gives, for example, first pass at 53.300 and last failure at 53.467 for `(δ, U) = (1, 20)` (receipt: 53.3536), and 58.0983 / 58.1067 for `(1, 400)` (receipt: 58.1010). The receipt prints 16 digits; only 3–5 are meaningful, and "minimal σ" in the tool comment is not exact. The manuscript quotes none of these digits.
*Fix.* Add a `note` or a `[first_pass, last_fail]` bracket to the receipt, or round.

**R2-m9. "Pinned … Python manifests" overstates `requirements.txt`.**
*Where.* `requirements.txt:3–8`; `main.tex:1343`; `README.md:11`.
*Issue.* The file gives lower bounds (`numpy>=1.26`, …), not the versions used; no receipt records library versions. It does cover every third-party import of the three Python tools.
*Fix.* Pin the versions that produced the receipts, or write "minimum versions".

**R2-m10. Three different keyword lists.**
`main.tex:65` (8 keywords), `HEXAGON…md:29` (9), `CITATION.cff:26–37` and `.zenodo.json:57–69` (11). Unify.

**R2-m11. PDF and arXiv hygiene.**
1. The shipped PDF and log come from the XeTeX/`fontspec` branch (Tectonic). The pdfLaTeX branch (`main.tex:5–8`), which arXiv uses by default, has not been exercised; "0 Overfull" is established for one engine only.
2. `main.log` has 26 `Underfull \hbox` messages, three with badness 10000 in the first bibliography entry (`:1546–1551`) and one in the Jaswal entry (`:1591–1595`).
3. `pdftitle` (`:18`) reads "Alpoge's" and omits the subtitle.
4. Table 6 (`tab:review-history`) is never referenced in the text.
5. Consider adding MSC 68V20 (formalization of mathematics).

**R2-m12. Erratum line lists are not exhaustive (residue of M6).**
The same overclaiming phrases occur at lines the erratum does not list, e.g. `AbelianDedekindWindows.lean:23, 33, 702` and `TextbookCatalogue.lean:26, 31, 33`. Add them or write "e.g.".

**R2-m13. Prior-art and bibliography precision (residue of M1, M10, m21).** *The first three points trace back to my own Round-1 suggestions, which were flagged there as unchecked.*
1. **Kaczorowski–Pintz** (`:88`, `:91`, `:497–501`; `README.md:37`; `AI_DISCLOSURE…md:57`). The lookup found the interval statement — a sign change in every `[Y^{1−ε}, Y]`, `Y > Y_0(ε)`, "combined with an oscillation of size `x^{θ−ε}`" — in **Part II** (*Acta Math. Hungar.* 49 (1987), 441–453: Theorem and Corollary 1), which is not cited. For the cited Part I, zbMATH (Zbl 0613.10036) and Part I's own introduction describe the result as a `lim inf` count, `V(f, Y) ≥ c log Y`; its Theorem 1 could not be read in either round except through OCR. The theorem's hypotheses also restrict the singularities to non-real points `β_ν ± iγ_ν`, `γ_ν > 0`, so the contrapositive covers non-real zeros only, and their `θ` is the abscissa of regularity, not a point with "a singularity to the right of" it. *Fix:* check Part I, Theorem 1 in print; cite Part II for the interval form; add the hypothesis in one clause.
2. **Ruzsa** (`:88`, `:318`). "General invariant linear equations" overstates. Ruzsa writes that Behrend's method "does not work for every equation but it can be extended to a class" (Theorem 2.3: equations `a_1x_1 + … + a_lx_l = by` with `a_1 + … + a_l = b`). Each single `NoRel` relation is of that type, which is worth saying. *Fix:* "to a class of invariant linear equations (type `(l,1)`)".
3. **Ingham** (`:92`, `:829–830`). The contemporary review states the theorem for `π(x) − li x` on intervals `(x, Ax)`; the `ψ(x) − x` form is how later sources (Montgomery–Vaughan, Theorem 15.8; arXiv:2408.10399) quote it. The volume is dated 1935 by the publisher and 1936 by zbMATH and common usage. *Fix:* name both functions or cite the secondary source for the `ψ` form.
4. **`con-leche`, `con-ron`** (`:1622–1632`). "Lean FRO / Lean Community" is not supported: both repositories are under `leanprover`, and their READMEs name supervision by J. Breitner at the Lean FRO. The checkers have been part of the release toolchain since Lean 4.35.0.
5. **Miller–Stanton** (`:412–413`). "Where the general `q`-analogue over `ℤ[a,q]` is sketched at `a = 2, q = 1`" reads as if the paper treated that specialization; it does not. Theorem 7's numbering was confirmed on arXiv v1 only.
6. The Jaswal PDF is identified by two dates but not by digest (current file: 899,971 bytes, SHA-256 `58901a93fae92e92e01e71c8ce46d872556c975726196be51c462c37a3912fea`). `nanoda2026` carries the year 2026 for a repository created in 2020.

**R2-m14. `ReadonlyArchive_portable.c` [COI].**
*Where.* `tools/ReadonlyArchive_portable.c:3`, `:8`, `:42`, `:142–145`, `:179`.
1. The header says the Windows branch was "tested in live cut runs". The file was edited after those runs (argument list reduced from three to two, assertion and guard added; mtime 26 Nov 02:57, later than every archive-linked receipt), so the shipped source has been compiled on neither platform as it stands.
2. The build hint "Link with `-Wl,--wrap=…` (or `-DALPOGE_EXPLICIT`)" is wrong for the shipped frontend, which binds `alpoge_read_module`; only `-DALPOGE_EXPLICIT` defines that symbol.
3. The wrapper maps strictly read-only, whereas (per the tools review) stock Lean maps copy-on-write; a runtime write into region memory would fault. The fallback for non-empty `deps` avoids the relocation case, but the difference deserves a comment.
*Fix.* Three comment-level edits.

**R2-m15. Axiom evidence for the 21 `AlpogeHumanCore` targets.**
*Where.* `main.tex:79`, `:1281`; `GOAL_B_DUAL_LAYER_VERIFICATION.json`.
*Issue.* The receipt holds `#print axioms` output for 7 of the 21 targets. For the other 14 the claim rests on `nanoda_bin` running with `unpermitted_axiom_hard_error: true`, but the configuration used on 25 November is recorded in no receipt, only in the tool sources.
*Fix.* Say so in `:1281`, or add the configuration (or a `#print axioms` log for all 21) to the receipts on the next run.

**R2-m16. Small wording and packaging points.**
1. Abstract (`:59`), Table 1 (`:129`) and `README.md:24` say "formal one-sided variant of Ingham's theorem"; the Lean statement is an abstract almost-periodicity lemma with no `ζ` in it, as `:92` and `:871` say correctly ("abstract", "mechanism").
2. `main.tex:1343` leaves the GitHub URL and Zenodo DOI "to be inserted upon public deposit". Inserting them changes `main.tex`, the PDF, the manifest, the zip and the commit. Reserve the DOI first, insert, rebuild, re-verify, then publish. `CITATION.cff` has no `repository-code` or `doi` yet.
3. `LICENSE-CC-BY-4.0.txt` is a 583-byte notice with a link, not the licence text.

**R2-m17. Shipped tools and archived receipts have drifted apart (residue of M8.10, M8.11, M5.4).**
*Where.* `main.tex:1275`; `tools/verify_lean5.py`, `tools/reproduce_lean4.py`, `tools/SliceFrontendV2_OSS.lean:336–345`, `tools/joint_multicut_bfs.py:184–211`, `tools/probe_alpoge_frontiers.py:3`, `:463–466`, `tools/w4_superosc_density_check.py:20–44`.
1. `verify_lean5.py` was edited on 26 Nov 02:57; the newest five-checker receipt is from 25 Nov 20:11. `main.tex:1275` says the modules were checked "via `tools/verify_lean5.py`" without saying "an earlier revision of".
2. Three receipts cannot be emitted by the shipped tools: `joint_multicut_bfs.json` (16 cases and 2 top-level keys; the script defines 17 cases and writes 6 keys including the DAG digests), the two slice receipts (keys `mode/exit/slice_sec/…`; the shipped frontend writes `tool/lean_version/setup_path/…`), and `GOAL_B_21_TARGETS.json` (hand-authored, no generator). The manuscript discloses the first two cases in substance (`:1264`, `:1267`).
3. Nine bare `assert`s remain: four in `w4_superosc_density_check.py` (`:20`, `:21`, `:34`, `:44`), where they are the script's only checks, four in `probe_alpoge_frontiers.py` (`:100`, `:383`, `:385`, `:387`) and one in `joint_multicut_bfs.py` (`:78`). They vanish under `python -O`.
4. `probe_alpoge_frontiers.py` says "Nothing here modifies any source repository" (`:3`) but overwrites the tracked receipt in place (`:464–466`) and embeds a `seconds` field (`:463`) that prevents byte-reproducible output.
*Fix.* One clause in `:1275`; replace the asserts by explicit exits; write the probe output to a path given on the command line.

**R2-m18. Packaging scripts outside the release (hazard for the next rebuild).**
*Where.* `stage_artifacts.py:77–81`, `:126`, `:134–140`, `:142`, `:188`; `finalize_release.py:308`; `WIKI/STAGED_INVENTORY.json`.
*Issue.* `stage_artifacts.py` is stale. A re-run would delete `receipts/` and restore 34 of the 36 files (losing `GOAL_B_21_TARGETS.json` and `host_thick_archive_ref.json`), overwrite the patched tools from upstream copies, and overwrite `lake-manifest.json` with the other project's manifest — undoing three Round-1 fixes. Its comments still say "26-line" and "34 JSON files"; the inventory still says 34. `finalize_release.py` stages with `git add -A` and no allow-list, so any stray non-ignored file would be committed, hashed and zipped.
*Fix.* Do not re-run `stage_artifacts.py` as it stands; retire it or bring it in line with the release; add an allow-list or an expected-count assertion to `finalize_release.py`.

---

## 6. Cross-document consistency

| Fact | `main.tex` | `README.md` | `CITATION.cff` | `.zenodo.json` | `AI_DISCLOSURE` | `HEXAGON` | Consistent? |
|---|---|---|---|---|---|---|---|
| Number of AI systems/interfaces | four (`:1313`) | four (`:9`) | — | four (`:6`) | four (`:12`) | four (`:33`) | yes |
| Model identifiers (Gemini 4 Neon; gpt-6.1-terra / gpt-6.2-astra, codex-cli 0.171; ChatGPT web, 26 Nov 2026; claude-sonnet-5-5 / opus / fable, claude-cli 2.1.332) | `:1315–1318` | `:9` | — | `:6` | `:18–21` | `:33` | yes |
| Roles (authorship, review rounds, exclusions) | `:1315–1318` | summary | — | summary | `:18–21` | `:33` | yes |
| Review rounds and verdicts (R1a 3/13/22, R1b 1/16/12, R1c major revision, R2a 2/12/23) | `:1328–1331` | names (`:52`) | — | "4 … reports" | `:27–30` | `:33` | yes |
| "Human peer review has not yet been performed" | `:1334`, `:1338` | `:9` | `:2`, `:25` | `:6` | `:61` | `:13`, `:33` | yes |
| 30 Lean files | yes | yes | — | yes | yes | — | yes |
| 14 primary modules | yes | yes | — | yes | yes | yes | yes |
| 147 targets | yes | yes | — | yes | 103 + 44 | yes | yes |
| 36 receipts | yes | yes | — | yes | yes | yes | yes |
| 4 reviews | yes | yes | — | yes | yes | yes | yes |
| Licences (Apache-2.0 code, CC BY 4.0 text) | `:1343` | `:86–87` | `:2`, `:13` | `license` + description | `:6` | `:12` | yes (single-field limitation explained) |
| Conditional GRH; unattained supremum open; live cut "reported"; 13 + 1 fields; RH-equivalent record; reproduction not yet executed | yes | yes | — | yes | yes | short form | yes |
| Title, date, author, affiliation, ORCID, e-mail | yes | yes | yes | yes (no e-mail) | yes | yes | yes |
| Kozma–Oravecz year | 2002/2003 | 2002/2003 | 2003 | 2002/2003 | 2002/2003 | — | yes |
| MSC 2020 | `:64` | — | — | — | — | `:28` | yes |
| Keywords | 8 | — | 11 | 11 | — | 9 | **no** (R2-m10) |

The ORCID iD passes its ISO 7064 check digit.

---

## 7. Readiness for publication

**Hexagon.** Ready after text-only edits: R2-m5 (status row for this round), R2-m4, R2-m6, R2-m7, R2-m13, R2-m16.1. None changes a theorem. The source is a single ASCII `main.tex`, the abstract and AI-disclosure field are consistent with it, and the PDF is clean. I know Hexagon's submission rules only from `HEXAGON_SUBMISSION_METADATA.md`.

**GitHub + Zenodo (DOI).** The integrity pipeline is sound; I could find no way to make the manifest fail. **Do not mint the DOI yet.**
- Required first: R2-m1 (private link).
- Strongly recommended first: R2-m2 (one real run of the runner, log shipped) and R2-m3 (fix or remove the Lake targets).
- Then insert the reserved DOI and repository URL (R2-m16.2), add this report under `reviews/`, update the counts (R2-m5), and re-run `finalize_release.py` only (see R2-m18). Its parity checks re-establish everything in §3.1.

**arXiv (`math.NT`, cross-list `cs.LO`).** The abstract fits (1,839 < 1,920). Compile once with pdfLaTeX before uploading (R2-m11.1). Two things are outside this audit and are the author's call: a first-time submitter to `math.NT` may need an endorsement, and a wholly AI-generated manuscript with "Riemann Hypothesis" in the title may be reclassified or held by moderators. I did not check arXiv's current policy on either point; the explicit AI disclosure and the conditional framing of every GRH statement should help.

---

## 8. Prioritised patch list

1. **R2-m1** — remove the private link from `reviews/R1c…md:15`; decide on the paths in `R1a:274`, `R1b:57`.
2. **R2-m2** — run `tools/reproduce_lean4.py` once on the staged tree; ship the log; make export mismatches fail; align the `-D` sentence with the code.
3. **R2-m3** — fix or delete the `[[lean_lib]]` stanzas; align the three documents.
4. **R2-m13** — check Kaczorowski–Pintz Part I in print and cite Part II; soften the Ruzsa clause; name both functions for Ingham; correct the `con-leche`/`con-ron` attribution.
5. **R2-m5**, **R2-m4** — add this round to the review table; correct the provenance sentences.
6. **R2-m6**, **R2-m7**, **R2-m15**, **R2-m16.1** — flag the unrecorded figures; reword the RH-equivalence, the axiom evidence and the Ingham phrase.
7. **R2-m8 … R2-m12**, **R2-m14**, **R2-m16.2–3**, **R2-m17** — receipt note, requirements wording, keywords, PDF hygiene, erratum lines, C header, DOI cycle, tool drift.
8. **R2-m18** — retire or repair `stage_artifacts.py` before any rebuild. After any change to a tracked file, run `finalize_release.py` last; it rebuilds the manifest from `git ls-files` and re-checks archive and zip parity.

---

## 9. Sources consulted online

Opened by me:
- Upstream repository at the pinned commit: [HostThickExists.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/79c751e0b0a5ea3bbfc20198c852fa85f28661e6/src/Formalism/FrobeniusOrbits/HostThickExists.lean), [ThickExists.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/79c751e0b0a5ea3bbfc20198c852fa85f28661e6/src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean), [verification/NOTES.md](https://github.com/leanprover-community/riemann-hypothesis/blob/79c751e0b0a5ea3bbfc20198c852fa85f28661e6/verification/NOTES.md).
- [Sutherland's verification page](https://math.mit.edu/~drew/grh/index.html).
- Crossref records for DOIs `10.1007/s00605-017-1082-6`, `10.14321/realanalexch.28.2.0447`, `10.1109/TSP.2006.877642`, `10.4153/CJM-1953-027-0`, and the search that returned `10.1007/BF01949062` and `10.1007/BF01951008` (Kaczorowski–Pintz I and II).
- zbMATH Open API records for Ingham 1936, Kaczorowski 1984, Kaczorowski–Pintz 1986 and 1987, Ruzsa 1993.
- GitHub: [nanoda_lib](https://github.com/ammkrn/nanoda_lib), [con-leche](https://github.com/leanprover/con-leche), [con-ron](https://github.com/leanprover/con-ron).
- [Jaswal's PDF](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf) (HTTP headers and digest only).

Opened by the lookup agent:
- [Alpöge's note](https://alpo.ge/remark.pdf); the [community repository](https://github.com/leanprover-community/riemann-hypothesis) and its commit page; [Slijepčević, Hexagon 2611.00812v1](https://hexagonmath.org/2611.00812v1).
- Springer pages and previews for [Kaczorowski–Pintz I](https://link.springer.com/article/10.1007/BF01949062) and II (`10.1007/BF01951008`); [IMPAN page for Ingham](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/1/2/93180/a-note-on-the-distribution-of-primes); [arXiv:2408.10399](https://arxiv.org/abs/2408.10399); Montgomery–Vaughan, chapter 15 (author's copy); Pintz, *Astérisque* 41–42 (1977).
- [Ruzsa 1993 (full text)](https://bibliotekanauki.pl/articles/1391676.pdf); [Moser 1953 (Cambridge Core)](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/on-nonaveraging-sets-of-integers/8EEC5A032BCEA2A71CED8677D6574DBD); [Miller–Stanton, arXiv:1704.03539](https://arxiv.org/abs/1704.03539); [Kozma–Oravecz, arXiv:math/0601021](https://arxiv.org/abs/math/0601021).
- Lean release notes for [v4.35.0](https://lean-lang.org/doc/reference/4.36.0/releases/v4.35.0/) and [v4.36.0](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/); [arXiv submission guidelines](https://info.arxiv.org/help/prep.html).
