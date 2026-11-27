# Adversarial Referee Audit — Paper #2, v2 — Claude Code (`fable`, max effort), Round 1

**Object reviewed:** `paper/main.tex` (1,593 lines, SHA-256 `408070dc…`), `paper/main.pdf` (32 pp., `21ae124e…`), `github_zenodo_release/` (git `dd459a8`, tag `v1.0.0`), `zenodo_release_v1.0.0.zip`, `hexagon_submission/`.
**Date of audit:** 2026-11-26. **Mode:** read-only; no project file was modified; this file is the only output.

---

## 0. Verdict

### **REVISE**

The mathematics in Sections 2–4 survived a line-by-line check: I found **no false theorem statement and no broken step** in Proposition 2.5, the Cramér closed form, Lemma 3.2 / Theorem 3.3, Proposition 4.2 or Corollary 4.4, and **all 11 rows of the Lean-signature table match the `.lean` sources**. All 88 manifest digests, both zip archives and every count (30 / 14 / 147 / 34 / 88) reconcile with the working tree and the Zenodo zip — but not with the git repository (**E1**).

The verdict is nevertheless REVISE, because of two release blockers and a cluster of major defects that are all fixable without new mathematics:

| Class | Count | Nature |
|---|---|---|
| **Critical (E)** | 2 | the integrity manifest fails on a clone of the tagged repository for 40 of 88 entries (37 files committed with different line endings, 3 untracked bytecode files, one stale); AI-provenance declaration is contradicted by the project's own record |
| **Major (M)** | 12 | prior art (Ingham 1936 omitted; Kaczorowski–Pintz 1986 under-credited); printed proof of Thm 3.3 diverges from the Lean proof and uses undefined symbols; a cited Lean identifier does not exist; `C = 12` vs `C = 32` still unverifiable; live-cut "Theorem" not reproducible; scope erratum incomplete; RH-equivalent hypothesis presented as a headline theorem; reproducibility pins and runner defects; untiered archive claims; inaccurate upstream and bibliographic attributions; Section 5 numbers that contradict the receipts (14 vs 13 dead fields, `UnusedSlot33`, 105,506); a mischaracterised and partly invalid Cramér receipt |
| **Minor (m)** | 23 | notation, small proof gaps, metadata drift, bibliography |

Nothing below requires re-running a proof checker except where a fix edits a byte-pinned `.lean` file.

---

## 1. Conflict-of-interest disclosure and limits of this audit

**COI.** This referee is an Anthropic Claude model. Earlier Claude sessions **authored** the following components of the artifact under review: `KLevelChainIIArcs.lean`, the five `ClaudeAutopsy` modules, `CertificateGroundingFamP.lean`, `tools/ReadonlyArchive_portable.c`, `PrincipalizationCertRepro.lean` (with its two control modules), and the 133 `PhiData` Smith-normal-form runs (`c1_gluing_*.json`). An earlier Claude session also wrote one of the two pre-release referee reports (`WIKI/REFEREE_AUDIT_CLAUDE_PAPER2.md`). For those components this report is **not independent**; I checked them to the same standard, but a non-Claude reviewer should own the final sign-off on them. Findings touching Claude-authored material are marked **[COI]**.

**What I did not do.**
- I did not run `lean`, `leanchecker`, `lake`, any export checker or `SliceFrontend*`. Every statement about checker outcomes rests on the archived receipts, which I parsed but cannot re-derive.
- Alpöge's archive (`79c751e0`) and `dag_cache.npz` are not in the bundle. Every claim about the *content* of the archive (definitions, line numbers, case structure, roles of leaves) is unverified by me.
- My own knowledge ends before the 2026 sources cited (Alpöge, Jaswal, Slijepčević, Sutherland, `con-leche`/`con-ron`). Their existence and the cited passages were checked online by a delegated lookup agent (results in **M10**); I did not read those pages myself, and two older papers (Moser, Kaczorowski–Pintz) were read only through OCR of scans.
- Numerical checks were done with 50-digit `decimal` arithmetic in inline Python; nothing was written to disk.
- Three delegated sub-agents (also Claude) did the web lookups, the number-by-number comparison of Sections 5–6 with the receipts, and a code review of the tools. Their results are attributed where used. I re-derived every item that is classified E, and the decisive facts of M11 and M12, from the files myself; items marked "per the agent" or "agent-reported" I did not.

**A further non-independence.** According to that lookup, the upstream announcement (`alpo.ge/remark.pdf`) states that the proof and its formalization were produced "working with Claude". Judgements in this report about the upstream archive are therefore also not those of a fully independent party.

---

## 2. What was verified and found correct

### 2.1 Mathematics (checked by hand and, where numeric, by computation)

| Item | Result |
|---|---|
| Lemma 2.1, Thm 2.2 (signed digit construction) | Correct. `jD = i(i−j)Σw²` verified; range bound `(r+1)d²B^r` verified; the `{0,2,5}`, `L = 3` example is right (`3·(0−2) = (−2)·(5−2)`). |
| Thm 2.3 (host density, `C = 12`) | Correct. `A² > 48`; `log D ≤ (2r+1)H`; `(A²−2A−1)H ≥ (r+2)log 2`; loss `≤ 6AH ≤ 6√3·√(log n·log L) ≈ 10.4√(…) ≤ 12√(…)`. The factor `1/L` is pure slack. |
| Thm 2.4, `K = 2` equivalence, `K = 3` example | Correct (`(0,2,0)` pairwise compatible, not liftable since `X(X−4) ∣ f ⇒ 4 ∣ f(2)`; `−X(X−4)` lifts `(0,4,0)`). |
| **Prop 2.5** (all-`K` SNF of `Λ_K`) | **Rigorous.** `P_j(2i) = 2^j j! C(i,j)`; evaluation matrix `= L·diag(2^j j!)` with `L` unitriangular; `2^j j! ∣ 2^{j+1}(j+1)!`; `e(K) = a_{K−1}`; Legendre gives `2(K−1) − s_2(K−1)`. Closure step is valid: evaluation at `x_i ∈ 2ℤ_2` converges, partial sums lie in a finitely generated (hence compact, closed) `ℤ_2`-module. Table 2 recomputed for `K = 2..8`: valuations, `v_2(index)` (1, 4, 8, 15, 23, 33, 44), `e(K)` and `(K−1)d` all match. |
| **Cramér closed form** | Identity `J(t) − log(σ/(σ−2)) = J(a) − 2a/σ` holds exactly (the two `log(1−2/σ)` terms cancel). `σ_rate = max(2a_∓/J(a_∓))`; the `a_+` branch is always the binding one. Recomputed: `σ_rate(1) = 58.413866675`, ratio `2.739075653`; `σ_rate(1/64) = 67426.443643052`, ratio `2.255912025`. All four printed values are correctly rounded. `σ/σ_rate = (9/4)(1 + δ/6 + O(δ²))`, so "from above" is right. The explicit Chernoff witnesses are also right: `ℓ = 2 + 6/δ` is exactly the value that closes the upper tail, and `σ ≥ ℓ(ℓ−2)` closes the lower one. |
| Mellin identity (Thm 3.3, first display) | Correct, both lines; removable singularity at `s = 1`; residue `−h/[ρ(ρ−1)]`, positive at real `ρ ∈ (0,1)`. |
| **Lemma 3.2 (a)–(c)** vs Lean | Faithful to `landau_dichotomy_s` (`:729–774`), `landau_nearest_s` (`:776–836`, same `ε`), `landau_pole_asym_s` (`:660–711`). No missing edge case: finiteness uses `D + ε < σ`; equidistant pairs with equal ordinate are excluded by `Re w < σ`. |
| **Thm 3.3** transfer, Lean proof | The Lean proof (`:882–1091`) is sound and I traced every inequality. The *printed* proof is a different matter — see **M2**. |
| Thm 4.1, explicit formula, Mills, Gaussian two-mode | Correct. Residue at `s = 0` is `log 2π`; trivial zeros give `O(e^{−2u})`. |
| Arc bound, remainder identity | Correct: `C(6N,N−1) ≤ 3^{6N}/2^{5N+1}`, hence `¼(729/1024)^N`. |
| **Prop 4.2** (every inequality) | **Correct.** Coefficient formula `(−1)^k C(L+k−1,k) C(6L,5L−k)` verified by double hockey-stick; `Σ|c| = |P(−1)| = Σ_j C(L+j−1,j)2^j ≤ 2^{5L}C(6L,L) ≤ 2^{11L}`; dominance on `I_n`; later blocks on `I_m` via (2); earlier blocks via `b_n − b_m ≥ 4δ_n` and `e^{−4δ_nU_n} ≤ ¼a_n`; `|g_*| ≤ e^u`. **Conjugate pairs:** `Re` contributes the factor ½, so each coefficient yields `½(1/|s−b_n−iω| + 1/|s−b_n+iω|) ≤ 1` once both denominators are `≥ 1`; **no factor 2 is needed in `a_n`**. `L_n/K_n = ⌈nK_n⌉/K_n ≥ n` gives `|Im s ∓ ω| ≥ n − |Im s| > 1`. Small presentational gaps only (**m3**). |
| Pole counting, sparse carrier, converse | Matches Lean (`(10C+13)`, `24K/q`, `4C_0`); arithmetic rechecked. |
| Thm 4.3 (shift averaging), band barrier | Correct; sharpness example correct. |
| **Cor 4.4** | **Correct.** Stieltjes boundary terms are exact because `N(q_0^−) = 0` (checked on a single frequency: `1/T + (1/λ − 1/T) = 1/λ`); `N(T)/T ≤ C_0(1+H)`; integral `= C_0(H + H²/2)`; total `1 + 2H + H²/2`; monotone in `H`, strictness preserved. |

### 2.2 Table `tab:lean-signatures` vs source (all 11 rows)

| # | Identifier | Source | Match |
|---|---|---|---|
| 1 | `sphereFree_hostThickExists_const_twelve` | `core/SphereFreeBehrend.lean:386–390` | exact |
| 2 | `kLevel_constLift_of_pairwise_power` | `core/KLevelPAdicInterpolation.lean:205–209` | exact |
| 3 | `wordShape_of_card_le_two` (+ `arith_R`) | `core/KLevelChainIIArcs.lean:215`, `:315–322` | exact **[COI]** |
| 4 | `selberg_zeroFree_of_lambda_windows` | `core/SelbergPositiveWindowRH.lean:882–885` | exact |
| 5 | `GRH_of_lambda_windows_and_zeroSymmetry` | `core/DedekindAndDirichletWindows.lean:168–172` | exact |
| 6 | `gaussianDedekindZeta_full_GRH_of_lambda_windows` | same, `:573–576` | exact |
| 7 | `abelianQuadFamily_full_GRH_of_lambda_windows` | `core/AbelianDedekindWindows.lean:392–399` | exact |
| 8 | `RH_iff_oneSidedWindowsLambda` | `companion/GeneralizedWindowRH.lean:1014–1015` | exact |
| 9 | `attained_supremum_contradicts_subpoly_windows` | `core/SubPolynomialWindowRH.lean:326–329` | exact |
| 10 | `trigPoly_nonneg_width_lt_pi_sum_inv` | `core/SubPolyZetaDensityBarriers.lean:760–765` | exact |
| 11 | `humanCore_riemannHypothesis` | `companion/AlpogeHumanCore/RHAndSharpPrimes.lean:58` | exact (but see **M7**) |

No missing hypothesis, no simplified type, no wrong module. The character tables for `χ_{−3}, χ_5, χ_{12}, χ_{−15}` are the correct Kronecker symbols, and the five products of Table 3 are the right ones.

### 2.3 Integrity and counts

- `SHA256SUMS.txt`: 88 entries, 88/88 match the working tree. Zenodo zip: 89 members, all match; zip and Hexagon zip digests match `FINAL_RELEASE_VERIFICATION.json`; `hexagon_source.zip/main.tex` is byte-identical to `paper/main.tex`; git HEAD = tag `v1.0.0` = `dd459a8`. The committed blobs are a different matter (**E1**).
- 30 `.lean` under `lean/` (8 + 6 + 7 + 6 + 3); line totals 5,670 / 2,396 / 5,976 / 972 / 87 = 15,101; 34 receipts (11 + 3 + 5 + 6 + 9); 8 tools.
- Targets: 10 + 8 + 19 + 13 + 13 + 14 + 11 + 15 = 103; 18 + 21 + 5 = 44; total 147. Every receipt's `source_sha256` equals the staged file; all 14 modules show exit 0 on all five runs; `PrincipalizationCertRepro` shows `con-leche`/`con-ron` exit 2 as stated. Export bytes sum to 2,870,657,457.
- `CertificateGrounding.lean`: 60 fields, 145 distinct leaves, 18 singletons, 42 conjunctions, pillars 23/12/9/8/8, 141 + 4. **All 60 rows of Appendix A have the same leaf count as the Lean schema.** The five calibrated clusters name declarations that are present in the schema.
- `CutClosedRH.audit.json` supports 1,477,330 / 151,600, 1,477,360 / 151,602, 1,263,979 / 146,187, and exactly the three absent landmarks named.
- PDF: 32 pages, abstract ends on page 1, no overfull boxes, no undefined references, all 21 bibitems cited and all citations resolved. TeX abstract and Hexagon plain-text abstract are word-identical.
- Prior audits: counts `3 E / 13 M / 22 m` (Claude) and `1 E / 16 M / 12 m` (Codex) match the disclosure.

---

## 3. Critical findings (E)

### E1. The integrity manifest cannot be verified from the git repository: 37 tracked files are committed with different bytes, and 3 manifest entries are untracked bytecode

**Where.** `github_zenodo_release/SHA256SUMS.txt` (all of it; `:78–80` for the bytecode); `.gitignore:5–6`; no `.gitattributes`; `README.md:52`; `main.tex:1275`, `:1437`; `zenodo_release_v1.0.0.zip`; `FINAL_RELEASE_VERIFICATION.json` (`sha256sums_entries: 88`, `zenodo_zip_files: 89`).

**Facts (line endings; found by the tools-review agent, re-verified by me with `git cat-file`).**
- The repository has `core.autocrlf=true` in effect and no `.gitattributes`. For **37 of the 86 tracked files** the committed blob has LF line endings while the working-tree file that was hashed into the manifest has CRLF. The SHA-256 of the committed blob therefore differs from the manifest for all 37: 32 of the 34 receipts, `LICENSE`, `lean/archive_linked/AlpogeHumanCore/CertificateGrounding.lean`, `lean/companion/CertificateGroundingFamP.lean`, `tools/probe_alpoge_frontiers.py` and `tools/SliceFrontendV2_OSS.lean`.
- No checkout setting reproduces the hashed tree: an LF checkout mismatches on those 37; a CRLF-converting checkout mismatches on the files that were hashed with LF.
- Consequence for the paper: `CertificateGroundingFamP.lean` is a Tier (A) module, and its receipt's `source_sha256` (`6455c90c…`, printed in the ledger at `main.tex:1459`) matches only the CRLF bytes. The file a reader obtains from the git tag has a different digest. The same holds for `CertificateGrounding.lean` (`7efcb348…`, `:1467`, and the "preserved byte-for-byte" statement at `:1204`) and for the receipt digest `c30d43f3…` (`:1468`). The sentence "every `src` and `rcpt` prefix matches … byte for byte" (`:1437`) is true of the Zenodo zip and false of the repository.

**Facts (bytecode).**
1. Three of the 88 manifest entries are `tools/__pycache__/{joint_multicut_bfs,reproduce_lean4,verify_lean5}.cpython-314.pyc`.
2. `.gitignore` excludes `__pycache__/` and `*.pyc`. `git ls-files` returns 86 paths; `git status --ignored` shows `!! tools/__pycache__/`. So tag `v1.0.0` on GitHub will hold 86 files while the Zenodo zip of the "same" release holds 89.
3. On a fresh clone, `sha256sum -c SHA256SUMS.txt` fails on three missing files. `README.md:52` calls the manifest "complete … of every file in this release".
4. `reproduce_lean4.cpython-314.pyc` is **stale**. Its header records a source of 9,366 bytes with mtime 01:07:43; the shipped `reproduce_lean4.py` is 10,390 bytes, mtime 01:11:07. The archive therefore pins the digest of a binary compiled from a version of the script that is not in the release.
5. All three `.pyc` files embed the producer's Windows user name in their path strings (reported by the cross-check agent).

**Why critical.** The paper's reproducibility argument ends in "authenticated by `SHA256SUMS.txt`" (`main.tex:1275`). On a clone of the tagged repository, 40 of the 88 entries fail (37 mismatches, 3 missing), including the source of a five-checker module and almost every receipt. The manifest also hashes derived, interpreter-specific, partly stale binaries, and the headline count "88" is inflated by 3.

**Fix.** Add `.gitattributes` with `* -text` (so that git stores exactly the hashed bytes) and re-commit; delete `tools/__pycache__/` and run the packaging scripts with `python -B`; build the manifest from `git ls-files` rather than from a directory walk; regenerate `SHA256SUMS.txt` (85 entries), the zip (86 files) and `FINAL_RELEASE_VERIFICATION.json`; re-tag; then verify the manifest against `git archive HEAD` and against the zip, and assert `set(manifest) == set(git ls-files) − {SHA256SUMS.txt}`.

### E2. The AI-provenance declaration is contradicted by the project's own record

**Where.** `main.tex:45` (footnote), `:59`, `:1269–1275`; `README.md:9`, `:53`; `AI_DISCLOSURE_AND_PROVENANCE.md:12–20`; `HEXAGON_SUBMISSION_METADATA.md:37`; `.zenodo.json:5`.

**Facts.**
1. All five documents say the work was executed by **three** AI systems and (Hexagon field) that "**Both** pre-release AI reviews returned REVISE and all reported Critical, Major, and Minor findings were resolved before release."
2. The brief for this round (`WIKI/MISSION_CLAUDE_FABLE_R1.md:9`) states that v2 "already incorporates earlier fixes from Claude Sonnet, OpenAI Codex, **and a Web ChatGPT review**", and credits that review with Moser 1953, the exact Cramér closed form, the Miller–Stanton all-`K` Smith proof, the Kozma–Oravecz page range, Kaczorowski–Pintz 1986, the Appendix A calibration and the exact Lean signatures. The string "ChatGPT" occurs in none of the five documents. `main.tex:1272` credits prior-art identification of `jaswal2026`, `hexagon2611`, `kozma2006` to Codex and credits nobody for Moser, Miller–Stanton or Kaczorowski–Pintz.
3. No document says which system wrote the v2-only mathematics (proof of Prop 2.5, Lemma 3.2, the expanded proof of Thm 3.3, Prop 4.2, Cor 4.4). Section 6.2 attributes "technical drafting of Sections 2–4" to Codex and "post-review patching" to Gemini; it does not say which of them, or which other system, wrote the new proofs.
4. `main.tex:1273` already lists `fable` as a Claude reviewer. That is this round, whose findings are by definition not yet resolved. The README, the disclosure and the Hexagon field list only `claude-sonnet-5-5 / opus`.
5. "All resolved" is not accurate even for the first two rounds: prior finding m12 (the `C = 32` witness is unverifiable from the release) is still open — see **M4**.
6. The two referee reports cited by name in the disclosure are not in the release, so "all resolved" cannot be audited by a reader.

**Evidence caveat.** Point 2 rests on the mission brief, not on an archived transcript. If the brief is wrong, drop point 2; points 3–6 stand on their own.

**Why critical.** The Hexagon AI-disclosure field is a formal declaration, and provenance is one of the paper's stated subjects ("part of a broader research project investigating the respective competencies of humans and large language models"). An incomplete list of contributing systems, and an "all findings resolved" statement that predates two further review rounds, must not be submitted.

**Fix.** In all five documents: (a) list every system and interface that contributed, with model identifier and date, including the ChatGPT web review; (b) add a review-history table (round, reviewer, verdict, E/M/m counts, status); (c) state who authored each v2 addition; (d) replace "both … all resolved" by a statement that is true at release time; (e) ship the referee reports, or their SHA-256 digests, under `receipts/reviews/`; (f) make the model lists identical across documents.

---

## 4. Major findings (M)

### M1. Prior art: Ingham (1936) is omitted for the attained-supremum theorem; Kaczorowski–Pintz (1986) is under-credited for power windows

**Where.** `main.tex:57` (abstract iii), `:87`, `:124`, `:803–863`, `:1428`; bibliography.

**Issue.** Section 4.1 proves that if the rightmost real part `B` is attained, almost periodicity of the boundary series forces positive spikes in every interval of fixed log-length, so one-sided ceilings fail already at constant width. This is the one-sided, smoothed form of a classical theorem: A. E. Ingham, *A note on the distribution of primes*, Acta Arith. **1** (1936), 201–211, where the hypothesis is precisely that `Θ = sup Re ρ` is attained and the conclusion is a sign change of `ψ(x) − x` in every interval `[x, Cx]`, hence `V(T) ≫ log T`. The method is the same (Dirichlet/Bohr approximation on the boundary line). The case left open in the paper — unattained supremum — is exactly the case Ingham's theorem leaves open. The paper cites Bohr 1925 and Ingham's 1932 tract, but not this.

*Verification status:* confirmed online (see Sources): the bibliographic data, and the description in arXiv:2408.10399 (introduction, p. 1) that "A. E. Ingham proved in 1936, assuming a kind of quasi-Riemann Hypothesis, that `liminf V(T)/log T` was positive" and that Kaczorowski "nearly 50 years later … proved the same result unconditionally". That the "quasi-Riemann Hypothesis" is attainment of `Θ`, and the `[x, Cx]` formulation, are from memory of the standard account and should be checked against Ingham's paper.

**Fix.** Cite Ingham 1936 in the abstract's clause (iii), the third prior-art bullet, Table 1 and Section 4.1; describe `bohr_positive_syndetic` + `attained_supremum_contradicts_subpoly_windows` as an abstract, machine-checked one-sided variant; add the sentence "no priority is claimed" as was done for Sections 3 and 4.3. Also cite Kaczorowski's unconditional `V(T) ≫ log T` and say in one sentence why a count of sign changes does not settle the one-sided window question that the paper leaves open.

**Second part: Kaczorowski–Pintz 1986 is under-credited for Section 3 (`main.tex:86`, `:492–499`).** The paper attributes "arbitrary `λ > 1`" to the 2026 expositions of Jaswal and Slijepčević and describes Kaczorowski–Pintz as giving sign-change theorems "under their respective oscillation hypotheses, distinct from the explicit one-sided ceiling transfer formalized here". A delegated lookup read Theorem 1 (p. 175) from a scan: for real `f` with Mellin transform `F` regular in `σ > θ` but in no half-plane `σ > θ − ε`, and with only pole or logarithmic singularities in a strip, every interval `[Y^{1−ε}, Y]`, `Y > Y_0(ε)`, contains a sign change "combined with an oscillation of size `x^{θ−ε}`"; Corollary 1 covers `F` meromorphic in `σ ≥ θ − c_0`. If that reading is right, the contrapositive *is* the window transfer for every `λ = 1/(1−ε) > 1` (in ineffective form) and does not need the supremum to be attained. The phenomenon is then forty years old, and what Section 3 adds is the formalization, the explicit Chernoff constants and the positive-coefficient packaging. *Caveat:* the displayed formulas were reconstructed from poor OCR, and a side condition on a real singularity at `θ` was illegible; check against print before rewording.

**Fix (second part).** Replace "distinct from …" by a precise comparison of hypotheses and conclusions, and move the credit for arbitrary `λ > 1` to Kaczorowski–Pintz, keeping Jaswal and Slijepčević as the sources for the character-level statement in Alpöge's framework.

### M2. The printed proof of Theorem 3.3 diverges from the Lean proof and uses undefined symbols

**Where.** `main.tex:676–694` against `lean/core/SelbergPositiveWindowRH.lean:898–1091`. Also `main.tex:619–620`.

1. **Real part vs norm (`:678–680`, `:691`).** The text bounds `A_k + Re(B_k)` and later "adjust[s] the phase". Lean bounds `‖B_k‖ + Re(A_k)` directly (`:898–901`, via `hLnorm` `:956–962`); there is no phase rotation anywhere in the formal proof. Both are valid, but the text should describe what was checked.
2. **Window bound (`:681–682`).** The text says the ceiling "yields an upper bound `O((σ−θ)^{−k})`". Lean does not prove that. It bounds the kernel by its supremum (`kernel_max_s`) times the window length `δU`, and absorbs `|C_w|δU ≤ e^{ηU}` for large `Y` (`:975–1020`). The formal bound is `2e^{ηU}(σ−θ)^{−k}` for every `η > 0`. This is why `e^{ηU}` appears at `:691`; in the text it appears without explanation, three lines after a bound that does not contain it.
3. **Undefined symbols (`:691–693`).** "`… ≤ M(r')^{−k} + C_1 e^{ηU}E^{−k}` with `d < e ≤ E` … Choosing `η = ½ log(e/d)`". Neither `e` nor `E` is defined in the paper, and `e` collides with Euler's number in `e^{ηU}` on the same line. They are the Lean variable names of `landau_contra_s` (`:838`); the instantiation is `e := (d+r)/2` (the paper's `r'`) and `E := σ − θ` (`:1057–1058`, `:1080`).
4. **`D'` (`:690`).** Lean uses no second radius: `landau_cauchy_s` is applied with the same `r' = (d+r)/2` (`:1056`), and the two constants are added (`M + M'`).
5. **Lemma 3.2, first sentence (`:619–620`).** "`Z` … a discrete zero set of a meromorphic continuation `Φ_D`" is wrong as written: `Z` is the zero set of `L`, i.e. the **pole** set of `Φ_D`.

**Why major.** The brief for v2 was an "expanded proof" that can be read against the formalization. As printed, the last step cannot be followed without opening the Lean file.

**Step-by-step map.**

| Printed step (`main.tex`) | Lean (`SelbergPositiveWindowRH.lean`) | Status |
|---|---|---|
| choose `σ > 2`, `C_δ` (`:674–675`) | `landau_tails_s` used at `:893` | agrees |
| differentiate under the integral (`:676–677`) | `hcoeff` `:915–927` via `iteratedDeriv_laplace_s` | agrees |
| combine real-axis and shifted integrals (`:678–680`) | `hLnorm` `:956–962`, `hMre` `:963–967` | norm in Lean, real part in text |
| window bound (`:681–682`) | `hWinInt` `:975–1020` | Lean has the extra factor `e^{ηU}` |
| tails (`:683`) | `hTailInt` `:1021–1027`, `h2` `:1029–1031` | agrees (`σ^{−k} ≤ (σ−θ)^{−k}`) |
| case (ii) (`:685–687`) | `:1069–1091`, `r' = (σ−β+r)/2` | agrees |
| case (i) (`:688–692`) | `:1043–1068`, `r' = (d+r)/2` for both Cauchy bounds | no `D'`; `e`, `E` undefined in text |
| contradiction (`:693–694`) | `landau_contra_s` `:838–873`, `η = ½ log(e/d)` with `e = r'` | agrees once symbols are fixed |

**Fix.** Correct `:619–620`, and replace `:676–694` by a paragraph that follows the formal proof, for example:

> Let `C_0` satisfy `|G_D(e^u)| ≤ C_0 e^{2u}` and write `A_k(z) = (−1)^k Φ_D^{(k)}(z)/k! = ∫_0^∞ G_D(e^u) u^k e^{−zu}/k!\,du` for `Re z > 2`. For every real `γ`, `|A_k(σ+iγ)| + Re A_k(σ) ≤ ∫_0^∞ (|G_D(e^u)| + G_D(e^u)) u^k e^{−σu}/k!\,du`. On a window `[U,(1+δ)U]` the ceiling gives `|G_D| + G_D ≤ 2|C|e^{θu}`, and `u^k e^{−(σ−θ)u}/k! ≤ (σ−θ)^{−k}`, so the window contributes at most `2|C|δU(σ−θ)^{−k} ≤ 2e^{ηU}(σ−θ)^{−k}` once `U` is large in terms of `η > 0`. Off the window the tail lemma gives `2C_0C_δσ^{−k}`. Hence, for every `η > 0` and cofinally many `U`, with `k = ⌈(1+δ/2)σU⌉ ≥ U` and uniformly in `γ`: (∗) `|A_k(σ+iγ)| + Re A_k(σ) ≤ C_1 e^{ηU}(σ−θ)^{−k}`. In case (ii), with `d = σ−β` and `r' = (d+r)/2 ≤ σ−θ`, Lemma 3.2(c) at `z = σ` gives `c_β d^{−(k+1)} − M r'^{−k} ≤ Re A_k(σ)`, and (∗) with `γ = 0` bounds the right side. In case (i), with `d = |z−ρ|` and `r' = (d+r)/2 < D`, Lemma 3.2(c) gives `|c_ρ| d^{−(k+1)} ≤ |A_k(z)| + M r'^{−k}`, Cauchy's estimate on `B(σ, D)` gives `|A_k(σ)| ≤ M' r'^{−k}`, and (∗) yields `|c_ρ| d^{−(k+1)} ≤ (M+M') r'^{−k} + C_1 e^{ηU}(σ−θ)^{−k}`. In both cases `d < r' ≤ σ−θ`; taking `η = ½ log(r'/d)` contradicts `k ≥ U → ∞` (`landau_contra_s`).

### M3. A cited Lean identifier does not exist; three statements are stronger in TeX than in Lean

**Where and what.**
1. `main.tex:870` cites `gaussian_mills_bound`. No such declaration exists anywhere in the release. The theorem is `gaussian_mills_tail_le` (`core/SubPolynomialWindowRH.lean:375`; target in the receipt). I extracted all 152 underscore-bearing identifiers typeset in `\texttt` in the manuscript and searched every file of the release for each: exactly two occur nowhere, this one and the next.
2. `main.tex:1220` cites `topCovolSlim2_use_without_res_cut`. The bundle contains only `ClaudeAutopsy.topCovolSlim2_use_without_res` (`A1RedundancyTop.lean:40`); the `_cut` variant is in no file and no receipt (see **M5**). **[COI]**
3. Theorem 4.1 (`:808–810`) asserts `F(u) ≥ F(t_0)/2`. `bohr_positive_syndetic` (`:308–309`) states `∃ L > 0, ∃ η > 0, …`; the value `η = F(t_0)/2` is in the proof term, not the type.
4. `:524–541` and the prior-art bullet (`:86`, "explicit tilted Chernoff witnesses") present `σ = ℓ(1+δ)(2+ℓ)`, `k = ⌈(1+δ/2)σU⌉`, `C_δ` as content of `landau_tails_general`. The theorem type is `∃ σ, 2 < σ ∧ ∃ C, ∀ U ≥ 1, ∃ k, U ≤ k ∧ …` (`GeneralizedWindowRH.lean:100–102`). The paper elsewhere makes a point of `C = 12` being "directly in the Lean theorem type"; by the same standard these witnesses are *not* formal statements. I verified them by hand (§2.1), so the mathematics is fine.
5. `:997–1000` "its exact contribution is `2 max(0, min(…))`" and "the pole accounting is formalized": in Lean `blockPoleCount` is a **definition** (`SubPolyZetaDensityBarriers.lean:160`). Tier (A) covers inequalities about that function and the non-vanishing of the coefficients; that it counts poles of a Laplace transform is Tier (C).

**Fix.** Correct the two names. For 3–4 either add explicit-witness theorems (`bohr_positive_syndetic_half`, `landau_tails_explicit`) and re-run the five checks, or write "the proof uses the witnesses …". For 5 add one sentence.

### M4. `C = 12` versus the archive's `C = 32` is still not verifiable from the release

**Where.** `main.tex:55` (abstract), `:85`, `:99`, `:305–315`; `lean/core/SphereFreeBehrend.lean:32` ("Alpöge's exact `NoRel T L` predicate"); `receipts/computational/c1_line_refs_verified.json`.

**Facts.** The comparison needs three archive facts: the definition of `NoRel`, the statement of `HostThickExists`, and the witness line `refine ⟨32, by norm_num, ?_⟩` in `ThickExists.lean:181–303`. The line-reference receipt verifies 152 references in 37 hashed files; `ThickExists.lean` is not among them and none of the 152 needles concerns it. Nothing checks that `AlpogeSphereFreeBehrend.NoRel` is the archive's predicate. The earlier Claude audit raised this as m12; the disclosure says it was resolved.

**Why major.** It is the first numerical claim of the abstract.

**Fix.** (a) Add the three references to `c1_line_refs_verified.json` with file digests. (b) Better, add an archive-linked module proving `AlpogeSphereFreeBehrend.NoRel T L ↔ Formalism.FrobeniusOrbits.NoRel T L` and `sphereFree_hostThickExists → HostThickExists` (Tier A*). Until then write "the archive's witness, as read from source (Tier C)".

### M5. The live-cut "Theorem" cannot be reproduced from the release, and part of its statement has no record

**Where.** `main.tex:58`, `:1218–1221`; `receipts/archive_linked/CutClosedRH.audit.json`, `slice_frontend_receipt_P.json`.

**Facts.**
1. None of the cut sources are shipped: not the slimmed `UnitaryGroupThirdPlaceHypotheses`, not the 7 recompiled modules (the receipt holds only their `source_sha256`), not the patched `PrincipalDirect` / `PrincipalSupply`, not `CutClosedRH.lean`, not `topCovolSlim2_use_without_res_cut`. `SliceFrontendV2.exe` is not shipped either (its source is).
2. The audit JSON records names, `accepted: true`, axioms and BFS counts. It does **not** record the type of `AlpogeLiveCutP.closedRH`. That it has type `RiemannHypothesis` is asserted only in prose.
3. The timings 279.0 / 382.7 / 399.3 / 3,141.5 s and the figures 175,042 mappings, 94.32 GB, 124 fallbacks, ≈1,850 decl/s occur in no receipt. The paper says so for the timings, yet states them inside the theorem.
4. Nothing links `CutClosedRH.audit.json` to the seven `.olean` outputs of `slice_frontend_receipt_P.json`, or records which cut was applied. The two slice receipts use keys that the shipped `SliceFrontendV2_OSS.lean` cannot emit, and that file is newer than both receipts, so they were produced by a different build of the tool.
5. The cut removes 14 fields, one of which is projected by a consumer (**M11.1**); "zero consumer edits" is claimed only for the `F` benchmark, and nothing is said for `P`.

**Why major.** This is contribution (iv) of the abstract and is typeset as a theorem at Tier (A*). A reader holding the archive and this release still cannot rebuild it.

**Fix.** Ship the patch set as a diff against `79c751e0`, plus `CutClosedRH.lean` and a receipt containing `#check AlpogeLiveCutP.closedRH`; move unarchived timings out of the theorem; or retitle it "Reported run".

### M6. The scope erratum is incomplete: shipped Tier (A) sources still overclaim or misdescribe themselves

**Where.** `lean/archive_linked/README.md` covers `CertificateGrounding.lean`, one header comment each in `KLevelChainIIArcs.lean` and `RHAndSharpPrimes.lean`, and, generically, references to internal working notes in four other places. It does not cover:

| File:line | Text | Problem |
|---|---|---|
| `core/DedekindAndDirichletWindows.lean:571` | "**Unconditional Full GRH** for `ζ_{ℚ(i)}`, `ζ`, and `L(s,χ_{−4})` from One-Sided λ-Windows" | conditional on windows |
| `core/DedekindAndDirichletWindows.lean:439`; `core/AbelianDedekindWindows.lean:18, 388, 818` | "TRUE FULL GRH", "unconditionally imply", "Unconditional Full GRH for the Degree-4 Cyclotomic Field" | same |
| `core/AbelianDedekindWindows.lean:21` | `not_factorsThrough_of_unit_mod_one` | does not exist; actual `not_factorsThrough_of_nat_witness` (`:427`) |
| `core/SubPolyZetaDensityBarriers.lean:31, 34, 40` | `(12*C+15)`, `sparse_carrier_inductive_existence`, `3*C₀` | theorem proves `(10*C+13)` and `4*C₀`; the named theorem does not exist (the paper correctly calls that step Tier C) |
| `core/SelbergPositiveWindowRH.lean:29` | "automatic Landau positivity for ALL `GL_n` Rankin–Selberg `L`-functions!" | the lemma is `0 ≤ ‖a‖² log p` |
| `companion/AlpogeHumanCore/TextbookCatalogue.lean:2`; `PrincipalReductionEngine.lean:119, 135, 143, 149`; `RHAndSharpPrimes.lean:9–10` | "The 60 Irreducible Classical Textbook Theorems"; "End-to-end clean deduction … from the 60 classical textbook theorems" | the 60 fields are free `Prop`s; the deduction uses only the engine record (the erratum corrects "11" to "12" but not this) |
| `companion/AlpogeHumanCore/FormalismDecompressed.lean:297` | "`2,855` DAG nodes → 28 clean lines" | the structural receipt gives 3,778 for that node |

**Fix.** Extend the erratum to cover these (documentation-only change, then regenerate the manifest), or clean the comments and re-run the five checks.

### M7. `humanCore_riemannHypothesis` is listed as a headline theorem although its hypothesis is equivalent to RH; the target count is padded

**Where.** `main.tex:129`, `:1199`, `:1430`; abstract `:53` ("147 selected targets").

**Facts.**
1. The bundle itself proves `famPSkelEngine : PrincipalWindowsCert → ∀ S, PrincipalArithmeticEngine S` (`CertificateGroundingFamP.lean:121–143`) **[COI]** and `RH_iff_Gz_rpow_bound`. For the schema with all 60 fields `True`, `ClassicalTextbookCore S` is trivial. Hence `Nonempty (PrincipalArithmeticEngine S) ↔ RiemannHypothesis`. The twelve `humanCore_*` theorems are of the form "(RH-equivalent record) → consequence of RH". The paper says the catalogue "is not load-bearing"; it does not say the remaining hypothesis is RH itself.
2. Of the 21 HumanCore targets, `classical_textbook_pillar_census : 23 + 12 + 9 + 8 + 8 = 60 := rfl` (`TextbookCatalogue.lean:185`), `legacy_true_slots_eliminated` and `dead_bundle_field_elimination` (`FormalismDecompressed.lean:360, 367`) are an arithmetic identity and two propositional tautologies. Elsewhere `kappa_window_card_sharp` is `by ring` **[COI]**, and `rankinSelberg_weights_nonneg`, `dedekind_weights_nonneg`, `realDirichletProduct_zeroFree` are one-line facts.
3. The receipt for the 21-target export records only `targets_count: 21`. The names exist only in `tools/reproduce_lean4.py:67–88`, a file modified after staging (see E1).

**Fix.** State the equivalence in Section 5.3 and in the caption of the signature table; move row 11 out of "headline"; either drop "147" from the abstract or add "of which N are definitional or one-line lemmas"; record the 21 names in a receipt.

### M8. Reproducibility: pins are inconsistent, the runner does not do what the paper says, and the documented procedure appears never to have been run

**Where.** `lake-manifest.json:94`, `lakefile.toml:1`; `tools/reproduce_lean4.py`, `tools/verify_lean5.py`, `tools/ReadonlyArchive_portable.c`; `receipts/five_kernel/*`; `README.md:57–74`; `main.tex:1215`, `:1231–1238`, `:1280`.

1. `lake-manifest.json` has top-level `"name": "AlpogeSimplified"`; `lakefile.toml` declares `name = "AlpogeFiveCheckerRelease"`. The manifest was evidently carried over from another package.
2. `lakefile.toml` declares no library target; `lake build` builds nothing from `lean/`. Reproduction depends entirely on `tools/reproduce_lean4.py`.
3. No receipt covers the 7 support modules (5,976 lines) on which all 6 companion modules depend. Their source digests are in the manifest, but nothing ties those sources to the `.olean` files used in the 25 November runs.
4. The checker binaries' sizes and digests (`main.tex:1235–1237`) occur only in prose (`AI_DISCLOSURE…md:30`). No receipt has a tool-version or tool-digest field, and receipts carry no timestamp.
5. All three external checkers consume one `lean4export` output. "Three independent lineages" is fair for the kernels, but the export step is a single point of trust and should be named as such.
6. **The runner does not do what the paper says.** `main.tex:1280` states that `--external-check` "regenerates all `.export` files … and replays them …, matching the receipt sizes and digests in Appendix B". `tools/reproduce_lean4.py:166–193` runs the tools and asserts exit codes only. It never reads `bytes`, `sha256` or declaration counts from a receipt and never compares anything. Whether a rebuilt export is byte-identical is untested.
7. **`all_five_passed` can be true with two checkers.** In `tools/verify_lean5.py:135–136, 188` the flag starts `True` and is cleared only inside the external loop, so a run with `--skip-external` writes `"all_five_passed": true`. The shipped receipts do contain all five sections, so they are unaffected, but the flag is not evidence.
8. All checks in `reproduce_lean4.py` are `assert` statements (`:162, 164, 173, 190, 192, 193`); under `python -O` they vanish and the runner reports success unconditionally.
9. The runner writes `.olean`, `.export` and `nanoda_<module>.json` into `lean/**` (`:154, 168, 174`). `.gitignore` covers the first two but not the `nanoda_*.json` files, which are left untracked in the tree.
10. Receipt schemas differ: `GOAL_C2_VERIFICATION.json` has no `module`, `targets` or `all_five_passed`; `GOAL_B_DUAL_LAYER_VERIFICATION.json` has a third layout. Target lists must be reconstructed by regex (`reproduce_lean4.py:92–100`) or from a hard-coded list (`:67–88`). The shipped `verify_lean5.py` (mtime 26 Nov 01:07) is newer than every five-checker receipt (latest 25 Nov 20:11), so the receipts were written by an earlier version of the harness than the one a reader gets.
11. **[COI]** The generator of the 133 SNF runs (`c1_gluing_*.json`) is not in `tools/`, and those files do not name FLINT. `c1_line_refs_verified.json`, `c1_proof_mass.json` and `x3_superlog_check.json` have no generating script either. `joint_multicut_bfs.json` holds 16 cases and no DAG-cache digests, while the shipped script defines 17 and would write the digests.

12. **The support modules are not built the way the producer built them.** The producer's own project file for `AlpogeSimplified` (outside the release; I read it) sets `[leanOptions] autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`. The release `lakefile.toml` and the runner (`reproduce_lean4.py:155`) pass no options; Lean's default for the last one is 1. Whether the five `AlpogeSimplified.*` modules elaborate under defaults is untested. The runner also skips `leanchecker` for the 7 support modules (`:197`), although `README.md:66–67` says it is run for all 24.
13. **There is no sign that the runner was ever executed on the staged tree.** No `.olean`, `.export` or `nanoda_*.json` exists anywhere under the project directory (checked), although the packager's directory walk would have swept them into the manifest as it did the `.pyc` files. The "clean checkout" procedure of `main.tex:1280` is therefore an untested claim.
14. **[COI]** `tools/ReadonlyArchive_portable.c` (reported by the tools-review agent; I confirmed the signature at `:35`, `:110`): the wrapped function takes `(path, deps, world)`, whereas code generated by Lean 4.33.1 passes two arguments, so the call is undefined behaviour that happens to work on register-argument ABIs; `MAP_NORESERVE` is not POSIX and is unguarded (`:167`); the header offsets assume a 64-bit target without a static assertion; no build instructions are shipped; and nothing indicates that the POSIX branch was ever compiled. "A portable POSIX … implementation" (`main.tex:1215`) is untested.
15. `tools/SliceFrontendV2_OSS.lean` tests landmarks with `visited.contains`, so a misspelt name would be reported as "absent". (The agent confirmed on the producer's DAG that the three absent landmarks do exist, so the 3/21 result is not such an artefact.)
16. `finalize_release.py`'s `ALL_CHECKS_PASSED` compares digests, recorded exit codes and self-reported flags; it runs no checker; the value 14 is a literal, and 88 / 89 are measured but not asserted. The Python tools need Python ≥ 3.10 and unpinned `numpy`, `numba`, `python-flint`, `mpmath`; there is no requirements file.

Build order in the runner is a valid topological order for the actual `import` lines of all 24 archive-free modules (checked), and the `nanoda` configuration it writes does contain the three-axiom whitelist and `unpermitted_axiom_hard_error: true`. The agent also confirmed, against producer-side files outside the release, that the six binary sizes and digest prefixes of `main.tex:1235–1237` are accurate, that six sampled exports match their receipts, and that the hard-coded 21-target list equals the producer's original export list.

**Fix.** Regenerate the manifest for this package; add `[[lean_lib]]` entries with `srcDir`; emit receipts for the support modules; add `tool_sha256`, `tool_version`, `utc` fields to the receipt schema; add one sentence on `lean4export`; make `--external-check` compare `bytes`/`sha256`/declaration counts with the receipts and report differences (or delete the phrase "matching the receipt sizes and digests"); compute `all_five_passed` from the five recorded exit codes; replace `assert` by explicit exits; ignore or clean `nanoda_*.json`; unify the receipt schema; restore the `[leanOptions]` block (or pass the `-D` flags) and run `leanchecker` on the support modules; **run the documented procedure once from a fresh clone on a second machine and ship its log**; fix the C signature, guard `MAP_NORESERVE`, add a 64-bit static assertion and build commands; add a requirements file.

### M9. Archive-semantics claims without tier or record

**Where.** `main.tex:1182`; `:1393–1401` (columns "Relationship" and "Actual role"); `:72`.

Section 1.1 promises that "every claim in this paper is assigned to one of four explicit tiers". The first paragraph of Section 5.2 (collapse at `ψ = 1`, `ord = 2^e`, Case III empty "uniquely among the six Selmer cases", which cases stay active and why, parities of `χ_{−q}, χ_{−d}, χ_{qd}`) has no tier and no receipt. The archive-free lemmas with matching names (`principal_frame_exact_dyadic_order`, `principal_selmer_caseIII_empty`) are elementary facts about integers and do not establish what the archive does. The same holds for the two right-hand columns of the calibration table: the cluster-to-declaration mapping is verified (§2.3), but "weaker surrogate", "specialized quantitative wrapper", "tailored to Cases I, II, V, Z" are source-reading judgements. Similarly **[COI]**, `ClaudeAutopsy.growth_inequality_forces_m` (`A3Barrier.lean:24`) is a statement in real arithmetic with no archive constant in its type; that its hypotheses are "the archive's final inequality" (`main.tex:1188`) is asserted in a docstring, and only the companion `sizeWindows_m` actually mentions the archive's `SizeWindows`. And "`windows_constant_one` (`PrincipalDirect.lean:494–498`) calls `principal_family`" (`:1204`) has no record; the structural receipt lists `windows_constant_one` with `present: false`.

**Fix.** Mark these Tier (C) source audit, or back them with archive-linked statements. In the calibration table add a column "evidence".

### M10. Upstream and bibliographic attributions are inaccurate in five places

Checked online by a delegated lookup (sources in §9); I did not open the pages myself.

1. **`main.tex:65`** says the archive was "announced at `alpo.ge/remark.pdf` as 175,187 source files totaling ≈ 17.37 million lines". The PDF resolves, but it is a four-page untitled, unsigned, undated first-person note that contains no file or line counts and does not mention Lean 4 or Dirichlet. The figures are in `verification/NOTES.md` of the community repository ("175,187 `.lean` files … 17,374,215 lines"). The bibliography title for `alpoge2026` (`:1481`) is a description, not the title of either source.
2. **`sutherland2026` (`:1576–1579`)**: the page's heading is "Verification files for the Lean proof of the Riemann Hypothesis", not "Independent verification artifacts for Alpöge's GRH formalization". Its relevant row reads: "con-leche and con-ron as bundled with Lean v4.36.0 | declined | exit 2, not a rejection: those older binaries do not support one reflexive inductive type in the proof". This agrees with `main.tex:1264` in substance and explains the otherwise unexplained "`v4.36.0/bin`" at `:1233`: the checkers used are the binaries bundled with Lean v4.36.0. Say so.
3. **`miller2017` (`:1526–1529`, `CITATION.cff:73–79`)**: published as *Monatsh. Math.* **187** (2018), 125–145, DOI `10.1007/s00605-017-1082-6`; the entry cites only arXiv and `CITATION.cff` types it `unpublished`. The pinpoint is otherwise right: in the arXiv version §7 is "Remarks" and Theorem 7 gives, over `ℤ[a,q]`, the Smith form `diag(a^j q^{C(j,2)} [j]!_q)` for `(g_i([j]_q))`; `a = 2`, `q = 1` yields `diag(2^j j!)`, as Prop 2.5 uses. Note that the theorem is only sketched there (as a special case of their Theorem 8) and that journal numbering was not checked.
4. **`nanoda2026` (`:1572–1574`)** has neither author nor URL. The tool is `nanoda_lib` / `nanoda_bin` by Chris Bailey (`github.com/ammkrn/nanoda_lib`).
5. **`jaswal2026`**: Theorem 3.2 (p. 12) and the passages on pp. 3 and 40–43 exist as cited, but the file on the server was modified on 25 November while the citation says "version 2, November 21". The statement Jaswal distinguishes from local Langlands is `RecTExists`; `recTExists`, which the calibration table names (`:1393`), is the archive's proof of it.

Lesser points from the same lookup: Moser's construction (§2, pp. 246–248) is in base 10 with brackets of growing length and stores the sum of squares of the *bracket values*, not of digits, so "quadratic-digit construction" and "pp. 246–247" are slightly off; Kozma–Oravecz state Theorem 1 in §1 and prove it in §2, with a non-strict bound and no claim of sharpness in general; Crossref and zbMATH spell the second author "Ferencz" (`CITATION.cff:65` has "Ferenc"). Slijepčević's Proposition 2.2 and the repository commit exist as cited.

**Fix.** Correct the five entries and the sentence at `:65`; pin the Jaswal PDF by SHA-256; adjust the wording on Moser.

### M11. Section 5 contradicts its own structural receipts in several places

A delegated agent compared every number in Sections 5–6 and Appendix B with the JSON receipts. Most reconcile (see the list at the end of this item). I re-parsed the receipts myself for points 1, 2, 3, 6 and 7 below.

1. **"14/60 structurally dead fields" (`main.tex:1210`, `:1220`).** Four receipts say **13**: `fat_bundles_audit.json` → `UnitaryGroupThirdPlaceHypotheses.fields_proj_not_in_dag = 13` (13 of 60 fields have `proj_in_1265m_dag: false`); `phase1c…` and `phase1d…` (13, per the agent); `joint_multicut_bfs.json` → `cases.P.blocked_edges = 13`. The live cut removed **14** (`slice_frontend_receipt_P.json`, `slim_P_fields_removed`). The extra field, `siegelEisensteinSimplePole`, is recorded with `proj_in_1265m_dag: true`, `proj_callers_count: 1`, the caller being `…ThirdPlaceSeries.MemberBundlesLargeUnramifiedExponents`, one of the seven recompiled modules. So the 14th field is not "structurally dead" by the paper's own definition (`:1177`), the live cut and the simulated `P` cut are different cuts, and at least one consumer was touched.
2. **"`UnusedSlot33` (298 decls in `fat_bundles_audit.json`)" (`:1210`).** The string `UnusedSlot33` occurs in no receipt. The only `298` in that file is an unrelated field's `pd_arg_dom_exclusive`. `UnusedSlot80` (2,175) likewise has no record, though the paper flags it as local-cache.
3. **"37 derived leaves … cut = 105,506" (`:1172`, `:1177`).** No receipt records a joint cut for the 37 adapters. The integer 105,506 occurs once in all receipts, as the subtree size of an unrelated declaration in `phase1_dag_xray_full.json` (`top_150_dominators[74]`).
4. **"9 locally unused yet globally called leaves" (`:1177`).** No record; the agent's derivation from `fat_bundles_audit.json` gave a different number (not re-derived by me).
5. **X-ray wording (`:1214`).** "2,074 distinct structure/index `Expr.proj` pairs across 4 queried structures": in the receipt and tool, 2,074 is the cone-wide count; the receipt names three structures.
6. **"Every receipt logs … `Lean.Syntax` (30 generated records …)" (`:167–168`, `:1236`).** True for the 11 five-checker receipts; the three diagnostic receipts log different models or "declined".
7. **No receipt names the archive revision.** The string `79c751e0` occurs in no receipt, tool or Lean file; `GOAL_B…json` pins three `.olean` digests instead. The Tier (A*) phrase "against … revision `79c751e0`" is therefore prose.
8. Unrecorded but flagged by the paper as local-cache or historical: 1,264,895; 244,592 / 1,020,256; 10,569; 1,477,692; the DAG-cache digests (present only in a tool docstring); −3,782 (the tool defines 17 cases, the receipt holds 16); "21/21 landmarks vanish". `LiteratureCMHypothesis` (11/11) is not one of the twelve structures in `fat_structures`.

*Reconciled by the agent:* `|V|`, `|E|`, modules, dominator of `principal_connected`, all 15 rows and percentages of the continents table, 10,203 / 10,313 / 15,940, 245,282 / 1,019,566, 86,160, 11,578, 1,264,775, 1,264,781, 33/53, closures 9 / 491 / 402, the X-ray counts, both slice timings, all live-cut counts, 3,751 / 3,722 / 4,006 / 4,037, every ledger row, the 16 dead names, the `ℓ = 5` example, the `Λ_K` table and the `S_3` counts.

**Fix.** Correct 14 → 13 (or describe the 14th field honestly and drop "structurally dead" for it); remove or source the `UnusedSlot33` figure; add receipts for the 105,506 and "9 leaves" claims or delete them; reword the X-ray sentence; restrict the `Lean.Syntax` sentence to the 14 modules; add the archive revision (and `lean --version`) to the A* receipts.

### M12. The Cramér receipt is not what the text says it is, and one of its tables is numerically invalid

**Where.** `main.tex:566–569`; `receipts/computational/ALPOGE_FRONTIERS_RECEIPT.json` → `F2_windows`.

1. The four printed values (58.413867, 2.739076, 67,426.443643, 2.255912) are correct (§2.1) but occur in no receipt. That is acceptable for a closed form, but the text should not suggest otherwise.
2. The text says the receipt contains "separate floating-point finite-`U` scans" with "slightly different finite-horizon ratios". The entries that are close to the printed ones are in `sigma_inf_vs_theorem` (`δ = 1`: 58.5088, ratio 2.7346; `δ = 1/64`: 67,516.6, ratio 2.2529). By their name and by the generating script they are the same `U → ∞` criterion evaluated on a coarse grid, not finite-`U` results.
3. The genuine finite-`U` table, `sigma_min_table`, has rows `U = 20`: 54.08, 120.12, 328.16, …; `U = 100`: 57.37, 135.20, 380.42, …; `U = 400`: **41.45, 106.73, 328.16**, …. The `U = 400` row is below the `U = 100` row, and its `δ = 0.25` entry equals the `U = 20` entry to all 16 digits. Two agents independently recomputed in log space and found the criterion false at those values (true thresholds near 58.1, 134.7, 382.4, …). The cause is in `tools/probe_alpoge_frontiers.py:187–189, 223–228`: once a tail probability underflows, its logarithm is `-inf` and the test passes. Three `U = 800` rows of the sub-polynomial table fail the same way. The same file contains a bare `-Infinity`, which is not valid JSON, and a key (`psi_5e6_to_1e7_cumulative_max_abs`) whose value is computed over `10^6..10^7`.

**Why major.** A shipped Tier (C) receipt carries wrong numbers, and the manuscript points readers to it as corroboration.

**Fix.** Recompute `sigma_min_table` in log space (or with Arb), regenerate the receipt, add the closed-form values to it, and rewrite `:566–569` to describe what the receipt holds.

---

## 5. Minor findings (m)

| # | Where | Issue | Fix |
|---|---|---|---|
| m1 | `main.tex:617` | Lemma 3.2 is tagged Tier (A), but its three Lean lemmas are `private` and are not among the 13 printed targets; they are covered only through the closure of `selberg_zeroFree_of_lambda_windows`. | Say "Tier (A) by dependency closure". |
| m2 | `main.tex:226, 239, 270, 330, 504, 648` | Six theorem headers carry no tier, while every v2 addition does. | Add tiers and Lean names uniformly. |
| m3 | `main.tex:929–986` | Prop 4.2: (i) `U_0` is undefined in `U_n ≥ max(1, 2U_{n−1})` at `n = 1`; (ii) the step `ℒ[g_*] = Σ ℒ[f_n]` on `Re s > 1` (Fubini via `|f_n| ≤ 2^{−n}e^u`) is not stated, so "continues meromorphically" lacks its starting point; (iii) simplicity of poles needs "`c_k ≠ 0`" (Tier A) and "`b_n` pairwise distinct"; neither is said; (iv) "strictly at" should be "exactly at"; (v) `max(n log 2, log 2) = n log 2`. | Add four short sentences. |
| m4 | `main.tex:980–983` | `K` denotes a compact set while `K_n` denotes widths two tokens later. | Rename the compact set. |
| m5 | `main.tex:1073–1096` | Cor 4.4: `C_0 > 0` is implicit; the boundary term `N(q_0^−) = 0` deserves a word; the budget `C_0 t log(et/q_0)` is *relative* to `q_0` and is stronger than a zeta-type budget `C_0 t log t` once `q_0 > e`. | State the absolute variant: `Σ 1/λ_j ≤ C_0[log T + ½(log²T − log²q_0)]`. |
| m6 | `main.tex:548–559` | The rate criterion presupposes `t_+ > 1`. It follows from `J(a_+) ≥ 2a_+/σ` since `J(a) < a − 1`, but this is not said. "From above" is stated without the expansion `(9/4)(1 + δ/6 + …)`. | Add both remarks. |
| m7 | `main.tex:649–650` | "For `Re s > 1` define `Φ_D`": with only `S_D(y) = O(y²)` the integral converges for `Re s > 2`. Convergence on `Re s > 1` uses positivity plus convergence of the Dirichlet series. | Say so in one clause. |
| m8 | `main.tex:601–615`, `:714` | The only instances with pole order `m > 1` are `ζ^m`, for which the window hypothesis is that of `ζ` scaled by `m`. "Arbitrary-pole" is generality without a new example. | Note it. |
| m9 | throughout | Overloaded letters: `L` (relation level, Bohr length, carrier `L_n`, `L(s)`), `m` (pole order, chain length, multiplicity), `d`, `C`, `M`, `K`. | Disambiguate at least `L` and `m`. |
| m10 | `main.tex:1433` | Caption says "Exact formal … signatures"; column head says "abbreviated syntax". Names are unqualified, and two modules declare into namespace `SelbergPositiveWindowRH`, not a namespace of their own. | Give fully qualified names; say "faithful paraphrase". |
| m11 | `main.tex:1477–1591` | Bibliography is neither alphabetical nor in citation order. Key `kozma2006` for a 2002/2003 paper; `README.md:24` says "Kozma–Oravecz 2006", `:37` says "2002/2003". | Sort; unify the year. |
| m12 | `main.tex:1141–1160` | The column "Share" divides direct counts by the total in the upper half of the table and exclusive-dominator counts in the lower half. All 15 percentages are arithmetically right, but the column has two meanings. | Split the column or say so in the caption. |
| m13 | `main.tex` preamble; PDF | No `pdftitle`/`pdfauthor` (PDF metadata empty), no keywords, no MSC classes. | Add. |
| m14 | `HEXAGON_SUBMISSION_METADATA.md:3`, `:22–27` | The abstract is 2,252 characters. The file claims arXiv compatibility; arXiv's abstract field is limited to 1,920 characters. | Provide a short abstract or drop the claim. |
| m15 | `README.md:9, 20, 24, 53` | README lags v2: model list lacks `fable`; "`Lambda_K` (`K <= 8`)" in the table although an all-`K` proof is claimed at `:37`; no multi-band corollary; "dual-referee audit record". | Sync with `main.tex`. |
| m16 | `.zenodo.json`; `CITATION.cff` | No `publication_date`; `related_identifiers` omit Moser and Miller–Stanton; single licence field although the manuscript is CC BY 4.0 (explained only in free text); `type: software` with a paper title and no `preferred-citation`. | Complete. |
| m17 | git history | Commits are authored as `kadlecr` with an address different from the institutional one printed in the manuscript and `CITATION.cff`; two commits share one message; no remote. This will be public on push. | Set `user.name`/`user.email` as intended and squash before publishing. |
| m18 | `main.tex:1163` | A table caption narrates the correction of an earlier internal overcount (15,940). | Move to a footnote or delete. |
| m19 | `main.tex:786–792`, `:1025–1026` | The Tier (C) computations for the `S_3` field and the "finite FLINT coefficient checks and Arb interval checks" are not tied to a named receipt in the text, unlike the 133 SNF runs. | Name the JSON file for each. |
| m20 | `core/KLevelChainIIArcs.lean:177–178` **[COI]** | Docstring says `≤ 2R²S + R`; the theorem proves `≤ R + (R+1)RS`. Harmless (the latter implies the former for `R ≥ 1`) but unlisted in the erratum. | Add to erratum. |
| m21 | Sections 3–4, bibliography | Further context worth citing: the superoscillation literature (Aharonov–Albert–Vaidman; Berry, "Faster than Fourier"; Ferreira–Kempf 2006) — the term is used ~20 times with no reference; `P_{N,M}(z)` is the regularised incomplete beta function `I_z(N, M+1)`, i.e. the classical maximally flat polynomial (Herrmann 1971; Daubechies' Bezout identity); Gilbert–Smyth (2000) on zero-mean cosine polynomials non-negative for as long as possible; Turán/Nazarov-type inequalities for the Tier (C) positivity-cost bound; Ruzsa (1993) for Behrend-type sets avoiding general invariant linear equations; and the localized one-sided Ω-theorems of Knapowski–Turán and Pintz (*Acta Arith.* 36 (1980)), which are window-to-zero-free statements in contrapositive form. These are from memory and must be checked before citing. | Check and cite as appropriate. |
| m22 | `main.tex:74`, `:1241` | "Zero compiler warnings" is supported by empty `stderr` and warning-free `stdout` in all 14 receipts, but the 7 support modules have no receipt, and one of them sets `maxHeartbeats 800000` and disables a linter. | Scope the claim to the 14 modules explicitly (it nearly is). |
| m23 | `main.tex:1273` **[COI]** | "`ClaudeAutopsy`, 5 files, 19 theorems": the files declare 24 theorems, of which 19 are printed (as `:1184` says correctly). | Write "19 printed theorems". |

---

## 6. Results against the targeted checklist

**1. Mathematical rigor.** Prop 2.5: rigorous, including closure and Legendre. Cramér identity and all four numbers: correct. Lemma 3.2: faithful to Lean. Thm 3.3: Lean proof sound; printed proof needs repair (**M2**). Prop 4.2: every inequality holds; no factor 2 needed; four small presentational gaps (**m3**, **m4**). Cor 4.4: boundary terms and constant correct (**m5** is a remark on the hypothesis).

**2. Lean signatures.** 11/11 rows exact. Outside the table: one non-existent identifier, one identifier absent from the bundle, three statements stronger in TeX than in Lean (**M3**).

**3. Prior art, calibration, release.**
- Prior art: one clear omission (Ingham 1936) and one under-crediting (Kaczorowski–Pintz 1986), both in **M1**; context suggestions in **m21**. Moser 1953, Miller–Stanton, Kozma–Oravecz (pp. 447–454 confirmed), Kaczorowski–Pintz, Jaswal, Slijepčević, Alpöge and Sutherland were all located online; bibliographic data are right, and the inaccuracies found are listed in **M10**.
- Calibration table: the five clusters and their declarations match `CertificateGrounding.lean`; the interpretive columns are unsupported (**M9**).
- Section 5–6 numbers against receipts: the large majority reconcile, including every row of the continents table and of the ledger; the contradictions and unrecorded figures are in **M11**; the Cramér receipt problem is **M12**.
- Counts 30 / 14 / 147 / 34 / 88: all reconcile on the working tree, with the caveats that 3 of the 88 are bytecode, that 40 of the 88 fail on a clone of the repository (**E1**), and that the 147 include trivialities (**M7**).
- Abstract: fits on page 1; identical in TeX and Hexagon metadata; too long for arXiv (**m14**).
- Cross-document consistency: see §7.

---

## 7. Cross-document consistency matrix

| Fact | `main.tex` | `README.md` | `CITATION.cff` | `.zenodo.json` | `AI_DISCLOSURE` | `HEXAGON` | Consistent? |
|---|---|---|---|---|---|---|---|
| 30 / 14 / 147 / 34 | yes | yes | — | yes (30, 34, 14, 147) | yes | yes (14, 147) | yes |
| Number of AI systems | three | three | — | three named | three | three | yes, but wrong (**E2**) |
| Claude models | sonnet / opus / **fable** | sonnet / opus | — | — | sonnet / opus | sonnet / opus | **no** |
| Review rounds declared | — | "dual-referee" | — | — | two | "both" | stale (**E2**) |
| Kozma–Oravecz year | 2002/2003 (key `2006`) | **2006** and 2002/2003 | 2003 | 2002/2003 | 2002/2003 | — | **no** |
| `Λ_K` scope | all `K` (Prop 2.5) | table: `K ≤ 8`; text: all `K` | — | all `K` | all `K` (and `K ≤ 8` for Codex runs) | all `K` | README table lags |
| Multi-band `O((log U)²)` | yes | **absent** | — | yes | absent | yes | README lags |
| Manifest entries | — | "complete" | — | — | — | — | 88 on disk; 85 expected after **E1** |
| Abstract text | 292 words | — | — | — | — | 293 words, same content | yes |
| Licence | Apache-2.0 + CC BY 4.0 | both | Apache-2.0 | apache-2.0 | both | both | single-field limitation (**m16**) |

---

## 8. Prioritised patch list

1. **E1** — add `.gitattributes` (`* -text`), purge `__pycache__`, rebuild the manifest from `git ls-files`, then zip, verification JSON and tag; verify against `git archive HEAD`.
2. **E2** — correct the provenance statement in all five documents; add the review-history table; ship or hash the referee reports.
3. **M3** — fix `gaussian_mills_bound` → `gaussian_mills_tail_le` and the `_cut` name.
4. **M2** — rewrite `main.tex:676–694` and `:619–620`.
5. **M1**, **M10** — cite Ingham 1936; re-credit Kaczorowski–Pintz; correct the five bibliographic and upstream attributions.
6. **M4**, **M5** — add receipts or an archive-linked bridge for `C = 32`; ship the live-cut patch set or retitle the theorem.
7. **M6**, **M7**, **M9** — extend the erratum; state the RH-equivalence of the engine record; tier the Section 5.2 paragraph and calibration columns.
8. **M11**, **M12** — correct 14 → 13 and the other Section 5 figures that the receipts contradict or do not record; regenerate the Cramér receipt.
9. **M8** — manifest name, library target, Lean options for the support modules, tool digests in receipts, support-module receipts, runner comparison and exit handling; one real clean-clone run with its log.
10. Minor items m1–m23.
11. After any change to a file listed in `SHA256SUMS.txt`, regenerate the manifest last and assert it against `git ls-files`.

---

## 9. Sources consulted online

- Ingham, *A note on the distribution of primes*, Acta Arith. 1 (2), 201–211: [EuDML](https://eudml.org/doc/205059), [IMPAN](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/1/2/93180/a-note-on-the-distribution-of-primes).
- Statement of Ingham's result as cited in later work: [On the sign changes of ψ(x) − x, arXiv:2408.10399](https://arxiv.org/pdf/2408.10399).
- Pintz, *On the remainder term of the prime number formula I*, Acta Arith. 36: [IMPAN](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/36/4/102617/on-the-remainder-term-of-the-prime-number-formula-i-on-a-problem-of-littlewood), [EuDML](https://eudml.org/doc/205680) (bibliographic data only; sources disagree on year and pages, content not confirmed).
- Moser: [Cambridge Core](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/on-nonaveraging-sets-of-integers/8EEC5A032BCEA2A71CED8677D6574DBD).
- Miller–Stanton: [arXiv:1704.03539](https://arxiv.org/abs/1704.03539), [Springer, Monatsh. Math. 187](https://link.springer.com/article/10.1007/s00605-017-1082-6).
- Kozma–Oravecz: [arXiv:math/0601021](https://arxiv.org/abs/math/0601021), [Project Euclid](https://projecteuclid.org/euclid.rae/1184963807).
- Kaczorowski–Pintz: [REAL-J scan of Acta Math. Hungar. 48](https://real-j.mtak.hu/7472/), [zbMATH review mirror](https://portal.mardi4nfdi.de/wiki/Item:Q1088715).
- Upstream and tooling: [community repository](https://github.com/leanprover-community/riemann-hypothesis), [Sutherland's page](https://math.mit.edu/~drew/grh/index.html), [Hexagon 2611.00812v1](https://hexagonmath.org/2611.00812v1), [con-leche](https://github.com/leanprover/con-leche), [con-ron](https://github.com/leanprover/con-ron), [nanoda_lib](https://github.com/ammkrn/nanoda_lib).
