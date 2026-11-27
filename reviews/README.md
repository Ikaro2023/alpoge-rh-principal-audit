# Pre-Release AI Referee Reports

This directory archives all 12 pre-release AI referee reports conducted during development of this manuscript (`R1a–R2c` cover versions v1–v5 [released as Zenodo `v1.0.0`, `10.5281/zenodo.24555199`]; `R3a–R3c` cover `v1.1.0` [`10.5281/zenodo.24558569`]; `R4a–R4c` cover the `v2.0.0` audit-first restructuring and live-cut audit/patch-reconstruction candidate). Formal journal peer review has not yet been performed.

| File | Round | AI Reviewer | Target Version | Verdict |
|---|---|---|---|---|
| `R1a_Claude_Sonnet_Audit.md` | R1a | Claude Code (`claude-sonnet-5-5`, COI noted) | v1 paper + bundle | REVISE (`3` E, `13` M, `22` m) |
| `R1b_OpenAI_Codex_Audit.md` | R1b | OpenAI Codex (`codex-cli 0.171`, non-self-auditing) | v1 §§1, 5–6, Apps. A–B | REVISE (`1` E, `16` M, `12` m) |
| `R1c_Web_ChatGPT_Review_CZ.md` | R1c | OpenAI ChatGPT (Web, Czech; no model ID in transcript) | v1 PDF | MAJOR REVISION (`8` priority rows) |
| `R2a_Claude_Fable_Audit.md` | R2a | Claude Code (`fable`, max effort; titled Round 1 inside; COI noted) | v2 paper + bundle | REVISE (`2` E, `12` M, `23` m) |
| `R2b_Claude_Fable_R2_Audit.md` | R2b | Claude Code (`fable`, max effort; Round 2; COI noted) | v3 paper + bundle | ACCEPT WITH MINOR REVISIONS (`0` E, `0` M open [`M8` partial], `18` m) |
| `R2c_Web_ChatGPT_R2_Review_CZ.md` | R2c | OpenAI ChatGPT (Web `6 Pro -> Latest`, max intensity `4/4`, Czech; non-Claude independent check) | v4 PDF + `zenodo_release_v1.0.0.zip` | ACCEPT WITH MINOR REVISIONS (`0` E, `0` M, `7` m across Hexagon, GitHub+Zenodo, arXiv) |
| `R3a_Claude_Fable_R3_Audit.md` | R3a | Claude Code (`fable`, max effort; Round 3; COI declared for Stage-3/C2/C3 components) | `v1.1.0` candidate + bundle | REVISE (text-only; `0` E, `4` M, `14` m; all addressed before R3b) |
| `R3b_Web_ChatGPT_R3_Review_CZ.md` | R3b | OpenAI ChatGPT (Web `6 Pro -> Latest`, max intensity `4/4`, 21m 10s, Czech; non-Claude independent COI sign-off) | `v1.1.0` revised PDF + ZIP + Hexagon metadata | ACCEPT WITH MINOR REVISIONS (`0` E, `0` M, `4` m; all `4` m addressed in final `v1.1.0`) |
| `R3c_Claude_Web_PDF_Review_CZ.md` | R3c | Anthropic Claude (`claude.ai`, Web, Czech; PDF-only, no Lean code executed) | `v1.1.0` 40-page PDF | Restructure form, keep content (`M1–M8`, `m1–m15`; prompted `v2.0.0` audit-first restructure & patch/project-layer bundling) |
| `R4a_Claude_Fable_R4_Audit.md` | R4a | Claude Code (`fable`, max effort; Round 4; COI declared for Claude-authored components) | `v2.0.0` initial candidate + bundle | REVISE (tooling & text; `1` E, `8` M, `14` m; `20` fully closed and `3` partially closed prior to R4b, with all residual minor items closed after R4b) |
| `R4b_Web_ChatGPT_R4_Review_CZ.md` | R4b | OpenAI ChatGPT (Web `6 Pro -> Latest`, max intensity `4/4`, 19m 7s, Czech; non-Claude independent COI sign-off) | `v2.0.0` post-R4a PDF + ZIP + Hexagon metadata | ACCEPT WITH MINOR REVISIONS (`0` E, `0` M, `6` m; all `6` m closed in final `v2.0.0`) |
| `R4c_Claude_Web_PDF_Revision_Review_CZ.md` | R4c | Anthropic Claude (`claude.ai`, Web, Czech; PDF-only, no Lean code executed) | `v2.0.0` post-R4b 34-page PDF | `H1–H5`, `n1–n12` (`H2–H5` and `n1–n12` closed in final `v2.0.0`; `H1` clean-machine Linux replay runner bundled) |

**Redaction note:** All files are archived verbatim from their original AI outputs except for privacy redactions applied prior to public release:
- `R1c_Web_ChatGPT_Review_CZ.md` (line 15): removed one private account-scoped `chatgpt.com/library?...` URL.
- `R4c_Claude_Web_PDF_Revision_Review_CZ.md` (final source link): replaced one `claude.ai/artifact/...` URL with `<REDACTED_CLAUDE_ARTIFACT_URL>`.
- `R1a_Claude_Sonnet_Audit.md` (lines 200, 274), `R1b_OpenAI_Codex_Audit.md` (lines 57, 248), `R4a_Claude_Fable_R4_Audit.md` (line 12), and `R4b_Web_ChatGPT_R4_Review_CZ.md` (lines 12, 121, 389): replaced the local Windows workstation username string with `<WORKSTATION_PATH>` / `<WORKSTATION_USER>`.
