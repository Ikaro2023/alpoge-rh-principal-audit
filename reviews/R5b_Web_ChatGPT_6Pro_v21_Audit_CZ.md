# Round 5b Adversarial Review — Web ChatGPT (`6 Pro` / `Latest`, max `Výkon`, non-Claude)

- **Date:** November 28, 2026 (`11:42 UTC`)
- **System / Model:** OpenAI ChatGPT Web (`6 Pro` / `Latest`, reasoning intensity `Výkon` [maximum], `14m 22s` thinking)
- **Inputs audited:** `main_v21.pdf`, `main_v21.tex`, and `zenodo_release_v2.1.0.zip` (SHA-256 `9873da206d9d62a4af8a83937a2d3deb90c0e5b4fce651098be557c5f06df504`, `177` entries)
- **Conflict of interest:** None (independent non-Claude review).

---

Verdikt: MAJOR REVISION
Verzi v2.1.0 v předložené podobě nedoporučuji přijmout. Našel jsem jednu přímo reprodukovanou funkční chybu v deklarované opravě Linuxového runneru, zásadní nedoložené rozšíření závěrů o Stage-2 .olean souborech a neúplnost distribuovaných podkladů k úplnému axiomovému auditu.
Většina kontrolovaných čísel souhlasí s přiloženými doklady. Nezjistil jsem prokázanou zásadní chybu v hlavních matematických důkazech §§5–6. To však neodstraňuje vady reprodukovatelnosti a důkazního rozsahu, které jsou u článku věnovaného auditu formální verifikace podstatné.

## Rozsah a identita auditu
Posuzoval jsem main_v21.pdf, main_v21.tex a zenodo_release_v2.1.0.zip. PDF i TeX přiložené samostatně jsou bajtově totožné s paper/main.pdf a paper/main.tex uvnitř ZIPu.
SHA-256 auditovaného ZIPu: `9873da206d9d62a4af8a83937a2d3deb90c0e5b4fce651098be557c5f06df504`.
Poznámka k číslování: matice označená `tab:v21-replay-matrix` je v dodaném PDF Table 10 na straně 28. Níže používám toto skutečné číslování. Čísla řádků rukopisu odkazují na `main_v21.tex`; ostatní cesty jsou relativní vůči kořenovému adresáři release ZIPu.
Provedl jsem kontrolu manifestu, zdrojových hashů, JSON/TSV, číselných součtů, skriptů, matematických argumentů a PDF. Navíc jsem:
- reprodukoval chybu hledání toolchainu se skutečným oficiálním Elanem 4.4.0;
- ověřil vybrané větve Python runneru izolovanými testy s maketami nástrojů;
- znovu spustil výpočty D1 a D2;
- zkontroloval klíčové primární matematické a technické zdroje.
Nespouštěl jsem kompilaci Lean/Mathlib ani živý rebuild externího upstream archivu. Shodu historických kernelových výsledků proto hodnotím jako shodu dodaných dokladů, nikoli jako vlastní opakovaný kernelový replay.

## 1. Blocking Issues

### B1 — Deklarovaná oprava č. 1 stále blokuje standardní Linuxový režim `--auto-external`
Umístění: `tools/run_linux_clean_replay.sh`, ř. 87–98; §7.4, ř. 865–866, PDF s. 27.
Klasifikace: přímo reprodukovaná funkční chyba.
Nový příkaz na ř. 87 (`elan run leanprover/lean4:v4.36.0 which lean`) nezjišťuje cestu ke skutečnému binárnímu souboru zvoleného toolchainu. Na standardní Linuxové instalaci vrací Elan proxy `…/isolated_elan/bin/lean`. Tento soubor existuje a je spustitelný. Podmínka na ř. 88 proto uspěje a skript nastaví `V36_BIN=…/isolated_elan/bin`. Následně hledá `con-leche` a `con-ron` právě tam. Záložní větev na ř. 91 se nepoužije, protože proxy `lean` prošla testem existence a spustitelnosti. To odpovídá implementaci Elanu: `set_path` vkládá na začátek `PATH` adresář `ELAN_HOME/bin`; adresář skutečného toolchainu přidává tato větev pouze na Windows.
Přímý reprodukční test se skutečným `elan 4.4.0 (3cc76985a 2026-11-18)` v izolovaném `ELAN_HOME`:
`V36_LEAN=…/isolated_elan/bin/lean`, `V36_BIN=…/isolated_elan/bin`, `ERROR: Expected …/isolated_elan/bin/con-leche from leanprover/lean4:v4.36.0`, návratový kód 1.
Při nastavení `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0` pro příkaz `elan which lean` vrátil tentýž skutečný Elan správnou cestu `…/isolated_elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`.
Požadovaná oprava: použít mechanismus vracející skutečný adresář toolchainu; ověřit dostupnost obou kontrolorů v nalezeném adresáři; provést funkční test s běžným rozložením Elan proxy; přiložit výstup aktuálního opraveného runneru.

## 2. Major Issues

### M1 — Vysvětlení 372 rozdílných Stage-2 objektů a tvrzení „7/7“ překračují obsah archivovaných důkazů
Umístění: §7.4 ř. 860, §1.3 ř. 104, Table 10 ř. 887, `README.md` ř. 13, `.zenodo.json` ř. 6, `AI_DISCLOSURE_AND_PROVENANCE.md` ř. 38.
`PHASE_C_REPLAY_SUMMARY.json` obsahuje pouze `{"total": 892, "missing": 0}`, `"528/900"`, 20-položkový vzorek neshod a `"4/4"` pro Stage 3. Chybí per-object manifest 900 nových Stage-2 hashů, rozklad 469/495 + 56/402 + 3/3, explicitní záznam 3/3 Stage-2 projektových objektů a experimentální ověření příčiny rozdílů. Také `{"total":892,"missing":0}` dokládá existenci souborů na disku, nikoli hashovou verifikaci.
Požadovaná oprava: doplnit nové per-object hashe, rozklad skupin, explicitní výsledky 7 finálních objektů a kontrolní experiment / reprodukovatelný protokol (nebo zúžit tvrzení a označit serializační vysvětlení jako hypotézu) napříč všemi místy.

### M2 — Distribuovaný Linuxový balík neodpovídá vlastnímu inventáři a neumožňuje zopakovat úplný audit 1 712 konstant
Umístění: `receipts/independent_linux_20261127/VERIFICATION_REPORT.md` ř. 81–91 a 106–120, `tools/run_linux_clean_replay.sh` ř. 11–12, `tools/reproduce_lean4.py` ř. 271–317, §7.4 ř. 858 a 871.
Inventář v `VERIFICATION_REPORT.md` uvádí `results/run.log`, `run.time.txt`, `run.sh`, `environment.txt`, `release_SHA256SUMS_check_after_replay.txt`, `extra_axioms/` (s generátorem, `.lean` a `.out`), `RESULT_SHA256SUMS.txt` a `tools/`, které nebyly v ZIPu. Hlavička shellového runneru slibuje `151-target & all-constant axiom audit`, zatímco Python kontroluje jen 151 cílů.
Požadovaná oprava: doplnit uvedené podklady (případně jednoznačně označit výtah) a opravit hlavičku runneru.

## 3. Minor Issues
- **m1** (§7.4 ř. 859): `verify_lean5.py` vrátil `cli_exit` `0, 0, 1` (`PrincipalizationCertRepro` exit 1 s `2/2/0`); formulovat výslovně jako 2 úspěšné kontroly a 1 očekávaný negativní diagnostický běh.
- **m2** (§1.1 finding 4, ř. 81): neformalizovaný ruční all-$K$ Smithův důkaz (Tier C) oddělit od formalizovaných výsledků.
- **m3** (§6.2 ř. 756, 758): doplnit chybějící explicitní hypotézy přítomné v Lean větách: $T \ge 24$ ($T \ge 12n_0 + 12$ pro $n_0=1$) v `original_superosc_quadratic_lower` a $q_n \le U_n$ v `sparse_binomial_logarithmic_converse` / `sparse_binomial_superlog_impossible`.
- **m4** (§1.1 ř. 80): rozlišit 15 876 identifikovaných lazy lemmat vs. 8 249 přeřazených (R1) a 96 odstraněných (R2).
- **m5** (Appendix C ř. 1154, `AI_DISCLOSURE` §1 ř. 13): omezit tvrzení o jediném Windows stroji na původní produkční běhy / workstation replaye.
- **m6** (`lakefile.toml` ř. 2): aktualizovat `version = "2.0.0"` na `"2.1.0"`.
- **m7** (`tools/run_linux_clean_replay.sh` ř. 71, 85, 104): cache v `.ext_checkers/bin/` neověřuje připnutou revizi při opakovaném běhu; navázat cache na revizi.
- **m8** (`CLAUDE_AUTOPSY_VERIFICATION.json` ř. 3, `R1a_Claude_Sonnet_Audit.md` ř. 274): zůstává lokální disková cesta `D:\CodexWork\Alpoge26_1122\ol` (bez uživatelského jména/IP).

## 4–7. Ověřené silné stránky, matematika a podmínky přijetí
- Manifest 176/176, 60 striktních JSONů, `BUNDLE_VERIFIED`, `REDACTION_VERIFIED`, 65 Lean souborů / 19 547 řádků, 147+4 cílů, 24/24 cross-platform `.olean` shod, 14/14 exportových shod, Stage 1–3 počty a delty (`-3 862`, `-222`, `-4 084`), D1 přesná shoda, D2 F1/F3 přesné (F2 numerický rozdíl $4{,}44\times 10^{-13}$ a $2{,}22\times 10^{-16}$ na jiném prostředí bez dopadu na závěry), hlavní matematické argumenty §§5–6 bez zásadních chyb, 38 stran čistě ASCII PDF bez rozbitých křížových odkazů či citací.
- Podmínky přijetí: opravit a funkčně ověřit B1 s proxy rozložením Elanu + přiložit receipt aktuálního runneru; doložit nebo zúžit M1; doplnit kompletní Linuxový balík (M2); opravit m1–m8. Nevyžaduje se předem dokončení přiznaného otevřeného C4b.
