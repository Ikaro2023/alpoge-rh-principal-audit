# R4b — nezávislý non-Claude adversariální audit kandidáta v2.0.0

**Datum:** 27. listopadu 2026  
**Předmět:** *Deconstructing Alpöge's Principal-Character Riemann Hypothesis Proof: Live Zero-Commit Cuts, Stickelberger Elimination, Mathlib Extraction Map, and Three-Kernel Formal Case Studies*  
**Cílové zveřejnění:** Zenodo, konceptové DOI `10.5281/zenodo.24555198`; Hexagon `2611.01152v2`.  
**Recenzent:** OpenAI ChatGPT; nezávislá non-Claude kontrola přiloženého kandidáta. Provedeny paralelní kontroly reprodukovatelnosti, Lean zdrojů a matematiky; závěry byly konsolidovány do jednoho posudku. Tento posudek není formální časopisecké peer review ani potvrzení nového externího kernel replay.

## Výrok recenzenta

**ACCEPT WITH MINOR REVISIONS — E = 0 / M = 0 / m = 6.**

V prověřeném rozsahu jsem nezjistil novou matematickou chybu, nesprávný číselný údaj v některé z 15 tabulek ani neshodu kontrolních součtů dodaného balíčku. Přesto nelze potvrdit formulaci, že všech 23 nálezů R4a je bezezbytku uzavřeno a v celém ZIPu nezůstala žádná cesta obsahující `<WORKSTATION_USER>`.

Z 23 položek R4a je **20 uzavřeno**; u **M3, M4 a M8** zůstávají dílčí nedostatky, nyní klasifikované jako minor. Další tři drobné nálezy přinesly funkční testy scanneru, globální kontrola cest a kontrola počtu Gaussian lemmat. Šest nálezů níže tvoří konečný počet; jednotlivé projevy téhož problému nezapočítávám opakovaně.

Klasifikace je vztažena k **tomuto konkrétnímu, úplnému a hashově správnému kandidátu**. Zjištěné vady lze odstranit lokálními úpravami Python nástrojů, dokumentace a veřejných kopií receiptů, bez změny matematických vět a bez předstírání nového Lean ověření. Proto nepřebírám původní závažnost R4a automaticky. Publikační souhlas je podmíněn těmito drobnými opravami a novým zabalením výsledku.

## 1. Identita skutečně auditovaných vstupů

| Vstup | Velikost | SHA-256 |
|---|---:|---|
| `main_v2.0.0.pdf` | 373 964 B | `ab57a3f1a2d9be999849eff63de97da0edfe4b96c196ee7033abf88755230ab2` |
| `zenodo_release_v2.0.0.zip` | 1 374 158 B | `5a67614f86f4afe4726b3ca6e85c0681edd844909f7d6cea98876e6149a0bffd` |
| `HEXAGON_SUBMISSION_METADATA_v2.0.0.md` | 6 572 B | `ca693f27b07dbe132992a15402742b188edba6e40f68a5e8abad069acd6baa96` |

ZIP obsahuje **151 souborů**, celkem **4 639 775 B** nekomprimovaných dat, pod kořenem `alpoge-rh-principal-audit-v2.0.0/`. Všechny následující relativní cesty odkazují do tohoto kořene, kromě samostatně přiložených Hexagon metadat.

Samostatný PDF je **byteově totožný** s `paper/main.pdf`. Obě kopie mají **34 stran, nikoli 33**. Stránkování je souvislé 1–34 a poslední dvě strany obsahují bibliografii. Rozdíl proti počtu uvedenému v zadání není chyba stránkování rukopisu a není započítán jako sedmý nález.

Auditovaný ZIP a jeho zdroje nebyly upraveny. Mutační testy verifikátoru proběhly v oddělené pracovní kopii; původní `CutClosedRH_P.lean` zůstal zachován.

## 2. Co bylo skutečně spuštěno a co zůstává hranicí auditu

Oba výslovně požadované příkazy byly po prohlédnutí zdrojů skutečně spuštěny:

```text
python tools/live_cuts/run_live_cuts_repro.py --verify-bundle
exit code: 0
status: BUNDLE_VERIFIED

python tools/live_cuts/mathlib_extraction_scanner.py --help
exit code: 0
```

První příkaz mimo jiné oznámil:

```json
{
  "stage1_patch_files_add_del": [2, 1, 15],
  "stage2_patch_files_add_del": [5, 2, 50],
  "project_layer_files": 27,
  "live_cut_source_files": 8,
  "stage2_archive_modules": 897,
  "stage2_modified_archive_files": 5,
  "stage2_verbatim_lf_matches": 892,
  "stage2_olean_manifest_rows": 900,
  "stage3_olean_manifest_rows": 4,
  "receipt_source_sha_checks_passed": 7,
  "receipt_olean_sha_checks_passed": 7,
  "sha256sums_cross_checked": 35
}
```

**Těchto 35 kontrol není úplná kontrola 150 položek `SHA256SUMS.txt`.** Úplné přepočítání všech 150 souborů bylo provedeno nezávisle Pythonem a prošlo **150/150**. Nebyly nalezeny duplicitní cesty ani soubory mimo manifest, s očekávanou výjimkou manifestu samotného.

Další provedené kontroly:

- validace všech 42 receipt JSON, včetně odmítnutí duplicitních klíčů a `NaN`/`Infinity`;
- statistika i kontrola délek hunků obou unified diffů;
- kontrola obou `.olean` manifestů proti zdrojovému TSV a dostupným receiptům;
- skutečné funkční běhy scanneru nad syntetickým konzistentním DAG;
- nezávislé BFS a množinové referenční výpočty pro základní algoritmy scanneru;
- přepočet Smithových forem, Cramérovy hranice, tabulkových součtů, procent a katalogů;
- textová, sémantická a hashová kontrola požadovaných Lean souborů;
- renderování a vizuální kontrola všech 34 PDF stran, kontrola textových souřadnic, referencí a citací;
- dohledání a čtení požadovaných primárních matematických zdrojů.

**Nebylo provedeno:** nové zkompilování Lean modulů, nový `leanchecker`/`con-leche`/`con-ron`/`nanoda` replay, hashování fyzických 900+4 `.olean` objektů ani aplikování patchů na nově stažený úplný upstream `79c751e0`. V prostředí není Lean toolchain a v ZIPu není žádný `.olean` ani `.npz`. Ani shoda všech hashů sama o sobě nedokazuje, že historický ověřovací běh skutečně proběhl přesně popsaným způsobem; potvrzuje shodu distribuovaných záznamů a zdrojů.

## 3. Šest zbývajících nálezů

### R4b-m1 — verifikátor hlásí úplný úspěch i bez manifestu

**Místo:** `tools/live_cuts/run_live_cuts_repro.py:249–259, 338–350`; návaznost na R4a-M3.

`load_sha256sums()` při chybějícím `SHA256SUMS.txt` vrací prázdný slovník. Následné kontroly používají `if rel_key in sums`, takže chybějící soubor i jednotlivé chybějící položky kontrolu tiše vypnou.

Provedl jsem dva negativní testy v oddělené kopii:

| Změna pracovní kopie | Návratový kód | Výsledek |
|---|---:|---|
| Chybí `SHA256SUMS.txt` | 0 | `BUNDLE_VERIFIED`, `sha256sums_cross_checked: 0` |
| Navíc je celý `CutClosedRH_P.lean` nahrazen větou `theorem changed_target : True := by trivial` | 0 | Opět `BUNDLE_VERIFIED`, `sha256sums_cross_checked: 0` |

Druhý test využívá právě známou hranici: Stage-1 `CutClosedRH_P.lean` nemá vlastní historický `source_sha256`, takže jeho integrita v tomto nástroji závisí na distribuovaném manifestu. Nestačí ověřit, že soubor existuje, není prázdný a neobsahuje zakázané tokeny.

**Oprava:** V režimu `--verify-bundle` musí chybějící manifest nebo kterákoli očekávaná položka způsobit nenulový návratový kód. Ověřit jednoznačnost položek a vyžadovat skutečné provedení očekávaných hashových kontrol; případný výslovně povolený dílčí režim musí vracet odlišný stav, například `PARTIAL_VERIFICATION`.

**Dopad:** Nesprávně silný výrok nástroje při neúplném vstupu. Není to důkaz, že dodaný nezměněný ZIP obsahuje jiný theorem: ten jsem ověřil plně, 150/150. Proto minor v tomto kandidátu, ale opravit před finálním vydáním.

### R4b-m2 — scanner má dvě chyby CLI a neúplný seznam povinných vstupů

**Místo:** `tools/live_cuts/mathlib_extraction_scanner.py:340–346, 800–815, 1688–1714`; dokumentace `README.md:21`, `patches/live_cuts/README.md:29`, `paper/main.tex:107, 1119` (PDF str. 4 a 28).

Původní R4a-E1 je opraven: `os` se importuje před použitím a prázdná cesta se nepřidává do `sys.path`. Úspěšný `--help` ale neověřuje běh analýzy.

Na korektním řetězcovém DAG o 1 001 uzlech, s odpovídajícími CSR poli, stupni, názvy a dominátory, byly skutečně reprodukovány tyto výsledky:

| Režim | Výsledek |
|---|---|
| Standardní dual run, již existující výstupní adresář | exit 0, oba JSON reporty i Markdown vytvořeny |
| Stejný běh s dosud neexistujícím `--out` | exit 1: `FileNotFoundError` při `np.savez` na ř. 814 |
| `--only raw`, existující prázdný výstupní adresář | raw analýza se dokončí, poté exit 1 na ř. 1711 při čtení nevytvořeného refined JSON |

Třetí nedostatek je dokumentační: `load_inputs()` na ř. 345 bezpodmínečně načítá **`dominators_cache.npz`** s poli `idom` a `dom_size`. Veřejné seznamy uvádějí pouze `dag_cache.npz` a `dag_names.tsv`; v Appendix C jsou také identifikovány pouze tyto dva cache soubory. Ze dvou uvedených vstupů tedy scanner sám nezačne fungovat.

**Oprava:** Vytvořit `--out` před prvním zápisem; v režimu `--only raw` nevyžadovat dodatečně refined report, případně tuto podmínku explicitně validovat před drahým výpočtem. Do všech seznamů vstupů doplnit `dominators_cache.npz`, jeho schéma a identifikaci konkrétního použitého souboru, případně reprodukovatelný generátor. Přidat malý funkční smoke test pro normální a raw režim; samotné `--help` tuto regresi nezachytí.

**Dopad:** Lokální vady opakovatelnosti a rozhraní nástroje. Nejsou důkazem nesprávnosti archivovaných čísel na původním DAG.

### R4b-m3 — 53 neanonymizovaných cest `<WORKSTATION_USER>` v sedmi receiptech

**Místo:** následující soubory pod `receipts/`:

| Soubor | Výskyty | Řádky |
|---|---:|---|
| `archive_linked/CLAUDE_AUTOPSY_VERIFICATION.json` | 6 | 11, 35, 59, 132, 150, 156 |
| `archive_linked/LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json` | 3 | 76, 82, 88 |
| `archive_linked/LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json` | 4 | 109, 115, 121, 127 |
| `archive_linked/slice_frontend_receipt_F_bench15.json` | 15 | 46, 51, 56, 61, 66, 71, 76, 81, 86, 91, 96, 101, 106, 111, 116 |
| `archive_linked/slice_frontend_receipt_P.json` | 7 | 25, 31, 37, 43, 49, 55, 61 |
| `five_kernel/GOAL_B_DUAL_LAYER_VERIFICATION.json` | 1 | 63 |
| `structural/next_live_cuts_closures.json` | 17 | 545, 553, 561, 569, 577, 585, 593, 601, 609, 617, 625, 633, 641, 649, 657, 665, 673 |
| **Celkem** | **53** | **7 souborů** |

Jde o skutečné cesty v JSON, nikoli pouhé citace slova v historickém posudku. Dokument `lean/archive_linked/README.md:36–37` zachování absolutních historických cest vysvětluje; toto vysvětlení ale nemění výsledek požadované globální kontroly.

**Oprava:** Pro veřejnou distribuci použít konzistentní anonymizované kořeny nebo relativní lokátory a přidat přesný redakční záznam. Zdrojové a objektové hashe tím neměnit. Změna samotného JSON ovšem změní hash receiptu: zvláště aktualizovat nebo jednoznačně rozlišit historický a distribuovaný hash u `LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json:5` (`baseline_receipt_sha256`). Neměnit tiše historická data a současně o nich tvrdit, že zůstala byteově verbatim.

**Dopad:** Publikační hygiena a nesplněné kritérium „0 cest“; samo o sobě nejde o runtime závislost ani matematickou vadu. Soukromé account-scoped URL v provedeném skenu nalezeny nebyly; nelze to zaměňovat s nulovým počtem lokálních cest.

### R4b-m4 — licenční vymezení není dotaženo do Hexagon metadat a úplného soupisu adaptací

**Místo:** `HEXAGON_SUBMISSION_METADATA_v2.0.0.md:12`; `NOTICE:7–10`; `lean/archive_linked/ClaudeAutopsy/A1RedundancyTop.lean:7–11, 40–46`; související kopie v `PrincipalDirect_P.lean:458–480` a `PrincipalDirect_PFCM.lean` / `PrincipalDirect_PFCM_Stick.lean:424–446` pod `lean/archive_linked/live_cuts/`. Návaznost na R4a-M8.

Hexagon metadata na ř. 12 stále uvádějí bez výhrady, že Lean, C, Python **a patch files** jsou pod Apache-2.0. To není přesné shrnutí nového `NOTICE`, který upstream kontext a adaptované části z tohoto grantu výslovně vyjímá. Pozdější zmínka o `NOTICE` v dlouhém AI disclosure nenahrazuje správnost samostatného licenčního pole.

`NOTICE` již správně omezuje grant na původní kód, takže netvrdím, že automaticky přelicencovává všechno převzaté. Jeho explicitní výčet však nepokrývá další přiznanou adaptaci: komentář `A1RedundancyTop.lean:7–11` uvádí, že tělo je převzato z archivu s nahrazením jednoho volání. Uvedené tělo se dále opakuje v live-cut zdrojích.

**Oprava:** V licenčním poli Hexagon napsat, že Apache-2.0 se vztahuje na původní kód s výjimkami v `NOTICE`; nepřiřazovat plošně stejnou licenci všemu obsahu patchů. V `NOTICE` doplnit přiznané převzaté/adaptované bloky nebo jasně formulovaný všeobecný carve-out s jejich soupisem.

**Dopad:** Nepřesná metadata a neúplný provenienční soupis. Není to právní posudek o oprávnění distribuovat jednotlivé řádky. Přesný upstream soubor z pinned revize se nepodařilo z webu načíst, takže netvrdím nezávislé byteové porovnání těchto adaptací s upstreamem. Důkaz této připomínky je v samotných přiznáních původu v přibalených zdrojích a v nesouladu metadat s `NOTICE`.

### R4b-m5 — veřejné shrnutí stále slibuje „complete live-cut reproducibility package“

**Místo:** `README.md:13`; obdobně `.zenodo.json:6`. Srovnat `paper/main.tex:391, 398, 853–857` (PDF str. 12–13 a 25). Návaznost na R4a-M4.

PDF již správně omezuje nárok na **auditable and patch-reconstructible** a jmenuje externí upstream, lokální `ModuleSetup` JSON i dosud neprovedený nezávislý clean-machine replay. `README` a strojová Zenodo metadata si ponechaly silnější zkratku „complete live-cut reproducibility package/pack“.

Balíček obsahuje verifier a source preparer. Samostatný generátor `<setup.json>` přibalen není; ani přibalení 900+4 hashů nepřidává fyzické objekty, kterých se hashe týkají. Čtenář prvního shrnutí má dostat stejnou hranici důkazu jako čtenář §3.3.

**Oprava:** Použít například „live-cut audit and patch-reconstruction package“ a připojit stručný odkaz na externí předpoklady a otevřený replay. Formulace „complete 27-file project layer“ je doložená a není důvod ji měnit.

**Dopad:** Zbytkový nesoulad mezi stručným reklamním popisem a přesnější metodologickou částí; ne chybějící disclaimer v samotném PDF.

### R4b-m6 — dvě Gaussian lemmata jsou ve skutečnosti tři

**Místo:** `paper/main.tex:726`, PDF **str. 21**; deklarace v `lean/core/SubPolynomialWindowRH.lean:375, 432, 463`.

Věta začíná „Two companion Tier (A) Gaussian lemmas“, ale následují tři samostatné výsledky:

1. `gaussian_mills_tail_le`;
2. `gaussian_beta_half_dichotomy`;
3. `gaussian_two_mode_obstruction`.

**Oprava:** `Two` → `Three`. Formální výroky ani matematický argument se nemění.

## 4. Úplná matice uzavření 23 položek R4a

„Uzavřeno“ níže znamená, že je požadovaná oprava přítomna a byla zkontrolována v rozsahu dostupných dat. Neznamená nový Lean replay. U tří řádků označených částečně zůstává pouze uvedený minor zbytek, nikoli celý původní major problém.

| R4a | Stav R4b | Důkaz v aktuálním kandidátu |
|---|---|---|
| **E1** | **Uzavřeno pro původní startup chybu** | Scanner ř. 41–46: import před použitím, guard neprázdné cesty. `--help` skutečně exit 0. Nové funkční nedostatky jsou R4b-m2. Přidání smoke testu do externího finalizeru nelze z ZIPu ověřit. |
| **M1(a–g)** | **Uzavřeno** | `main.tex:164–191, 310–331`, PDF str. 6 a 10. Dvě ukázky jsou označené jako ASCII transliterace; `Real/Nat`, explicitní instance, casty, attribution `closedRH`, `have hx; rw [hx]`, `Ne/Not/Dvd.dvd` i 16 řádků odpovídají zdrojům. |
| **M2** | **Uzavřeno** | TSV rozlišuje upstream LF, cut LF a CRLF; 892/892 verbatim LF rovností, 7/7 Stage-1 receipt digestů odpovídá CRLF sloupci. `patches/live_cuts/README.md:9–13`, `main.tex:337, 393`. Nezaměňuji to za nové hashování 897 externích upstream souborů. |
| **M3** | **Částečně; zbytek minor** | Přidány požadované kontroly patch statistik, TSV, zdrojů a manifestů proti receiptům; běh pro aktuální balíček úspěšný. Chybějící manifest ale nevynutí chybu: R4b-m1. |
| **M4** | **Částečně; zbytek minor** | `patches/live_cuts/README.md:37–50` nyní jmenuje `<setup.json>`, oba způsoby volání a proměnné prostředí; PDF nárok zúžen (`main.tex:391, 398`). Silnější slogan zůstal v README/Zenodo: R4b-m5. |
| **M5** | **Uzavřeno** | R4a je přibalen; R4b je výslovně scheduled/pending (`main.tex:843, 1151`; provenance:21,43; Hexagon:33). Konceptové DOI je tak označeno, v1.1.0 DOI není vydáváno za nový version DOI. |
| **M6** | **Uzavřeno** | Obnoveny unarchived/local-cache kvalifikace (`main.tex:202–207, 246, 250, 300`), hranice `hLit/PUnit/reachability` (288–289), chybějící hashe přednačtených objektů (398), unbundled uncut DAG (985), general Laplace versus ζ (754), unarchived log (1125) a simulated/live rozdíl (361). |
| **M7** | **Uzavřeno** | `lean/archive_linked/README.md:22, 25, 29, 34, 37` má aktuální odkazy a popis nyní přibalené project layer. |
| **M8** | **Částečně; zbytek minor** | `NOTICE` i hlavní README/CFF/Zenodo/provenance mají carve-out; samostatné Hexagon licenční pole a soupis dalších přiznaných adaptací potřebují doplnit: R4b-m4. |
| **m1** | **Uzavřeno** | `main.tex:1126`, PDF str. 32: 28 357,04 + 2 743,43 = 31 100,47 s; po přičtení `pf_sec = 0,01` vychází asi 2,96 s orchestration overhead do 31 103,44 s. |
| **m2** | **Uzavřeno** | `main.tex:57` a Hexagon abstract:22 uvádějí „relative to Stage 1“. Rozdíl vůči Phase-1 cache 4 953 je oddělen na ř. 389. |
| **m3** | **Uzavřeno** | `main.tex:92, 392, 824`; README:15: rozdělení 18 modulů v import closure + 9 auxiliary/bridge. |
| **m4** | **Uzavřeno** | `main.tex:395`, README:20 a patches README:22–24 přesně omezují manifesty na 900+4 compiled cut objekty. |
| **m5** | **Uzavřeno** | `main.tex:299`, PDF str. 10: `LiteratureCMHypothesis` je výslovně mimo 12 `fat_structures`. |
| **m6** | **Uzavřeno** | `main.tex:715–721`, PDF str. 21: obnovená věta `bohr_positive_syndetic` a důkaz konečnými fázovými boxy. |
| **m7** | **Uzavřeno** | `main.tex:1131`, PDF str. 32: lidský nearchivovaný posudek se za přibalený nevydává; rozdělení rukopisu ani clean-machine run se neprohlašují za uskutečněné. |
| **m8** | **Uzavřeno** | `.zenodo.json:6`, `AI_DISCLOSURE_AND_PROVENANCE.md:32`: „across 5 of 175,181 files“. |
| **m9** | **Uzavřeno** | `main.tex:202`, tab. 2 str. 7: +15 784 je rozdíl různých rootů, vysvětlení je hypotetické a bez bundled receipt rozkladu. |
| **m10** | **Uzavřeno** | README:21; patches README:27; `main.tex:396`: starší `SliceFrontendV2_OSS.lean` je odlišen od exact producer `tools/live_cuts/SliceFrontendV2.lean`. |
| **m11** | **Uzavřeno** | `main.tex:393` a README:16: přímých 25 = 18 Tier A/diagnostic + 7 Stage-2/3; chybějící receipt hashe dvou Stage-1 project souborů jsou přiznány. |
| **m12** | **Uzavřeno** | `main.tex:91`: 175 181 bez `Challenge.lean`, 175 182 total paths. |
| **m13** | **Uzavřeno a nově externě ověřeno** | `main.tex:113, 581, 1119`: Miller–Stanton arXiv v1 §7 Thm 7; Jaswal v2 snapshot/hash obnoven. Přesný arXiv v1 i Jaswal PDF byly staženy Pythonem. |
| **m14** | **Uzavřeno** | `requirements.txt:1–5` rozlišuje stdlib runners a NumPy scanner; nepoužívané importy z live-cut runneru odstraněny. |

`reviews/README.md:15` proto zatím nemá tvrdit, že všech 23 bodů bylo bezezbytku uzavřeno před R4b. Při doplnění tohoto posudku je třeba aktualizovat přehled stavů; historický text R4a se nemá zpětně přepisovat tak, aby vypadal, že recenzoval tento opravený kandidát.

## 5. Struktura, „kočkopes“, @Rob a epistemická čistota

### 5.1 Co audit-first přestavba skutečně udělala

Hlavní osu nyní tvoří audit: §1 přehled zjištění a úrovní důkazu, §2 anatomie a rozhraní, §3 živé řezy, §4 extrakční mapa. Matematické části jsou označeny jako dvě případové studie v §§5–6 a §7 řeší verifikaci a provenienci. Vazba prvního případu na A2 je vyložena na začátku §5; vazba druhého na analytickou část architektury na začátku §6.

Tato forma podstatně zmírňuje problém směšování žánrů. **Není ale pravda, že splnila doslova všechny požadavky @Rob.** Původní lidský posudek není přibalen; mám jeho checklist v R4a:25–41 a popis v `main.tex:1131`. Nelze nezávisle potvrdit úplné znění všech jeho patnácti minor požadavků, které zde nejsou reprodukovány.

| @Rob položka podle checklistu v R4a | Stav aktuálního kandidáta |
|---|---|
| M1 — rozdělit žánry/rukopis | Audit vede, případové studie jsou odlišeny; rukopis zůstává spojený. Přijatelné strukturální rozhodnutí, ne doslovné splnění návrhu na rozdělení. |
| M2 — titul a přibližně 170 slov abstraktu | Dlouhý titul zůstává; plain-text abstrakt má **250 slov** a část interní terminologie. Číselný limit platformy splňuje, 170 slov nikoli. |
| M3 — glossary | Přítomen v §1.2. |
| M4 — clean-machine `--external-check` | Nadále neprovedeno, nyní výslovně přiznáno. |
| M5 — project layer, patche, typy, counts, manifests | Požadované materiály přibaleny; rozlišena skutečná data a externí předpoklady. |
| M6 — findings první, SHA/timings do appendix | Provedeno. |
| M7 — výslovný lidský statement | Lidská odpovědnost a role uvedeny. Není výslovné tvrzení o ručním ověření všech referencí člověkem; nelze je doplnit jen kvůli checklistu, pokud to neproběhlo. |
| M8 — Kozma–Oravecz, Behrend, Ruzsa | Prior art i rozlišení konstant zachováno. |

Čistý stroj, zkrácení abstraktu a rozdělení článku proto nelze označit za hotové. Nezařazuji je znovu jako nové zásadní chyby: autor nyní deklaruje dosažený rozsah otevřeně a audit-first struktura je sama o sobě obhajitelná.

### 5.2 Obnovené hranice důkazu

Opravený text opět rozlišuje:

- **Tier A:** čtrnáct archive-free modulů, tři kernel lineages a pět běhů nad společným exportem;
- **Tier A\*:** archive-linked ověření vůči trusted imports; live cuts výslovně **reported**;
- **Tier B:** deterministické strukturální analýzy konkrétního DAG;
- **Tier C:** simulace, čtení zdrojů, numerické/symbolické experimenty a ruční důkazy.

Zvlášť důležité je obnovení Remark 2.1 (`main.tex:286–290`, PDF str. 9): libovolné `TextbookSchema`, neprůhledné `hLit`, triviální `True` slots, dummy `PUnit.{2}`, ignorování `hLit` v archive-linked enginu a rozdíl mezi source/subcone reachability a logickou nutností jsou nyní uvedeny. Dvanáct `RHAndSharpPrimes` vět se správně popisuje jako redukce z RH-ekvivalentního supply recordu.

Text také nezaměňuje konstruované `PositiveLFunctionData` za nepodmíněný důkaz všech přenášených GRH: okna, symetrie nul, primitivita a externí Dedekind identifikace zůstávají oddělené. Superoscilační konstrukce je výslovně o obecných Laplaceových transformacích, nikoli o samotné ζ. Deklarační extrakční mapa se nevydává za samostatný úspěšný Lake build.

Staré byteově zachované komentáře, které přehánějí tyto výsledky, jsou konkrétně opraveny erraty v `lean/archive_linked/README.md`. Nezapočítávám je znovu jako otevřené chyby, například chybnou poznámku o `-t₀` nebo importech `PrincipalThmBcOne`.

## 6. Nezávislá non-Claude kontrola požadovaných složek

| Složka | Výsledek a přesný rozsah |
|---|---|
| `PrincipalThmBcOne.lean` | Zdrojová kontrola potvrzuje `deg_ofChar_one` a následnou nemožnost lichého prvočísla dělícího stupeň 1. Dva restatované consumers a třetí přepojený call-site jsou popsány správně. Stage-3 source hash odpovídá receiptu. |
| Obě Lean ukázky v PDF | V `main.tex` jsou právě dvě prostředí `verbatim`. Ukázky na PDF str. 6 a 10 souhlasí významově i v opravených detailech se staged zdroji. Jsou přiznanou transliterací, nikoli slibem samostatně kompilovatelného ASCII souboru. |
| Pět souborů `ClaudeAutopsy` | Všech pět source hashů sedí; 684 řádků, 24 deklarovaných theorems a 19 `#print axioms`. A1 odstraňuje dva redundantní vstupy, nikoli veškerou resolution; A2 rozlišuje větev s `down`; A3 je správně omezen na extremální admissible error data. |
| `KLevelChainIIArcs.lean` | 392 řádků, 19 exportovaných targetů; hash sedí. Nezávisle enumerováno 8 178 nevšude-thick cyklů délek 1–12: součet arc délek je n a zákaz R po sobě jdoucích thick pozic dává `lenT ≤ R`. Kombinatorický general-R výsledek se nevydává za dosud otevřené `PerCutAlt(R ≥ 4,c₁)`. |
| `CertificateGroundingFamP.lean` | 156 řádků, 5 targetů; source hash sedí. Parametrický skeleton neodstraňuje RH-ekvivalentní supply hypotézu; Remark 2.1 tento význam vystihuje. |
| Scanner | Kromě CLI testů byly `_bfs`, `analyze` a `scan_partition` porovnány s nezávislou množinovou implementací na 100 scénářích nad DAG s 80 uzly, 228 hranami a 7 skupinami. Žádná neshoda v kontrolovaných BFS/boundary/closure výsledcích. Nejde o přepočet nedostupného původního DAG. |
| `next_live_cuts_closures.json` | Historický `S895` je správně odlišen od hotového live Stage 2. Ověřeno `231+41+9+5+23=309`, `3751+309=4060`, `1264848−4060=1260788` a surface `19+4=23`. Zůstávají cesty z R4b-m3. |
| `NOTICE` | Výjimky jsou skutečně přibaleny a provázány s hlavní dokumentací; zbývající nesoulady jsou v R4b-m4. |

Tato kontrola nepřebírá matematický souhlas Claude recenzenta jako důkaz. Zároveň nepředstírá nový kernel replay tam, kde zde chybějí toolchain a externí objekty.

## 7. Reprodukovatelnostní balíček: ověřené vztahy

### 7.1 Patche a 897 modulů

Oba patche mají správné hlavičky, délky hunků a počty měněných řádků. Pět měněných souborů přesně odpovídá pěti položkám označeným `modified` v TSV:

| Zásah | Přidané / odstraněné řádky |
|---|---:|
| F: `ThetaLocalInputs` | +0/−33 |
| P: `UnitaryGroupThirdPlaceHypotheses` | +0/−14 |
| P: nahrazení `P.siegelEisensteinSimplePole` | +1/−1 |
| cm: odstranění pole v `LitAut` | +0/−1 |
| cm: úprava konstruktoru `TopMainZj` | +1/−1 |
| **Celkem Stage 2** | **+2/−50 v pěti souborech** |
| **Stage 1, jen dva P zásahy** | **+1/−15 ve dvou souborech** |

TSV má 897 jedinečných názvů modulů a flat IDs: `488 F + 6 P + 1 P+F + 400 CM_DAG + 2 CM_BRIDGE`. To je `495 P|F + 402 CM`. Počet `modified=5`, `verbatim=892` souhlasí.

Ve všech **892/892** verbatim řádcích se `upstream_sha256` rovná `cut_source_lf_sha256`. Žádný z 897 CRLF hashů se nerovná upstream LF hashi; při doložené konvenci to není chyba. Všech sedm Stage-1 `source_sha256` se shoduje s příslušnými CRLF hodnotami TSV. Potvrzuji tedy konzistenci line-ending kontraktu a distribuovaných záznamů; neprohlašuji novou externí byteovou kontrolu všech upstream zdrojů.

### 7.2 Manifesty 900+4

Stage-2 manifest má 897 archive objektů ve shodném pořadí s TSV a tři project objekty; Stage-3 manifest čtyři project objekty. Ověřeno:

- všechny tři finální Stage-2 velikosti a SHA proti receiptu;
- všechny čtyři Stage-3 velikosti a SHA proti receiptu;
- dalších sedm Stage-1 `.olean` záznamů a patnáct F-bench záznamů proti Stage-2 manifestu;
- současná Stage-3 hashová vazba na Stage-2 receipt.

Správná formulace je **manifesty pro všech 900+4 zkompilovaných cut objektů**. Nejde o hashe celého upstream/import prostředí. Chybějící hashové provázání přednačtených `ArchitectureSimplified` a dalších support/project objektů je nyní v §3.3 explicitně přiznáno.

### 7.3 Hranice „auditable & patch-reconstructible“

Tento popis je obhajitelný. Balíček poskytuje zdrojové změny, identifikaci externí revize, project layer a historické záznamy. Plný replay navíc potřebuje původní archive prostředí, build objekty, lokální `ModuleSetup` mapu a odpovídající frontend build. Dokumentace tuto hranici nyní většinou říká otevřeně. Generátor mapy ani nová nezávislá validace strojového prostředí tu přibaleny nejsou; viz R4b-m5.

## 8. Matematika, všech 15 tabulek a primární citace

### 8.1 Tabulky

| Tabulka | Skutečná PDF strana | Kontrola |
|---:|---:|---|
| 1 | 5 | Přehled složek a součty: 14 modulů, 8 066 řádků, 147 primary targetů. |
| 2 | 7 | Rozlišení rootů/cache/exportů/live BFS; rozdíly sedí, nearchivované hodnoty označeny. Upstream 1 468 418 navíc potvrzeno na Sutherlandově primární stránce. |
| 3 | 8 | Všech 15 procent přepočteno vůči 1 264 848; správné jmenovatele horního/dolního panelu. |
| 4 | 11 | Pět jednotlivých diff statistik a jejich součet odpovídají patchům. |
| 5 | 12 | Všechny tři stage a rozdíly: −3 862, −222, −4 084; total-decl rozdíly −3 906, −225, −4 131. |
| 6 | 14 | Všechny uvedené pětice size/main/mods/out/closure souhlasí s extraction summary; 14 gems → 13 non-nested → 5 343. |
| 7 | 18 | Nezávisle spočtené SNF pro K=2,…,8; indexy, e(K) i pairwise bound správně. |
| 8 | 20 | Pět abelian produktů, diskriminanty a stupně v souladu se zdroji; conditional GRH qualifier přítomen. |
| 9 | 24 | Všech 65 souborů a 19 547 řádků, rozdělení po složkách; 147 primary targetů výslovně nezahrnuje tři passing diagnostics. |
| 10 | 26–27 | 60 různých ID, 145 položek a 145 různých live leaves; sloučení a počty pilířů sedí. |
| 11 | 28 | Kalibrace pěti clusters zachovává rozdíl mezi slabším rozhraním a plnou klasickou větou. |
| 12 | 29 | Všech 27 řádků a tři live sloupce souhlasí s audit JSON; uncut sloupec je přiznaně z nepřibaleného DAG. |
| 13 | 30 | Názvy a smysl vypsaných Lean signatures kontrolovány proti zdrojům; interface reduction oddělena. |
| 14 | 31 | Source/receipt hash prefixes, počty a exportní ledger; přesný součet 11+3 exportů **2 870 657 457 B**. Fyzické exporty nejsou přibaleny. |
| 15 | 32 | Přehled přibalených R1a–R4a; R4b výslovně pending. |

### 8.2 Konkrétní nezávislé matematické kontroly

U Smithovy formy byly sestaveny celočíselné Vandermondovy matice `V[i,j]=(2i)^j` a jejich SNF spočtena SymPy, nikoli jen převzata z receiptů. Pro K=2 až 8 výsledky odpovídají `a_j = j + v₂(j!)` a

\[
e(K)=(K-1)+v_2((K-1)!)=2(K-1)-s_2(K-1).
\]

Například K=8 dává valuace `0,1,3,4,7,8,10,11`, valuaci indexu 44, e(K)=11 a uniformní pairwise hodnotu 21. Záznamy 133 experimentů se správně rozkládají na 109 phi a 24 cyclotomic běhů; počet 111 labels není počet všech běhů.

Cramérova hranice přepočtená s vysokou přesností:

\[
\sigma_{\rm rate}(1)=58.413866674693797\ldots,
\quad
\sigma_{\rm rate}(1/64)=67426.443643052081\ldots.
\]

Rozvoj poměru `9/4 + 3δ/8 + 7δ²/32 + O(δ³)` souhlasí s vytištěným `9/4(1+δ/6+O(δ²))`.

Ruční adversariální kontrola neodhalila chybu v signed Moser konstrukci, balanced radix s neomezeným nejvyšším koeficientem, scaled CRT liftingu, all-K Smithově důkazu nad Z₂ ani v přechodu od polynomů k formálním řadám. Stejně tak prošlo centrování Mellinova transformu a znaménko residua `−h/[ρ(ρ−1)]`.

Obnovená `bohr_positive_syndetic` je na PDF str. 21 skutečná věta s důkazem. Absolutní konvergence dává uniformní kontrolu ocasu; konečné fázové boxy dávají relativně husté téměř periody a kladná hodnota se přenese na syndetickou množinu. Volba `η=F(t₀)/2` souhlasí s Lean výrokem. Jde o správně oddělený attained-supremum mechanismus, který sám neřeší unattained-supremum případ.

U superoscilačního blokového součtu byly prověřeny podmínky indukce, staré i nové ocasy, diskrétnost pólů, jejich nekancelování a normální konvergence mimo póly. Zdroj jasně odlišuje konstruovaný obecný Laplaceův transform od ζ. V finite-band averaging důkazu a následném Stieltjes odhadu jsem také nenalezl matematickou chybu. Toto nejsou tvrzení o novém formálním ověření těchto ručních argumentů.

### 8.3 Ověřené primární citace

**Miller–Stanton.** Přesný [arXiv:1704.03539v1](https://arxiv.org/pdf/1704.03539v1) byl po neúspěšném webovém fetchi stažen Pythonem: **158 245 B**, 16 stran, SHA-256 `7234ede9ac0317f739b35cff23086df3aa22d3796f501f8120516449f59f4d55`. Na str. 15 je **§7, Theorem 7**; specializace `a=2, q=1` dává invarianty `2^j j!`. Pin v rukopisu je tedy ověřen proti skutečné v1. [Autorova alternativní kopie](https://www-users.cse.umn.edu/~stant001/PAPERS/StantonMillerFinal.pdf) obsahuje odpovídající tvrzení, ale jde o jiný binární PDF soubor; nezaměňoval jsem je.

**Jaswal v2.** [Autorův PDF](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf) byl stažen: **899 971 B**, 55 stran, SHA-256 `58901a93fae92e92e01e71c8ce46d872556c975726196be51c462c37a3912fea`. Souhlasí s prefixem v `main.tex:1119`. **Theorem 3.2, str. 12**, skutečně uvádí libovolné `λ>1`. Rozlišení `RecTExists` od plné LLC má oporu na str. 3 a 40–42. Interní označení je Version 2, November 21, 2026; údaj o pozdější serverové aktualizaci je odlišný typ data.

**Slijepčević.** [Primární PDF 2611.00812v1](https://hexagonmath.org/pdf/2611.00812v1) byl obsahově načten, 94 stran. **Proposition 2.2 na str. 8 také obsahuje obecné `λ>1`.** Interval `[Y,Y^(3/2)]` je pravdivá specializace používaná v další aplikaci. Přesnější prior-art věta by uvedla obecnost obou předchůdců; současná specializace není matematicky nepravdivá a nepočítám ji jako sedmý nález. Python download tohoto PDF vrátil 403, proto zde není tvrzeno nezávislé ověření jeho byteového hashe.

**Sutherland.** Hodnota **1 468 418** pro původní export byla navíc ověřena na [primární verifikační stránce MIT](https://math.mit.edu/~drew/grh/index.html), v řádcích pro con-leche/con-ron. Nejde o receipt nových autorových live-cut běhů a tyto dvě provenience nejsou sloučeny.

## 9. PDF sazba a bibliografická hygiena

Celý PDF byl renderován a všech 34 stran vizuálně zkontrolováno. Automatická kontrola textových souřadnic neodhalila text mimo horizontální sazební okraje; vizuálně nebyly nalezeny oříznuté či překryté tabulky, kód nebo vzorce. Několik tabulek stojí na samostatných float stranách s velkým bílým prostorem; to není přetečení.

Ověřeno:

- **0 výskytů `??`** v extrahovaném PDF;
- **15 tabulek**: 14 `table` prostředí a jeden `longtable`;
- **0 nevyřešených interních labelů**, 0 duplicitních labelů;
- **27 bibliografických položek**, všechny citovány; 0 nevyřešených citation keys;
- `paper/main.tex` je čisté ASCII;
- obě Lean ukázky v PDF zachycují opravený zdrojový obsah.

**Kompilační log jsem nově nepotvrdil.** Automatický bezpečnostní přezkum zablokoval pokus Tectonicu o kontakt s `relay.fullyjustified.net` i při `--only-cached`; následná čistě lokální alternativa XeLaTeX neměla nainstalovaný `xelatex.fmt`. Audit proto potvrzuje stav dodaného PDF, nikoli nově získaný počet LaTeX warningů. Absence vizuálního přetečení a absence compiler warningů nejsou totéž.

## 10. Zenodo a Hexagon metadata

Plain-text abstrakt na ř. 22 Hexagon metadat má **1 842 znaků** včetně mezer, **1 843 UTF-8 bytů** a **250 slov**. Pod zadaným limitem 1 920 znaků zbývá **78 znaků**. Obsahově odpovídá abstraktu v `paper/main.tex:55–61`, včetně důležitého „relative to Stage 1“ a pure-AI věty.

Titul, autor, deklarovaná afiliace Masaryk University, ORCID, kontaktní adresa a verze 2.0.0 jsou napříč metadata soubory konzistentní. Afiliace je ověřena jako shodná deklarace v dokumentech; audit neověřoval pracovněprávní nebo institucionální status autora.

Pure-AI disclosure je přítomen v PDF, `AI_DISCLOSURE_AND_PROVENANCE.md`, README, `.zenodo.json`, CFF a Hexagon metadatech. Lidská odpovědnost a nepřítomnost formálního časopiseckého review nejsou vypuštěny. Kódování JSON i YAML CFF se úspěšně parsuje.

Konceptové DOI `10.5281/zenodo.24555198` je označeno jako all-versions concept DOI. Starší `24555199` a `24558569` jsou uvedeny jako v1.0.0 a v1.1.0; nejsou vydávány za nový version DOI. Hexagon ř. 40 výslovně říká, že versioned DOI v2.0.0 se teprve doplní po sign-off. **Předčasný DOI placeholder jsem v aktuálním publikačním textu nenašel.**

R4b není předčasně označeno za dokončené: `main.tex:843, 1151`, provenance:21,43 a Hexagon:33 je označují jako scheduled/pending. To je správně. Sebehodnotící výrok o uzavření všech 23 starších položek v `reviews/README.md:15` je jiná věc a musí být sladěn s výsledkem tohoto auditu.

Publikační soubory uvedené v Hexagon upload checklistu, například samostatný `hexagon_source.zip`, nejsou těmito přílohami doloženy jako již vytvořený či nahraný balíček. Checklist je návod, nikoli potvrzení uskutečněného uploadu. Z přiložených materiálů ani z neúspěšných veřejných fetchů cílových stránek nelze potvrdit, že nový Zenodo deposit nebo `2611.01152v2` již existuje. Jejich nedostupnost zároveň není důkaz neplatnosti cílových identifikátorů.

Zbývající metadata opravy jsou R4b-m4 a R4b-m5; není nutné vymýšlet předčasný version DOI ani předčasně tvrdit dokončení nového kernel replay.

## 11. Co je potřeba před finálním zabalením

Opravit šest konkrétních nálezů; aktualizovat katalog review tak, aby odkazoval na skutečný R4b výrok; znovu sestavit PDF po změně `Two → Three`; po sanitizaci receiptů zkontrolovat jejich vzájemné hashové vazby; poté přepočítat `SHA256SUMS.txt` a sestavit nový ZIP. Počet souborů a položek manifestu má odpovídat novému obsahu, nikoli být mechanicky zachován na 151/150 po přidání posudku či redakčního záznamu.

Pro závěrečnou lokální kontrolu postačí cíleně zopakovat úplné SHA ověření, oba standardní příkazy, negativní test chybějícího manifestu, scanner s čerstvým `--out` a `--only raw`, globální scan `<WORKSTATION_USER>`, a kontrolu nového PDF. Tyto opravy samy o sobě nevyžadují tvrdit, že proběhlo nové ověření historických 94 GB importů.

## Závěrečný výrok v požadovaném formátu

- **Verdikt:** `ACCEPT WITH MINOR REVISIONS`
- **Souhrn:** `E = 0 / M = 0 / m = 6`
- **Seznam nálezů (E / M / m):** **E: žádný; M: žádný; blokující matematické nálezy v prověřeném rozsahu = 0.** Zbývá šest minor oprav:

| ID | Přesné místo | Oprava |
|---|---|---|
| **m1** | `tools/live_cuts/run_live_cuts_repro.py:249–259, 338–350` | Nepovolit `BUNDLE_VERIFIED` bez manifestu nebo požadovaných položek; chybějící hash kontrolu nesmí tiše vypnout. |
| **m2** | `tools/live_cuts/mathlib_extraction_scanner.py:345, 814, 1691–1714`; README:21; patches README:29; `main.tex:107,1119` | Vytvářet výstupní adresář, opravit samostatný raw režim a zdokumentovat/připnout `dominators_cache.npz`. |
| **m3** | Sedm receiptů a všechny řádky uvedené v §3/R4b-m3; Stage-3 `baseline_receipt_sha256:5` | Sanitizovat 53 skutečných cest `<WORKSTATION_USER>`, zachovat transparentní provenienci a opravit distribuované hashové vazby. |
| **m4** | `HEXAGON_SUBMISSION_METADATA_v2.0.0.md:12`; `NOTICE:7–10`; `A1RedundancyTop.lean:7–11,40–46` a uvedené live-cut kopie | Doplnit `subject to NOTICE` do licenčního pole a rozšířit soupis přiznaných upstream adaptací. |
| **m5** | `README.md:13`; `.zenodo.json:6` | Sjednotit nárok s PDF na auditovatelnost a rekonstrukci patchů, s explicitními externími předpoklady a otevřeným replay. |
| **m6** | `paper/main.tex:726`, PDF str. 21 | Změnit „Two companion … Gaussian lemmas“ na „Three …“. |
