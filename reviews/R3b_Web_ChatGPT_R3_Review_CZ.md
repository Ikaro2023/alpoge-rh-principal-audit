# Nezávislý recenzní posudek R3b — release v1.1.0

**Rukopis:** Five-Checker Machine-Verified Results on Alpöge’s Riemann Hypothesis Architecture: Sphere-Free Behrend Sets, Positive L-Function Windows, Sub-Polynomial Barriers, and Structural Decompression.

**Datum:** 26. listopadu 2026. **Auditor:** OpenAI ChatGPT, tento běh R3b; kontrola rozdělena mezi hlavního auditora a tři paralelní auditní větve. Žádná z větví nebyla Claude. Předložené zdroje, receipts ani archiv nebyly měněny.

## 1. Verdikt a rozsah schválení

## ACCEPT WITH MINOR REVISIONS — 0 E / 0 M / 4 m

**Release doporučuji zveřejnit na Zenodo jako novou verzi a předložit na Hexagon po čtyřech drobných opravách uvedených v §8.** V nových třech komponentách jsem nenašel prokázanou matematickou chybu, vadný hash nebo nesprávný hlavní číselný výsledek. Všechny čtyři Major body z R3a jsou uzavřeny v rozsahu odpovídajícím nynějším tvrzením rukopisu. Z původních čtrnácti Minor bodů je dvanáct uzavřeno a dva mají drobný dokumentační zbytek.

Toto je schválení publikovatelnosti deklarovaného výzkumného artefaktu a jeho popisu. **Není to potvrzení nového nezávislého kompletního Lean replay, opakovaného průchodu původním milionovým DAG ani vlastní certifikace Riemannovy hypotézy.** Tyto tři silnější závěry z dostupných podkladů a běhů nevycházejí.

| Třída | Počet | Význam v tomto posudku |
|---|---:|---|
| Critical / Error, E | **0** | Nenalezena rozbitá integrita, chybný hlavní výsledek nebo prokázaný vadný důkaz. |
| Major, M | **0** | V deklarovaném rozsahu nezůstává nový blokující rozpor mezi tvrzením a evidencí. |
| Minor, m | **4** | Absence versus eliminace 27 jmen; plošné tvrzení „self-contained“; označení nearchivovaného auditu; verze Lake balíku. |

Neúplná reprodukovatelnost není přehlédnuta. Je nyní výslovně přiznána a rozsah tvrzení je na ni navázán. Proto ji znovu nepočítám jako Major. Pokud by autor chtěl místo označení **Tier (A*, reported)** tvrdit nezávisle reprodukovaný celý Stage-3 důkaz, schválení by takovou změnu nepokrývalo.

### Nezávislost a COI

R3b nevychází z toho, že předchozí recenzent označil problém za opravený. Současné soubory byly přímo čteny a klíčové údaje byly přepočteny. Nejde o Claude kontrolující vlastní nové komponenty. Současně plně přebírám zveřejněnou informaci, že starší části práce vznikaly také pomocí OpenAI systémů; „ne-Claude“ neznamená absenci veškeré dodavatelské souvislosti. Tento posudek není lidská odborná recenze a nemá být tak označován.

## 2. Přesná identifikace vstupů a provedené kontroly

| Vstup | Velikost | SHA-256 |
|---|---:|---|
| `zenodo_release_v1.1.0.zip` | 1 141 834 B | `560925b97e5f3db8eeaba33c8ef9cccf5a328d5aab60d99b6bc868e321801a8d` |
| `main_v1.1.0_r3b.pdf` | 423 006 B; 40 stran | `e8d1731f5dceb033ab68a7bee020e418aaf150129529d4eb9c7118d425a6cdd9` |
| `HEXAGON_SUBMISSION_METADATA.md` | 8 242 B | `98f6b13f44e4e3bbdb3f9e7f672dcad14881fac80280ab7c0acf00e37cee0c58` |

Přímo ověřeno vlastními kontrolami:

- ZIP má **107 souborů**, žádné duplicitní názvy, žádnou chybu CRC a žádné nebezpečné cesty nebo symlinky. Rozbalený obsah je bitově totožný s členy ZIPu.
- `SHA256SUMS.txt` má **106 položek**, přesně pokrývá všechny ostatní soubory a **106/106 hashů souhlasí**. Shoda manifestu dokládá integritu dodané sady, nikoli nezávislou autenticitu producentových běhů.
- Vnější PDF je **bitově totožné** s `paper/main.pdf` v ZIPu. Recenze tedy nesrovnává text z jiného buildu.
- Pod `lean/` je **33 souborů a 15 420 řádků**. Po odstranění vnořených komentářů a řetězců nebyly nalezeny tokeny `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool` ani `trustCompiler`. Tento scan se týká přiložených zdrojů, nikoli nepřiložených importů. Nativní tooling pod `tools/` má odlišný deklarovaný rozsah.
- **42 JSON receipts** projde striktním parserem odmítajícím duplicitní klíče, `NaN` a `Infinity`; výskyt `sorryAx` je nula. Rozdělení je 12 five-kernel, 3 diagnostické, 9 archive-linked, 8 strukturálních a 10 výpočetních záznamů.
- Z **32 polí `source_sha256`** se **21** vztahuje k přiloženým zdrojům a jejich hashe souhlasí. Zbývajících **11** odkazuje na nepřiložené patche nebo projektové zdroje; aktuální erratum to správně rozlišuje.
- `paper/main.tex` je čisté ASCII. Číselné údaje byly kontrolovány také ve skutečném PDF, zejména na stranách 24–28. Vybrané stránky včetně tabulky 5 byly vizuálně zkontrolovány bez zjištěného ořezu nebo překryvu obsahu.
- `tools/reproduce_lean4.py --dry-run --external-check` úspěšně vygeneroval plán pro **24 modulů**: 7 support, 8 core, 6 companion a 3 diagnostické. Jde o kontrolu plánu, nikoli spuštění dokazovačů.

Hlavní samostatný program `r3b_validate_release.py` provedl **230 kontrol, 230 PASS / 0 FAIL**. Druhý program `structural_check.py` provedl **88 kontrol, 88 PASS / 0 FAIL**. Jde o kontrolní podmínky integrity a aritmetiky, nikoli o počet nezávisle dokázaných matematických vět. Dokumentační Minor nálezy vyžadují sémantické čtení a těmto výsledkům neodporují.

### Co v tomto kole nebylo nově spuštěno

Lean, Lake, `leanchecker` ani externí export checkery zde nebyly dostupné. Navíc chybí upstream archiv, potřebné části autorské project layer, patche, producentův frontend a `.olean` objekty. Instalace samotného Lean by reprodukci živých řezů neumožnila.

Nepodařilo se ani nové sestavení PDF: lokální pdfLaTeX skončil před zpracováním rukopisu kvůli chybějícímu `pdflatex.fmt`; Tectonic neměl dostupný cache resource bundle. **Nejde o zjištěnou chybu TeXu.** Neprohlašuji ale za vlastní výsledek nový bezchybný překlad nebo nulu LaTeX warnings. Kontroloval jsem dodané PDF a jeho shodu s archivem.

## 3. Stage 3: Stickelbergerův bypass

### 3.1 `deg_ofChar_one`

V `lean/archive_linked/live_cuts/PrincipalThmBcOne.lean`, ř. 32–42, je matematická logika správná. Důkaz rozbalí stupeň definovaný pomocí indexu podgrupy, použije `Subgroup.index_eq_one` a využije triviálnost grupy jednotek modulo 1. Každý její prvek se rovná 1, a proto leží v příslušné podgrupě. Výsledkem je přesně

`(AbF.ofChar Formalism.HC.PChar.one).deg = 1`.

Není zde potřeba Stickelbergerův odhad. Statický audit však nemůže zopakovat definicionální elaboraci nepřiložených definic `AbF.ofChar`, `AbF.deg` a `PChar.one`; to zůstává kryto producentovým kompilovaným prostředím a jeho receipts.

### 3.2 `thmBcFreeAt_of`

Řádky 83–155 obsahují podstatný nový argument. Tvrzení pracuje s jedním pevným `M : AbF`, hypotézou `M.deg = 1`, archivní dělitelnostní vlastností `hD` a `hP : PrimeBound`. Neprokazuje neomezené univerzální `ThmBc` bez předpokladů.

Je-li liché prvočíslo `l` dělitelem `finrank ℚ E`, pak `hD` implikuje `l ∣ M.deg`. Po dosazení stupně 1 dostáváme nemožné `l ∣ 1`. **Důkaz správně nevylučuje prvočíslo 2 a netvrdí, že `finrank ℚ E = 1`.** Dvojka je později vyloučena hypotézou `hS2` právě pro množinu, přes kterou se sčítá. To je zásadní detail; nesprávné vynechání této podmínky by argument zneplatnilo, ale zde k němu nedochází.

První část závěru zajišťuje `PrimeBound`. Druhá část rozděluje součet na prvočísla dělící a nedělící stupeň pole. Dělitelová větev je prázdná a nahrazuje původní použití Stickelbergerova odhadu. Zbývající větev používá `PrimeBound`, logaritmický odhad a nerovnost

\[
(t-1)(2t+5)\leq 3t^2.
\]

Rozdíl pravé a levé strany je `t² − 3t + 5 = (t − 3/2)² + 11/4 > 0`. Nezápornost ostatních faktorů je v kódu zajištěna. Pomocný logaritmický odhad má konzistentní exponenty `4 + (t + 1) + t = 2t + 5`, správnou kontrolu kladnosti argumentu logaritmu a správný odhad faktoriálu. Volba konstanty `C = 0` je tudíž v daném specializovaném argumentu oprávněná.

### 3.3 `thmBcAtOne_of_psiBound`

Řádky 177–181 skládají předchozí výsledek, `deg_ofChar_one`, archivní `UpperTheory.V.Odd.deg` a `primeBound_of h`. Přímý term nevolá `stickBound` ani `StickBound`. Tvrzení zůstává **podmíněné `PsiBound`**. Odstranění Stickelbergerovy větve neodstraňuje všechny analytické ani aritmetické vstupy architektury.

`ThmBc.toAt` na ř. 163–165 má správný směr: původní univerzální hypotéza implikuje specializovanou. To dokládá zeslabení požadavku pro spotřebitele. K žádné nepodložené ekvivalenci těchto hypotéz se nepřistupuje.

Soubor opravdu restatuje **dva** spotřebitele pod slabší hypotézou. Přepojení třetího, privátního `principal_host_bound`, probíhá v nepřiloženém upraveném `PrincipalDirect.lean`. Nový text i erratum bod 9 to správně uvádějí; staré komentáře jsou zachovány jen kvůli bajtové kontinuitě.

**Statický sign-off této důkazové komponenty uděluji.** Netvrdím však, že pouhá absence názvu v tomto souboru dokazuje jeho tranzitivní absenci v celém importovaném prostředí. K tomu slouží reportovaný live BFS, který zde nebyl znovu spuštěn.

### 3.4 Typ `closedRH` a důvěryhodná hranice

Oba přiložené entry soubory skutečně deklarují `theorem closedRH : RiemannHypothesis` a používají term `AlpogeSimplified.Architecture.riemannHypothesis_of_simplified_alpoge PrincipalSupply.hSup`.

Přiložený support modul `ArchitectureSimplified.lean`, ř. 124–126, poskytuje převod `ZetaAutomorphicArakelovSupply → RiemannHypothesis`. V přiložených souborech nebyla nalezena konkurenční vlastní definice cíle `RiemannHypothesis`. Statický podpis tedy odpovídá požadovanému cíli.

Receipts ale neukládají plně rozepsaný typový výraz ani digest konkrétního support modulu použitého při živém běhu. Jeho dnešní hash v manifestu neprokazuje, že právě tyto bajty producent tehdy načetl. Tento limit je nyní výslovně zveřejněn.

`Environment.addDeclCore` v přiloženém referenčním toolingu kontroluje kopii těla a typu kořenové věty v prostředí s důvěryhodnými importy. **Není to nový průchod kernelu přes všechny importované důkazy.** BFS dosažitelnost a kernel recheck jsou dvě různé kontroly. Rukopis je nyní převážně správně rozlišuje.

### 3.5 Přesná live-cut aritmetika

| Metrika | Stage 1 | Stage 2 | Stage 3 |
|---|---:|---:|---:|
| Archive + project deklarace, oba kořeny | 1 263 979 | 1 260 117 | 1 259 895 |
| Archive + project moduly, oba kořeny | 146 187 | 145 643 | 145 601 |
| Všechny dosažitelné deklarace, `hSup` | 1 477 330 | 1 473 424 | 1 473 199 |
| Všechny dosažitelné deklarace, `closedRH` | 1 477 360 | 1 473 454 | 1 473 229 |
| Nepřítomná / kontrolovaná jména | 3/21 | 21/21 | 27/27 |

| Rozdíl | Archive + project deklarace | Všechny deklarace, oba kořeny | Archive + project moduly |
|---|---:|---:|---:|
| Stage 1 → 2 | −3 862 | −3 906 | −544 |
| Stage 2 → 3 | −222 | −225 | −42 |
| Stage 1 → 3 | **−4 084** | **−4 131** | **−586** |

Všechna tato čísla byla přepočtena z konkrétních JSON polí. U všech šesti root záznamů počet skutečných hodnot `false` odpovídá souhrnným počtům. Soubory uvádějí `accepted: true` a přesně sadu `{propext, Classical.choice, Quot.sound}`. To je ověřený obsah receipts, nikoli nový výsledek mého kernel běhu.

Platí `897 = 495 + 402`. Stage-2 receipt zahrnuje převzetí 495 dříve připravených P/F objektů a novou kompilaci 402 archivních cm modulů; nejde o časování kompletního nového 897modulového buildu. Stage 3 přebírá těchto 897 objektů, přidává nula archivních kompilací a uvádí čtyři projektové moduly. Dva různé soubory velikosti 402 — DAG closure s projektovými moduly versus live archivní closure s mosty — jsou nyní rozlišeny.

Vložené `live_kernel_audit` v obou run receipts jsou objektově totožné se samostatnými audity. Stage-3 `baseline_receipt_sha256` přesně odpovídá Stage-2 receipt. Všechny tři nové Lean zdroje mají shodné source digests s příslušnými receipts. Změna hashe `PrincipalDirect` a nezměněný hash `PrincipalSupply` odpovídají popisu přepojení.

Relativní velikost zásahu je malá: `4084 / 1264848 × 100 = 0,322884647… %`. Číslo **0,323 %** je správné. Hodnota **0,392 %** vzniká z rozdílu 4 953 vůči dřívějšímu DAG; není to čistá měřená kumulativní redukce, protože 869 deklarací mezi tímto základem a Stage 1 mísí řez a rozdíl klasifikátoru. Text už tuto hranici přiznává.

Zbývající nepřesnost není v počtech, nýbrž v souhrnném slově „elimination“ a v jedné delta buňce; viz R3b-m1.

## 4. C3: post-Stage-3 closure autopsy

Podklad `receipts/structural/next_live_cuts_closures.json` souhlasí s aktuálním §5.4, s výhradou, že jde o původní model vůči `S895`, nikoli nový zaznamenaný živý Stage-3 běh.

| Řez | Realistic marginal, úbytek | Užší graph-sim marginal, úbytek |
|---|---:|---:|
| `stick` | 231 | 220 |
| `litloc` | 9 | 9 |
| `litaut` | 5 | 5 |
| `unused33` | 41 | 35 |
| `fsch` | 23 | 17 |
| Součet všech pěti | **309** | — |
| Zbývající čtyři bez `stick` | **78** | — |

Požadované identity vycházejí přesně:

\[
231+9+5+41+23=309,\qquad 9+5+41+23=78,
\]

\[
4\,060=3\,751+309,\qquad 23=19+4.
\]

Souhlasí také `1 264 848 − 4 060 = 1 260 788` přeživších deklarací. Všechna příslušná pole nově dosažitelných deklarací mají nulu. R3-M3 je tím věcně uzavřen: pět dalších řezů si již nepřipisuje efekt celého základu.

Kontrola closures potvrzuje 400 modulů u společného literature řezu, 17 308 DAG-capped versus až 20 877 uncapped per-root u `unused33` a 3 146 versus až 6 458 u `fsch`. Šest uvedených `unused33` overlay kompilací má exit 0; obě uvedené `fsch` kompilace také. `TopMainZj` má zaznamenáno `exit: 1`, `errors: 1` a 157 602 importů. **Příčina selhání není v receipt**; nynější připsání domnělého Windows limitu nepřiloženému producentovu logu je správné.

Erratum bod 10 výslovně vysvětluje, že historické klíče `live_baseline` a `*_on_live_baseline` označují pre-run DAG projekci `S895`. Nejde o synonymum pozdějšího živého buildu s 897 archivními moduly. Osm odkazovaných closure seznamů není přiloženo, což je přiznáno.

**C3 sign-off uděluji pro aritmetiku, interpretaci podkladů a deklarovanou strukturální simulaci.** Nelze sečíst reportovaných −309 s měřenými −4 084 a výsledek vydávat za novou live kompresi; jde o různé srovnávací základy a různé metodiky.

## 5. C2: Mathlib extraction modularity scan

### Refinement R1/R2

Počty vzorů lazy uzlů dávají přesně 15 876. R1 přeřazuje 8 249 uzlů se 23 445 raw hranami; R2 odstraňuje 96 cizích sink artefaktů a 229 hran. Základní aritmetika je správná:

\[
1\,264\,848-96=1\,264\,752,
\]

\[
14\,075\,546-229=14\,075\,317.
\]

Všech **14 zero-external-archive-dependency záznamů** nyní skutečně obsahuje celočíselné `sorry = 0` a `axiom = 0`; nejde o `null`, řetězec nebo JSON boolean. U všech jsou zaznamenány nalezené zdroje a nulový počet chybějících souborů. Hironaka má navíc explicitní `source_audit` s `files_found = 499`, `files_missing = 0` a nulovými auditními tokeny. **R3-M2 je uzavřen na úrovni dodané evidence.**

To neznamená, že jsem fyzicky prohledal nepřiložených 499 zdrojových souborů. Nemám je. Vlastním výsledkem je kontrola struktury záznamů, jejich datových typů, vnitřní konzistence a souladu s rukopisem; samotné hodnoty zdrojového scanu zůstávají reportovaným měřením producenta.

### Čtrnáct podgrafů a Hironaka

„14“ není počet disjunktních modulárních komponent. Podgraf `NoetherianQuotientCalc` s 525 deklaracemi je obsažen v `QuotientShiftIrreducible` s 573 deklaracemi. Součet velikostí všech čtrnácti je 5 868; odečtení vnořených 525 dává **13 nevnořených podgrafů s 5 343 deklaracemi**. Dvě položky jsou jednotlivé moduly. Text to nyní popisuje správně.

Hironakův zvýrazněný kandidát má podle JSON přesně **10 308 deklarací, 499 modulů, jednu přímou vnější archivní deklaraci a tranzitivní closure o čtyřech deklaracích**. Velikost příslušného externího modulu je uvedena jako **806 B**. Podíl

\[
10\,308/10\,312=0{,}9996121024\ldots
\]

odpovídá uvedenému zaokrouhlení. Ani 806 B jsem neměřil na samostatně dodaném souboru; ověřil jsem shodu jeho reportované hodnoty ve zdrojích posudku.

### Import cross-check a hranice významu

Je přiloženo 19 refined řádků, z toho **17 uncapped**. Jejich skutečný součet `not_covered` je **0**. Počáteční hodnota **7** pro raw graf je ale přiložena pouze jako souhrnné pole; původní raw řádky chybějí. Přesná formulace výsledku tedy zní: přechod **7 → 0 je reportován**, pravou stranu lze navíc nezávisle přepočítat z řádkových podkladů.

Importově bylo kontrolováno jen **10 ze 14** zero-dep kandidátů a **9 z těchto 10** stále obsahuje **1–17 vnějších archivních importů**. Kontrolované kandidáty zároveň importují celé Mathlib. Nulová vnější závislost v grafu deklarací tedy není nulová závislost importních hlaviček.

DAG nezachycuje kompletní stav elaborátoru: notace, makra, syntaktická rozšíření, atributy `simp`/`instance`, otevřené scopes a podobné mechanismy. Část literárních modulů obsahuje výroky nebo hypotézy namísto plných důkazů klasických vět. Aktuální §5.5 tyto výhrady formuluje dostatečně přesně.

**C2 sign-off uděluji pro reportovanou modulární analýzu.** Výsledek není garancí samostatné Lake kompilace ani připravenosti k přijetí do Mathlib. Scanner, jeho vstupní DAG, úplné reporty a extrahované source tree chybějí; není doložen nový samostatný build vybraných komponent.

## 6. Kontrola uzavření všech bodů R3a

Číslování odpovídá `reviews/R3a_Claude_Fable_R3_Audit.md`. „Uzavřen“ znamená vyřešení původního publikačního rozporu; neznamená automaticky provedení silnějšího experimentu, který nynější text sám neprohlašuje.

| Bod | Stav | Zjištění v nynějším buildu |
|---|---|---|
| **R3-M1** | **Uzavřen** | Hexagon AI Disclosure uvádí 42 receipts, Stage 1–3, všechny tři nové Claude komponenty, Codex kontrolu a R3a/R3b kontext. |
| **R3-M2** | **Uzavřen** | Všech 14 zdrojových auditů má integer nuly; Hironaka má explicitní 499souborový `source_audit`. |
| **R3-M3** | **Uzavřen** | §5.4 rozlišuje 309 nových, 78 zbývajících, 4060 včetně 3751 a 23 = 19 + 4. |
| **R3-M4** | **Uzavřen** | Definována project layer, uvedeny chybějící komponenty a nemožnost reprodukce z balíku i balíku + veřejného upstreamu. Zbývá plošná věta README, vedená níže jako menší redakční nesoulad. |
| **R3-m1** | **Uzavřen** | Rozlišeno 495 převzatých P/F objektů a 402 nových cm kompilací; chybějící receipt dřívějšího P/F běhu přiznán. |
| **R3-m2** | **Uzavřen** | Stage-3 buňka je `897 (0 new)`, caption rozlišuje audity, run receipts a producentův log. Jiný zbytek delta-landmark buňky je zahrnut do R3b-m1. |
| **R3-m3** | **Uzavřen** | Dva významy velikosti 402 a základ S895 odděleny, bridge názvy připsány producentovu logu. |
| **R3-m4** | **Částečně uzavřen** | Detailní odstavec přiznává neměřený předchozí stav šesti jmen; souhrnná „elimination of 27“ přesto zůstala. Viz R3b-m1. |
| **R3-m5** | **Uzavřen** | Nezaznamenané podrobnosti označeny, realistic versus graph-sim rozlišeno, znaménka opravena, capped/uncapped rozdíly a nerozložitelných 869 deklarací vysvětleny. |
| **R3-m6** | **Uzavřen** | Vnoření, 13/5343, dvě single-module položky, 10/14 importových kontrol a nedodané generátory výslovně popsány. |
| **R3-m7** | **Uzavřen** | Nový bod 10 errata vysvětluje historické klíče baseline a osm nepřiložených seznamů. |
| **R3-m8** | **Uzavřen** | Bod 9 opravuje oba komentáře, dva restatované spotřebitele a třetí call-site v nedodaném `PrincipalDirect`. |
| **R3-m9** | **Uzavřen** | Přesně rozlišeno 21/32 dostupných source hashů a sedm support modulů pinovaných pouze současným manifestem. |
| **R3-m10** | **Uzavřen** | Abstrakt a souhrny uvádějí `arch+proj` a 897 recompiled archive modules. |
| **R3-m11** | **Uzavřen** | Notace P+F+cm+Hironaka+Stickelberger je sjednocena. |
| **R3-m12** | **Částečně uzavřen** | Chronologie a R3a jsou doplněny, ale samostatná AI disclosure ještě postrádá `unarchived` u Codex Stage-2/3 kontroly. Viz R3b-m3. |
| **R3-m13** | **Uzavřen** | Erratum bod 8 deklaruje zachování historických absolutních cest v receipts. Nejde o přenositelné cesty pro reprodukci. |
| **R3-m14** | **Uzavřen** | Popsány samostatné squash snapshoty a absence samostatného veřejného Git mirroru; čtenář má ověřovat manifest vůči ZIPu. |

Výsledek: **4/4 Major uzavřeny; 12/14 Minor uzavřeno; 2/14 Minor částečně uzavřeny.** Formulace „všech 14 Minor je úplně uzavřeno“ zatím není přesná.

## 7. Regrese, metadata a publikační podklady

### 7.1 Co skutečně dokládá porovnání s dřívějším ZIPem

Dohledal jsem další soubor pojmenovaný `zenodo_release_v1.0.0.zip`. Jeho SHA-256 je **`9b3702ce0afd5cfce29672105425ac0ca06f50dc0d460ff26ca9b7d5322660d9`**, má 1 039 159 B a **96 souborů**. Plný hash i velikost souhlasí s artefaktem identifikovaným v archivovaném posudku R2c. Je to tedy právě **kandidát posuzovaný v R2c**.

R3a naproti tomu uvádí pozdější baseline s prefixem **`df619f16…` a 97 soubory**. Tyto dvě sady nelze zaměnit jen kvůli shodnému názvu. Skutečný pozdější publikovaný ZIP se mi nepodařilo získat; ani veřejné DOI/Zenodo stránky nešlo tímto přístupem načíst. To není důkaz jejich neexistence.

U dostupného R2c kandidátu prošlo 95/95 hashů a kontrola CRC. Diff proti dnešku ukázal **85 identických, 11 změněných, 11 nových a 0 odstraněných souborů**:

- **Všech 30 původních Lean zdrojů je bitově identických.** Přibyly pouze tři Stage-2/3 soubory.
- **Všech 36 původních receipts je bitově identických.** Přibylo šest nových záznamů.
- Šest z osmi nástrojů je identických. Dva Python runnery se liší jen opravami absolutních cest pomocí `Path.resolve()`, odpovídajícími R2c.
- §§2–4 proti tomuto dřívějšímu kandidátu **nejsou** bitově identické. Obsahují přesně dvě vysvětlující opravy: rozsah Kaczorowski–Pintz I/II a zpřesnění Gaussovského half-width / silnějšího little-o režimu. Jde o opravy požadované v R2c; původní Lean důkazy se nezměnily.

Přesný regresní závěr proto je: **nenalezena regrese vůči prokazatelnému R2c kandidátu v tomto rozsahu; úplná bajtová identita vůči odlišnému finálnímu publikovanému v1.0.0 nebyla nezávisle ověřena.** Historické tvrzení R3a o 89 identických souborech a jeho tehdejším baseline nevydávám za vlastní měření současného buildu.

### 7.2 Hexagon abstrakt a AI disclosure

Abstrakt v metadatovém formuláři má **1 910 Unicode znaků a 1 913 UTF-8 bajtů**. Požadavek `< 1 920` znaků je splněn. Při striktní nerovnosti zbývá prostor pro nejvýše devět dalších znaků. Starý údaj 1 904 patří předchozímu R3a buildu.

Abstrakt odpovídá současnému rukopisu v matematické notaci, počtech i rozsahu tvrzení. AI Disclosure uvádí 42 JSON receipts a nové role: Gemini Stage 1–3 běhy; Codex nearchivovanou consistency kontrolu; Claude bypass, C3 a C2; předchozí OpenAI recenze a R3a s COI. Tvrzení o původu práce beru jako autorské disclosure; z receipts nelze forenzně dokázat autorství každé věty.

### 7.3 Ostatní metadata a reprodukce

`.zenodo.json` a `CITATION.cff` uvádějí verzi 1.1.0. Použití concept DOI před přidělením konkrétního DOI nové verze je výslovně vysvětleno, nejde o skryté vydávání starého version DOI za nové. Následné doplnění skutečného version DOI zlepší přesnost citací.

Jediný nezávislý verzační zbytek je `lakefile.toml:2`, kde zůstalo 1.0.0. Hodnota 1.2.0 v `lake-manifest.json` je naopak verze formátu manifestu a není předmětem opravy.

Archivační counts 107/106 a sedm dosavadních recenzí platí pro **nyní auditované bajty**. Pokud autor přidá tento R3b posudek přímo do releasu jako jeden další soubor, bude mít nový balík 108 souborů a manifest 107 položek; počet review zpráv vzroste na osm. Každá taková úprava vyžaduje nový přepočet skutečného obsahu, nikoli mechanické ponechání starých čísel.

## 8. Čtyři zbývající Minor nálezy a přesné opravy

### R3b-m1 — konečná absence 27 jmen není měřená eliminace všech 27

**Místo:** `paper/main.tex:1288` a `:1295`; tabulka 5 a navazující odstavec, PDF s. 26. Zbytek R3-m4.

V prvním živém auditu již chyběla tři z původních 21 jmen. Pozorovaná změna počtu nepřítomných v téže sadě je proto `21 − 3 = 18`. Šest dalších jmen bylo zařazeno do kontroly až ve Stage 3. U `stickBound` a `StickBound` není v balíku ani pozitivní předchozí kontrola.

Poslední buňku řádku Δ Stage 1 → 3 změnit z `21/21 + 6/6` na například **`+18 of original 21; 6 newly audited`**. Souhrnnou větu přeformulovat tak, aby tvrdila **`absence of 27 named landmarks in the final live cone, with both top roots re-checked by the kernel`**. Tyto dva projevy počítám jako jeden Minor, protože mají stejnou příčinu.

### R3b-m2 — README označuje celou sadu za samostatnou

**Místo:** `README.md:13`, formulace `complete self-contained Lean ... formalizations` následovaná počtem 33 souborů.

Čtenář může větu vztáhnout i na archive-linked část, která vyžaduje nedodanou project layer. Pozdější caveaty jsou správné, ale úvodní plošná charakteristika jim odporuje.

Doporučená úplná náhrada úvodní části věty: **`This repository archives all 33 staged Lean source files, including the archive-free suite and archive-linked sources with explicitly documented external prerequisites.`** Následující inventář manifestů, nástrojů a receipts může zůstat. Oprava nemění žádný důkaz.

### R3b-m3 — nesjednocené označení nearchivovaného auditu

**Místo:** `AI_DISCLOSURE_AND_PROVENANCE.md:20`, Codex role. Zbytek R3-m12.

Manuskript i Hexagon formulář správně označují producentovu Codex consistency kontrolu Stage 2–3 jako nearchivovanou. Samostatný provenance soubor ještě tento kvalifikátor nemá.

Doplnit **`unarchived producer-side consistency auditing of the Stage 2–3 live-cut receipts and runners`**. Nepřiložený audit se tím nebude jevit jako další dostupný report. Za nový nález nepočítám, že R3b v předloženém balíku ještě není — před dokončením tohoto kola ani nemohl být.

### R3b-m4 — stará verze Lake package

**Místo:** `lakefile.toml:2`.

Změnit package version z **`1.0.0` na `1.1.0`** a přepočítat manifest. Mathlib revision, Lean toolchain a Lean options neměnit. **Neměnit `lake-manifest.json` schema version 1.2.0.** Jde o metadatovou synchronizaci, nikoli o změnu matematické formalizace.

Všechny čtyři opravy jsou lokální a nevyžadují měnit tři nově auditované Lean zdroje. Kvůli dokumentačním opravám není důvod porušovat jejich source SHA kontinuitu. Po sestavení finálního balíku ověřit nové hashe, nový PDF/TeX soulad a znovu přeměřit abstrakt, pokud se ho úpravy dotknou.

## 9. Publikační rozhodnutí a jeho praktické meze

### Zenodo

Po uvedených opravách doporučuji **New version** existujícího záznamu, podle zadání pod concept DOI `10.5281/zenodo.24555198`. Oficiální dokumentace Zenodo potvrzuje, že aktualizace souborů má vlastní novou verzi, metadata, soubory a persistentní identifikátor, přičemž verze zůstávají propojeny. Vytváření nesouvisejícího nového depozitu by nedodrželo požadovanou publikační linii. [Z1]

Přesnou identitu dnešního veřejného depozitu `10.5281/zenodo.24555199` jsem síťově nepotvrdil; přímé načtení selhalo. Pro kontrolu verzí proto používám výše uvedené konkrétní hashe a výslovně rozlišený R2c kandidát.

### Hexagon

Po opravách doporučuji podání TeX rukopisu s aktualizovanými metadaty a odkazem na přesně identifikovaný formální artefakt. Veřejná pravidla Hexagon požadují TeX zdroje; Lean formalizace se nepřikládají jako kód do vlastní submission. Platforma provádí screening a moderaci, **nikoli peer review**, a přijetí není potvrzením správnosti, kvality nebo novosti práce. [H1]

Vstupní formulář tyto skutečnosti neobchází: přiznává AI původ a absenci lidské recenze. Živý upload jsem neprováděl a nemohu potvrdit jeho konkrétní validační výsledek. Vnějšímu `hexagon_source.zip` uvedenému v průvodci nebyly dodány samostatné bajty; podkladový `paper/main.tex` v release přiložen je.

### Vědecká hodnota nové verze

Nejpřesvědčivější nový výsledek je **konkrétní odstranění nepotřebné větve v principal-character specializaci**, s explicitním degree-one argumentem a návazností na skutečné konzumenty. Je to rozumné lokální zjednodušení formální architektury. Nevypovídá o nepotřebnosti Stickelbergerových metod pro všechny charaktery.

C2 přináší užitečný a nyní přesně kvalifikovaný seznam kandidátů na extrakci. C3 odděluje provedené živé zásahy od otevřených grafových simulací. Jejich hodnotou je auditovatelnost a konkrétní orientace pro další práci. Samy o sobě nejsou novým důkazem klasických vět ani hotovým příspěvkem do Mathlib.

Chce-li autor další výrazný posun kvality evidence, nejpřínosnější je dodat projektovou vrstvu a patche, manifest `.olean` objektů, přesný producentův frontend, audit před řezem a po něm se stejným seznamem všech 27 jmen a alespoň jeden samostatný build extrahovaného kandidáta. To jsou další výzkumné a reprodukční cíle; současné podání je díky poctivému označení **reported** nemusí předstírat jako dokončené.

**Konečný sign-off:** tři nové komponenty schvaluji jako staticky přezkoumaný principal-character bypass s konzistentními receipts a jako správně popsané reportované strukturální analýzy C2/C3. Pro nynější bajty zůstává verdikt **ACCEPT WITH MINOR REVISIONS, 0 E / 0 M / 4 m**. Po odstranění čtyř konkrétních redakčních a metadatových zbytků nevidím v kontrolovaném rozsahu důvod blokovat zveřejnění.

## Zdroje a kontrolní podklady

Primární materiál: tři vstupy s plnými SHA-256 v §2; soubory `paper/main.tex`, `lean/archive_linked/live_cuts/`, všechny receipts, README, erratum, provenance a metadata z téhož ZIPu. Historický R3a se používal jako checklist, nikoli jako náhrada vlastního ověření. Doplňkový R2c baseline je jednoznačně identifikován v §7.

- **[Z1]** Zenodo, [Manage versions](https://help.zenodo.org/docs/deposit/manage-versions/), načteno 26. 11. 2026.
- **[H1]** Hexagon, [About — Depositing a work, submission and moderation](https://hexagonmath.org/about), načteno 26. 11. 2026.

Samostatný doprovodný auditní balíček obsahuje úplné kontrolní programy, jejich JSON výsledky a logy, podrobný regresní diff i dílčí zprávy. Neobsahuje ani nepředstírá nově vygenerované Lean proof certifikáty.
