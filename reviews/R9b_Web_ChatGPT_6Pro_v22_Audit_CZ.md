Přemýšlel po dobu 18m 58s
Verdikt: MAJOR REVISION
Pro tento konkrétní kandidát v2.2.0 nemohu vydat ACCEPT ani finální publikační sign-off. Zjistil jsem 0 Blocking, 2 Major a 6 skupin povinných Minor oprav. Níže je jejich přesný seznam.
Integrita dodaného archivu prošla. Hlavní inventární čísla nových Lean modulů i vzájemné vazby nových checker receiptů souhlasí. Zásadní nálezy se týkají deklarovaného rozsahu automatického retrospektivního auditu a nedostatečně doložené identity 89 extrahovaných sestavení.
Audit se vztahuje k dodanému archivu v2.2.0, rukopisu PDF a zdroji paper/main.tex. Čísla řádků níže označují soubory v tomto přesném archivu; čísla stran označují tištěné stránky PDF.

1. Integrita balíku: ověřeno
Identita tří dodaných souborů
Soubor	Výsledek SHA-256
zenodo_release_v2.2.0.zip	8241735fcbbe70b7244b7b12de9b22d66446a5828df60267099a52a2cde75cc9 — souhlasí
Dodané PDF, lokálně pojmenované main(3).pdf	719dd5dc421bfefaabbbd5279c1df845ce5ab288428ec36189df3a0483cf1f7d — souhlasí
Dodané main.tex	abc4b8c8e5c255bcf41c2de02a939809575557c2e46b41173738b29d85c71a66
Externě přiložené PDF i TEX jsou bajtově totožné s paper/main.pdf a paper/main.tex uvnitř ZIPu.
Kontrola	Výsledek
Soubory v ZIPu	257
Duplicitní názvy položek	0
Chyby CRC archivu	0
Hlavní SHA256SUMS.txt	256/256 shod
Pokrytí manifestem	Všechny soubory kromě samotného manifestu
Vnitřní linuxový handover 01_default_replay/SHA256SUMS.txt	33/33 shod
Striktní JSON, včetně kontroly duplicitních klíčů a nepřípustných konstant	78/78
Lean soubory pod lean/	72
Jejich celkový počet řádků	22 667
Statický scan všech 72 souborů mimo komentáře a řetězce	0 nalezených zakázaných důkazových zkratek či vlastních axiomových deklarací
main.tex: ne-ASCII bajty / CR / ??	0 / 0 / 0
LaTeX štítky	55, bez duplicit a nevyřešených odkazů
Bibliografické položky	29, bez nevyřešených citačních klíčů
PDF	46 stran, bez nalezených ??
Po skončení testování jsem hlavní manifest zkontroloval znovu: rozbalený kandidát stále obsahoval přesně 257 souborů a 256 platných manifestových shod. Testovací výstupy tedy nezměnily kontrolovaný release.
V textových kontrolách jsem nenašel nezakryté soukromé domovské cesty, osobní uživatelská jména ani IP adresy. Zachované generické označení (dev01), zveřejněné autorské údaje a výslovně popsané neosobní cesty na disku D: nepovažuji za nově nalezený únik soukromí.

2. Major Issues
R22-M1 — Retrospektivní certifikační nástroj neprovádí část kontrol, které mu rukopis výslovně připisuje
Místa:
§3.4, paper/main.tex, ř. 414 a 440.
tools/audit_60_clusters_vs_condensed.py, ř. 4–7, 36–39, 427–491.
receipts/v2_2_upgrades/cluster_60_vs_condensed_cert.json, zejména dead16_summary, dead16_details a target_condensed_commit.
Rukopis na ř. 414 deklaruje automatické kontroly přítomnosti souborů a identifikátorů pro:
všech 60 klastrů;
všech 16 mrtvých listů;
všech 27 sledovaných landmarků.
Stejný rozsah slibuje úvodní docstring skriptu. Skutečná implementace jej nepokrývá:
Smyčka na ř. 427–452 skutečně provádí regexové kontroly 60 klastrů.
DEAD16_CONCEPTS na ř. 456–473 je ručně zadaná mapa. Následující smyčka ověřuje příslušnost jména do původního seznamu a existenci citovaného souboru, je-li nějaký uveden.
U pěti položek ELIMINATED_CONCEPT je soubor None. Žádný test jejich nulového výskytu se neprovede.
Kontrolní seznam, smyčka i výsledková pole pro 27 landmarků zcela chybějí.
Provedený negativní test
Pracoval jsem se skutečným checkoutem:
72fead102f663d5c7a407964a13dc0cf9d977207
Nad nezměněnými zdroji dodaný skript prošel a reprodukoval 803/794 souborů, 15/21/24 klastrů a rozdělení 11/5.
Potom jsem zkopíroval celý skutečný strom grh/ a do jeho src/Main.lean přidal deklarace s přesnými jmény:
UpperTheory.Lit.linnik;
UpperTheory.V.ThmBc.
Počty zdrojových souborů zůstaly 803/794. Výsledek přesného dodaného skriptu:
Vlastnost	Pozorovaný výsledek
Návratový kód	0
Linnik	Nadále ELIMINATED_CONCEPT
Vložený landmark UpperTheory.V.ThmBc	Nezaznamenán
Rozdíl výstupního JSON proti nezměněnému upstreamu	Žádný; bajtově totožný soubor
Oba běhy vydaly SHA-256:
e12e88a4fe428bf8a3ac1c65f1dd9c5923e79c118b28e847cf70bf9d74984fc2
To je přímé funkční prokázání mezery v deklarovaném pokrytí.
Skript navíc přijímá neexistující --compact-root jako prázdný korpus. Pole target_condensed_commit na ř. 481 je konstantní deklarace cílového pinu; není výsledkem ověření revize nebo obsahu skutečných vstupů.
Důležitá hranice nálezu: vlastním odděleným skanem nezměněného připnutého upstreamu jsem nulový výskyt všech 27 plných identifikátorů a pěti explicitních konceptových vzorů potvrdil. Nález tedy neprokazuje nepravdivost samotné absence v tomto upstreamu. Prokazuje nesoulad mezi tím, co má přiložený automatický certifikát dokládat, a tím, co skutečně kontroluje.
Povinná oprava:
Implementovat a zaznamenat chybějící kontroly, včetně použitých vzorů a výsledků pro oba korpusy.
Přidat negativní regresní testy, které vložená jména skutečně zachytí.
Ověřit existenci a úplnost obou vstupních stromů a zaznamenat jejich ověřitelnou revizní nebo obsahovou identitu.
Přijatelnou alternativou je přesně zúžit tvrzení o současném skriptu a zbývající kontroly doložit samostatným přiloženým reprodukovatelným nástrojem.
Ruční sémantické rozdělení 60 klastrů do kategorií zde neoznačuji za chybu: rukopis je správně odděluje jako Tier (C).

R22-M2 — Nový výsledek „89/89 standalone builds“ nemá dostatečně identifikované vstupy a reprodukční postup
Místa:
Abstrakt, paper/main.tex, ř. 55.
§1.1, ř. 79.
§4, ř. 491; dále §7.4 a tabulka 11.
README.md, ř. 23.
AI_DISCLOSURE_AND_PROVENANCE.md, ř. 45.
Přiložený receipt obsahuje čtyři agregované bloky:
Skupina	compiled_ok	leanchecker_ok
SaturationByPowers	1	1
FunctionField	12	12
RoS_Foundations	20	5
TateCohomology	56	5
Součet	89	23
Aritmetika je správná. Problém spočívá v tom, že balík neumožňuje určit a rekonstruovat přesné vstupy tohoto nového experimentu.
Chybí:
manifest všech 89 konkrétních sestavovaných modulů a jejich zdrojových hashů;
patche nebo deterministický postup deklarovaného čištění importních hlaviček;
přenosný extrakční a sestavovací nástroj;
přesné příkazy a importní prostředí, které dovolují ověřit izolaci od původního archivu;
jednotlivé výsledky sestavení;
úplná identifikace všech 23 modulů kontrolovaných leancheckerem.
MATHLIB_PR_MASTER_ROADMAP.md, ř. 12, uvádí Lean a Mathlib pin a další části dokumentu uvádějí pracovní adresáře. To však neurčuje upravené vstupy ani reprodukční postup. Přiložený mathlib_extraction_scanner.py analyzuje DAG; sestavení těchto 89 souborů neprovádí.
Rukopis přitom používá formulaci, že nový běh potvrzuje živou standalone sestavitelnost proti čistému připnutému Mathlibu, a uvádí ji mezi hlavními výsledky i v abstraktu.
Závěr není, že sestavení neproběhlo. Závěr je, že příjemce vydání nemůže z přiložené evidence ověřit, které přesné upravené soubory představují výsledek 89/89 a jak byla testována jejich nezávislost na archive imports. U takto vyzdviženého nového empirického výsledku je to zásadní reprodukční mezera.
Povinná oprava: doplnit přesnou identitu vstupů, rekonstrukční změny, sestavovací příkazy a jednotlivé výsledky. Není nutné přibalovat celý upstream; postačí úplná deterministická rekonstrukce proti pinu.
Alternativně je nutné tvrzení ve všech aktivních dokumentech výslovně omezit na agregátní autorský záznam, jehož přenosná reprodukce a jednotlivé vstupy nejsou přibaleny.

3. Minor Issues — šest skupin povinných oprav
R22-m1 — Bajtová reprodukovatelnost nových generovaných artefaktů závisí na platformě
Místa:
paper/main.tex, ř. 931, tabulka 11, ř. 958.
receipts/v2_2_upgrades/README.md, ř. 9 a 15.
audit_60_clusters_vs_condensed.py, ř. 36–37, 448, 491.
blueprint_psi1/gen_blueprint.py, ř. 130, 157, 167.
Skutečné Linuxové spuštění dodaného audit_60 nad správným upstreamem reprodukuje počty a klasifikace, ale nereprodukuje archivovaný soubor bajtově.
Vedle CRLF/LF se mění jedna obsahová položka:
clusters[39].grh_grep_sample[4]
pro T3_05_GlobalArtinReciprocityAndRayClass:
archiv: Lib/ClassField/Global/Chebotarev.lean;
Linux: Lib/ClassField/Global/CMSplittingCharacters.lean.
Příčinou je platformně závislé řazení objektů Path, po němž skript vybírá prvních pět hitů.
Také skutečné spuštění gen_blueprint.py vytvořilo všechny tři výstupy obsahově shodně po normalizaci konců řádků, ale s jinými bajty:
Artefakt	Archivovaný SHA prefix	Linuxový SHA prefix
blueprint_psi1.tex	9d87446694c5dee1	7c39ba7acd415ad9
blueprint_psi1.dot	7e3734ca2f8fe432	65a6acf61c32a372
blueprint_summary.json	d3f5179f18caa043	672de871353a5176
Tím není vyvrácena autorská bajtová reprodukce na Windows. Publikované reprodukční příkazy však potřebují jednoznačnou výstupní politiku.
Oprava: stabilní řazení relativních textových cest a kanonické konce řádků s přegenerováním výstupů a hashů; alternativně výslovně omezit tvrzení o bajtové identitě na konkrétní platformu a definovat porovnání na ostatních systémech.

R22-m2 — „Across all receipts/, 25/32 source_sha256“ je nesprávně vymezený starý součet
Místo: §3.3, paper/main.tex, ř. 395, PDF str. 14.
V aktuálním balíku se v JSON receiptech nachází:
148 výskytů klíče source_sha256;
141 přímo odpovídá některému přibalenému souboru;
7 označuje externí rekonstruované Stage-1 archive sources.
Jde o 46 unikátních digestů, z nichž 39 je přímo přítomných v balíku.
Původní hodnota 25/32 stále platí pro historickou podmnožinu baseline receiptů v archive_linked, five_kernel a checker_diagnostics, s vyloučením replay receiptů a sedmi nových upgrade receiptů. Neplatí pro „all receipts/“.
Oprava: explicitně pojmenovat historickou podmnožinu, nebo přepočítat tvrzení pro celý současný obsah. Nejde o nalezený chybný SHA; chybný je rozsah kvantifikace.

R22-m3 — Čtyři přesné počty upstream řádků nesouhlasí s připnutými zdroji
Místa:
paper/main.tex, ř. 114.
tools/grh_compact_bridge/PostRHUnconditionalCompact.lean, ř. 16, opakuje chybný compact code count.
Přepočet skutečného čistého checkoutu 72fead10 dává:
Edice	Raw lines	Nonblank lines	Non-comment code lines
grh/src	477 124	432 527	299 902
grh-compact/src	112 827	95 030	76 149
Rukopis uvádí nonblank/code hodnoty 432 547 / 299 919 a 95 050 / 76 168.
Raw counts souhlasí. Nonblank hodnoty byly ověřeny několika způsoby čtení souborů. Počty po odstranění komentářů shodně reprodukoval vlastní lexer vnořených komentářů a nezávislý Pygments Lean4Lexer, včetně odstranění dokumentačních komentářů, bez lexer errors.
Oprava: přepočítat a sjednotit čtyři hodnoty; ideálně uvést reprodukovatelnou definici počítání. Přibližné uváděné kompresní poměry se tím podstatně nemění.

R22-m4 — Doprovodný Lib audit zaměňuje kvalitativní Chebotarevův výsledek za hustotní větu
Místo: receipts/v2_2_upgrades/LSERNAU_LIB_USABILITY_AUDIT.md, ř. 77.
Dokument uvádí mezi dostupnými výsledky „Chebotarev density“. Skutečný připnutý soubor:
grh/src/Lib/ClassField/Global/Chebotarev.lean, ř. 6, 17, 25,
výslovně poskytuje kvalitativní existenci Frobeniů bez hodnoty hustoty.
Hlavní rukopis toto na ř. 415 rozlišuje správně. Doprovodný dokument mu odporuje.
Oprava: změnit formulaci na kvalitativní Frobeniovu existenci a výslovně neclaimovat hustotní závěr.

R22-m5 — Nový neabelovský blueprint obsahuje 11 nefunkčních interních odkazů
Soubor: receipts/v2_2_upgrades/NONABELIAN_S3_HECKE_BLUEPRINT.md.
Řádky	Nefunkční cíl
7, 160	T6_REPORT.md — není přibalen
38	T6_ARCHIVE_MAP.json — není přibalen
153	DIARY_RESEARCH.md — není přibalen
164	T6_LEAN_RECEIPT.json — není přibalen
34	T6Coefficients.lean — nesprávná relativní cesta
110, dva odkazy	T6Growth.lean, T6Rankin.lean — nesprávné relativní cesty
149	PostRHNonAbelianFrontier.lean — nesprávná relativní cesta
151	verify_f23_and_delta.py — nesprávná relativní cesta
106	sanitizovaná lokální cesta <WORKSTATION_HOME>/… místo odkazu na přibalený zdroj
Část odkazů má čtenáři zpřístupnit právě compiler evidence, úplný census nebo přesný replay. Proto jde o funkční vadu doprovodného výzkumného artefaktu.
Oprava: existující soubory odkazovat správnými relativními cestami. Chybějící artefakty buď přibalit, nahradit odpovídajícími existujícími receipty, nebo je výslovně označit za nepřibalené pracovní podklady.

R22-m6 — Nepřesné komentáře a hlavičky nových zdrojů
Tato skupina obsahuje čtyři konkrétní opravy:
a) Neexistující namespace Main.
lean/upgrades/PostRHAbelianClosure.lean, ř. 23, 27, 30, 81, 88, 96, 304, používá v provenance komentářích jména jako Main.riemannHypothesis a Main.LFunction_ne_zero_of_half_lt_re.
Na připnutém upstreamu jsou tyto deklarace v kořenovém namespace. Samotná nová bridge šablona to na ř. 31–32 již správně vysvětluje a její vykonávané výrazy používají _root_. GitHub
b) Popis unconditional_master_closure slibuje širší závěr než skutečný typ
tools/grh_compact_bridge/PostRHUnconditionalCompact.lean, ř. 56–60, slibuje osmiprvkovou prime-counting suite, konečné Dirichletovy produkty, šest konkrétních polí a S₃ obstruction.
Tělo však pouze použije PostRHAbelianClosure.alpogeGRH_master_closure. Jeho skutečný typ na ř. 295–299 příslušného modulu obsahuje jen:
$$\mathrm{RH}\ \land\ \mathrm{AlpogeDirichletLZerosOnLine}\ \land\ \mathrm{AlpogePrimitiveDirichletLZerosOnLine}.$$
Širší výsledky jsou dostupné jako jiné věty; tento konkrétní závěr je nevrací. Zároveň je na ř. 7 zastaralé označení „35-line“, zatímco šablona má 62 řádků.
c) Obrácená orientace třícyklu
PostRHAbelianClosure.lean, ř. 491, popisuje cyklus 0→1→2→0. Definice na ř. 492, s3Swap12 * s3Swap01, má při použité kompozici obrazy [2, 0, 1], tedy cyklus:
$$0\to2\to1\to0.$$
Opravit komentář. Následující algebraické důkazy odpovídají skutečné definici.
d) Zastaralé označení verze v nových souborech
tools/audit_60_clusters_vs_condensed.py, ř. 2, stále označuje audit jako Paper 2 v2.1.0.
Bridge šablona, ř. 5, odkazuje na Paper 2 release v2.1.0.
Sjednotit s novým společným vydáním, případně výslovně popsat historický původ.
Tyto vady samy o sobě neprokazují chybu vykonávaných standalone důkazů. Jsou to povinné opravy přesnosti zdrojové dokumentace.

4. Ověřené nové výsledky a matematický rozsah
Inventář sedmi upgrade modulů souhlasí
Modul	Řádky	Exportované cíle
SubPolySuperoscSeries	1 673	17
PostRHAbelianClosure	739	28
T6Growth	40	1
T6Coefficients	215	18
T6LocalEuler	89	6
T6Rankin	155	12
PostRHNonAbelianFrontier	209	19
Celkem	3 120	101
Souhlasí i celkové údaje 21 primárních modulů / 248 primárních cílů, 31 standalone modulů a 252 cílů včetně čtyř diagnostických. Pětimodulový T6 součet je správně 708 řádků / 56 cílů.
Proposition 6.5: nenašel jsem nesoulad mezi novým formálním statementem a tvrzením rukopisu
Porovnal jsem §6.2, paper/main.tex, ř. 788–806, se závěrečnou větou v SubPolySuperoscSeries.lean, ř. 1619–1658, včetně podpůrných konstrukcí.
Ověřené podstatné body:
Předpoklady skutečně připouštějí libovolné kladné $W=o(U)$; nepřibyla skrytá monotonicita, spojitost ani podmínka $W\to\infty$.
Rozdíl indexování mezi textem a Leanem odpovídá posunu $m=n+1$.
Před záměnou součtu a Laplaceova integrálu je dokládána integrabilita a summabilita příslušných norem.
Konstrukce obsahuje lokálně uniformní odhad ocasu potřebný pro holomorfii.
Nenulovost residuí a absence konečné akumulace pólů mají v argumentu oporu.
Výsledek se týká konstruovaného Laplaceova transformátu; text jej nepovyšuje na takové tvrzení o samotné $\zeta$.
Nenašel jsem zde Blocking ani Major matematickou vadu.
Post-RH abelovské výsledky zachovávají explicitní podmíněnost
AlpogeDirichletGRHEndpoint zůstává skutečnou hypotézou standalone vět. Kontrola source-level endpointů proti oběma kondenzovaným edicím na 72fead10 potvrdila shodu těl tří odpovídajících Dirichletových definic.
To není výsledek křížové kompilace mezi Lean 4.33.1 a 4.35.0. Rukopis tuto hranici v hlavních pasážích zachovává.
T6 nerozmělňuje analytické předpoklady
V T6Rankin.lean, ř. 93–104, jsou v AnalyticInput explicitní požadavky na analytickou realizaci, logaritmickou derivaci, konvergenci, hraniční nenulovost a symetrii nul. Kofinální okna jsou další skutečný předpoklad.
Dále souhlasí:
omezení formální aritmetické identifikace eta/Artin koeficientů na uvedených 12 prvočísel;
samostatná korekce v ramifikovaném prvočísle 23;
váha $2\log 23$;
přesný obstruction $9/32$ pro normalizovaný tensorový trace u $\Delta$;
rozlišení standardní GRH pro $\Delta$ od tensorové/Rankin–Selbergovy úlohy;
argument blueprintu pro všechny moduly $M$, který používá kompozitum a Chebotarevův argument, nikoli pouhé zobecnění dvojice prvočísel 13 a 59.
Nezávislé konečné aritmetické testy ověřily také všech 36 součinů reprezentace S₃, šest různých obrazů, determinanty, charakterové identity a uvedené konečné koeficientové příklady. Tyto testy nejsou vydávány za Lean kompilaci.

5. Skutečně provedené reprodukce a kontrola receiptů
FLINT: úplná nezávislá reprodukce prošla
Přesný dodaný verify_f23_and_delta.py jsem spustil s python-flint 0.9.0 / FLINT 3.6.0.
Výsledek:
exit 0;
1 229 prvočísel;
1 280 prvočíselných mocnin;
shodné splitting counts 193/627/408/1;
přesný konečný certifikát bez nalezených neshod;
bajtově totožný receipt se SHA-256:
04f7f0b6c00e8c631554b2f036baac1a48d119e6b807d43f7d30b67279e2aeb9
Toto je skutečná reprodukce výpočtu, nejen kontrola přiložených čísel. Její rozsah zůstává konečný; nedokládá sama analytickou realizaci ani nekonečnou identifikaci newformu.
Nový reproduce_lean4.py: osm funkčních regresí prošlo
Spustil jsem přesný Python runner v samostatných procesech. Externí Lean/checkery byly pro tyto testy výslovně nahrazené testovacími procesy; filesystem, hashování, získávání seznamu cílů, parsování axiomů a zpracování návratových kódů byly skutečné.
Test	Výsledek
Default	31 modulů / 252 cílů, očekávaný úspěch
--baseline-only	24 modulů / 151 cílů
Externí exporty s výslovně povoleným testovacím driftem	21 exportů, drift řádně zaznamenán
Nepovolený axiom v upgrade cíli	exit 1
Chybějící upgrade axiom-output	exit 1
Export drift bez povolení	exit 1
Neúspěch primárního checkeru	exit 1
Neočekávaný diagnostický exit	exit 1
V nové runner logice jsem tímto testováním nezjistil další chybu.
Nový Windows receipt je vnitřně konzistentní a správně svázaný se zdroji
V receipts/v2_2_replay_20261128/WIN_V22_RUNNER_RECEIPT.json jsem ověřil:
status = ALL_CHECKS_PASSED;
31/31 modulů se zdrojovými SHA odpovídajícími dodaným souborům;
všechny zaznamenané lean_exit a leanchecker_exit rovné nule;
wall_sec = 3220.506, správně zaokrouhlené na 3 220,51 s;
21 exportů s celkovou velikostí 4 732 546 928 B;
shodu exportních velikostí a digestů s příslušnými referenčními receipty;
axiom_audit: PASS, 252 cílů, 8 axiom-free, pp_full_names: true, standardní tříaxiomová množina.
Samostatně jsem provázal:
CROSS_PLATFORM_24_OLEAN_COMPARE_v22.json s původním linuxovým TSV a novým Windows receiptem: 24/24;
UPGRADE_7_OLEAN_COMPARE_v22.json se sedmi upgrade receipty: 7/7.
Sedm upgrade shod není sedm nových Linux–Windows shod. Jde o porovnání proti příslušným upgrade producer receiptům. Hlavní aktivní dokumenty toto rozlišení zachovávají.
Rozdíl 21 primárních modulů versus 18 primárních exportů je vysvětlen společným HumanCore exportem a tranzitivními závislostmi. S dalšími třemi diagnostickými exporty vzniká správných 21 exportů celkem. Zde není nalezená vada.

6. Zachování R5–R8 a epistémické hranice
Pro srovnání jsem použil přesný přijatý R8 archiv v2.1.0 se SHA 5e77f868….
Delta v2.2.0 je:
34 přidaných souborů;
12 změněných;
211 nezměněných;
0 odstraněných.
Všech 65 původních Lean souborů je bajtově nezměněných. Zachovány jsou původní receipty, patche a manifesty.
tools/live_cuts/phaseC_clean_replay.py má stále přesný přijatý R8 digest:
c36ea24309f603c986293492a848ebd62c5e0a25463a53adb44ba1d83fa4237c
Tím je doloženo zachování přísné validace auditů, zápisu porovnávacích TSV, oddělení čistého a --resume režimu, opraveného počítání převzatých archivních objektů a ochrany před zastaralými audity.
Funkční tělo run_linux_clean_replay.sh zachovává proxy-safe lookup i revision-stamped cache pinning. bash -n prošlo, LF je zachováno a .gitattributes nadále obsahuje * -text.
V aktivních textech zůstává správně omezen i závěr experimentu s_0165:
528/900 = 469/495 + 56/402 + 3/3;
Stage 3 4/4;
konečné projektové Stage 2/3 objekty 7/7;
příčina všech 372 archivních rozdílů není prohlášena za dokázanou;
čtyři standalone běhy jednoho modulu nejsou vydávány za obecné vyloučení dávkového nedeterminismu.
Správně zůstávají otevřené:
nezávislý Linux replay sedmi upgrade modulů;
externí Linux --auto-external;
nezávislý stock-Lake C4b rebuild;
křížová Lean 4.35.0 integrace označená T6-M1;
konstrukce konkrétních analytických vstupů a kofinálních neabelovských oken.
Samotné ponechání těchto výslovně přiznaných otevřených bodů není důvodem pro další Major.

7. PDF, reference, metadata a meze tohoto auditu
Vizuálně jsem prošel všech 46 stran, s detailní kontrolou nových matematických pasáží a tabulek 11, 16 a 18. Nenašel jsem překryv textu, oříznuté tabulky nebo nevyřešené odkazy, které by představovaly další povinnou typografickou opravu.
Bibliografická delta obsahuje přesně dvě nové položky — lsernau2026 a riemannrev2026. Jejich identifikace, příslušné primární zdroje a návaznost na obsah byly ověřeny. Starší bibliografické položky zůstaly nezměněné.
Verze 2.2.0 je správně sjednocena v hlavních metadatech a lakefile.toml. Nenašel jsem výskyt nepublikovaného DOI 24584643 v textových souborech vydání. Živou dostupnost všech tří deklarovaných Zenodo DOI se mi však přes dostupné webové rozhraní nepodařilo nezávisle potvrdit. To není důkaz neplatnosti DOI; nevydávám proto online publikační status za ověřený výsledek tohoto auditu.
Stejně tak konkrétní nové interní cross-audity Codex/Claude, zmiňované v rukopisu, nejsou přiloženy mezi dvaceti archivovanými review reporty. Mohu je označit za autorsky sdělenou provenance, nikoli za samostatně ověřené reporty. Za samotnou jejich nepřítomnost zde další required Minor nepřidávám.
Rozsah vlastního vykonání: v tomto prostředí jsem neprovedl nový úplný Lean rebuild, nový pětikontrolní replay všech modulů ani živý test elan 4.4.0. Provedl jsem kontrolu zdrojů a receiptů, skutečné Python/FLINT reprodukce, přímé audity připnutého upstreamu a výslovně označené syntetické runner testy. Novou kompilaci LaTeXu odmítla automatická bezpečnostní kontrola kvůli požadovanému síťovému přístupu Tectonic na externí server; dodané PDF bylo kontrolováno přímo.
K uzavření tohoto kola jsou nutné opravy R22-M1, R22-M2 a R22-m1 až R22-m6. Po změnách generátorů nebo přibalené evidence bude potřeba přegenerovat příslušné artefakty, jejich odkazy a hashové manifesty. Dosavadní ACCEPT pro přesný balík v2.1.0 zůstává relevantní pro zachované soubory; současný rozšířený kandidát v2.2.0 má výše doložené neuzavřené nálezy.
