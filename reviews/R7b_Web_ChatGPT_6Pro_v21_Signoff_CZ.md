Round 7b — verdikt: MINOR REVISION
Závažné nálezy z R6b jsou nyní věcně uzavřeny. Všechny čtyři požadované funkční scénáře nového Phase C driveru prošly. Integrita archivu, opravené epistemické formulace i dokumentační úpravy N1–N8 souhlasí.
Zůstává jediná prokázaná drobná chyba v telemetrii režimu --resume: souhrn započítává mezi převzaté objekty také předem existující projektové .olean, které driver následně vynuceně znovu sestaví. Nejde o chybu matematické validace ani o návrat k falešnému PASS z R6b.
Pro přesně přiložený archiv proto vydávám MINOR REVISION, s jednou konkrétní opravou před vydáním. Žádný Blocking Issue ani Major Issue jsem v tomto kole nezjistil.

1. Jediný zbývající nález: nesprávný počet skutečně převzatých objektů
R7-m1 — preexisting_oleans_reused_total zahrnuje také znovu sestavené projektové objekty
Soubor: tools/live_cuts/phaseC_clean_replay.py.
Příčina:
Ř. 379–382: existující projektové výstupy Stage 1–3 se zaznamenávají do preexisting["project"].
Ř. 384: zahrnou se do total_preexisting.
Ř. 568: tento součet se publikuje jako preexisting_oleans_reused_total.
Projektové kompilace na ř. 468, 503 a 518 však používají force=True, tedy ALPOGE_FORCE_REBUILD=1.
Pole nazvané reused proto nerozlišuje objekty skutečně převzaté bez nové kompilace od objektů pouze nalezených před začátkem běhu.

Přímé funkční potvrzení
Vedle čtyř požadovaných scénářů jsem provedl jeden cílený test nového počítadla:
předem existovalo 10 projektových výstupů: $3+3+4$;
neexistoval žádný archivní výstup;
driver byl spuštěn s --resume.

Kontrolovaná skutečnost	Pozorovaný výsledek
Skutečně převzaté archivní objekty	0
Nově sestavené archivní objekty	904
Projektové fáze s ALPOGE_FORCE_REBUILD=1	3/3
Předchozí projektové soubory přepsané novým obsahem	10/10
Hodnota preexisting_oleans_reused_total	10

Souhrn tedy hlásí deset převzatých objektů, přestože všech deset předchozích projektových výstupů bylo znovu vytvořeno.
Při pokračování z úplného předchozího běhu by stejná implementace vykázala 914 převzatých objektů, ačkoli se bez nové archivní kompilace přebírá 904 archivních objektů a 10 projektových výstupů se znovu sestavuje.

Dopad a přiměřená oprava
Dopad je omezen na přesnost telemetry a provenance režimu pokračování. Kontrola axiomů, auditních invariantů a oddělení čistého běhu fungují. Konzervativní stav PHASE_C_ALL_STAGES_PASS_RESUMED sám o sobě za chybu nepovažuji.
Doporučená oprava:
preexisting_oleans_reused_total počítat ze součtu skutečných reused_existing_count pro Stage 1 archive, Stage 2 PF a Stage 2 CM;
všechny předem nalezené objekty případně evidovat samostatně jako preexisting_oleans_detected_total;
předchozí projektové objekty zachovat v evidenci s významem „nalezené a následně znovu sestavené“.
Vynucené sestavení projektových modulů má zůstat zachováno.
Klasifikace: Minor Issue. Dodaný self-test se 904 předexistujícími archivními objekty je správný; tuto chybu neodhaluje, protože jeho počáteční stav neobsahuje projektové výstupy.

2. Integrita kandidáta: kompletně ověřeno
Všechny tři plné SHA-256 otisky odpovídají hodnotám uvedeným v zadání.
Soubor	Velikost	SHA-256
main_v21_r7.pdf	404 305 B	97e9a4ce0fce0fccd897a8138c1df444bdf50ecca0ca4a488fcad7ad4660454f
main_v21_r7.tex	205 514 B	64c71f28f4741b6c8455825c575d4f4422d1e7b9a15b2bc117660638486c929c
Nově přiložený zenodo_release_v2.1.0.zip	1 649 163 B	32fa8cbbd9c715e060b98799c7ea4fbc937c10061413f677a0ea227051741ae1

Výsledky kontroly archivu
Kontrola	Výsledek
Počet souborů v ZIP	221
Duplicitní názvy položek	0
CRC kontrola ZIP	Bez chyby
Hlavní SHA256SUMS.txt	220 unikátních záznamů, 220/220 shod
Soubor nepokrytý hlavním manifestem	Pouze samotný SHA256SUMS.txt
Striktní načtení JSON	64/64, bez duplicitních klíčů a neplatných numerických konstant
01_default_replay/SHA256SUMS.txt	33/33 shod, úplné pokrytí ostatních souborů
01_default_replay/results/RESULT_SHA256SUMS.txt	24/24 shod, úplné pokrytí ostatních výsledkových souborů
Linuxový handover	34/34 souborů bajtově totožných s R6
paper/main.pdf proti samostatnému PDF	Bajtově totožné
paper/main.tex proti samostatnému TeXu	Bajtově totožné
TeX	Čisté ASCII, 0 znaků CR, řádkování LF

Spuštění dodaných kontrolních nástrojů rovněž uspělo:
run_live_cuts_repro.py --verify-bundle: BUNDLE_VERIFIED, sha256sums_cross_checked = 220;
verify_receipt_redaction.py: REDACTION_VERIFIED, sedm sanitizovaných receiptů a 53 redigovaných cest.
Po dokončení testů zůstalo všech 220 hashů správných, počet souborů byl stále 221 a v kontrolovaném stromu nezůstaly žádné .pyc.

3. Nezávislé funkční testy Phase C driveru
Testoval jsem nezměněný dodaný skript s otiskem:
3b24c728f915f0fdb6a13a80ec3f2d0f0051f0278f503d382f3b0770d115af6d
Tento otisk přesně odpovídá poli:
receipts/v2_1_replay_20261127/PHASE_C_DRIVER_SELF_TEST.json.script_sha256.

Přesný rozsah testu
Skript byl spouštěn jako hlavní program se skutečným CLI parserem v samostatných procesech Python. Rekonstrukce externích zdrojů a běhy Lean byly nahrazeny testovacími vstupy a simulovanými subprocessy. Hashování souborů, zápis TSV a JSON, validace auditů, rozhodování o stavu a návratové kódy byly skutečné.
Tímto kolem nedokládám nový úplný Lean rebuild. Ověřuji funkci dodané přenosné řídicí a validační vrstvy.

Výsledky všech čtyř požadovaných scénářů
Scénář	Exit	Stav / výsledek	Archivní dávky	Finální projektové fáze
Čistý nominální běh	0	PHASE_C_ALL_STAGES_PASS	152	3
Audit s nepovoleným axiomem a změněnými počty	1	PHASE_C_VALIDATION_FAILED	152	3
904 existujících archivních objektů bez --resume	1	Odmítnutí před kompilací	0	0
Stejných 904 objektů s --resume	0	PHASE_C_ALL_STAGES_PASS_RESUMED	0	3

Všechny čtyři scénáře dopadly podle požadavku.

Nominální čistý běh
Skutečně vznikly:
phaseC_stage2_900_olean_compare.tsv s 900 datovými řádky;
phaseC_stage3_4_olean_compare.tsv se 4 datovými řádky;
všechny tři samostatné kopie phaseC_stage{1,2,3}_CutClosedRH.audit.json;
PHASE_C_REPLAY_SUMMARY.json s odpovídajícími souhrny a seznamy neshod.
U všech 904 řádků vytvořených TSV jsem nezávisle ověřil index, skupinu, název modulu, referenční velikost a hash, velikost a hash vytvořeného testovacího souboru, delta_bytes a sha_match.
Testovací .olean byly zástupné soubory, nikoli skutečné Lean objekty. Jejich porovnání proto testuje správnost zapisovaných údajů a jejich návaznost na souhrn; nereprodukuje historický výsledek 528/900 a 4/4.

Přesný negativní test z R6b
Do Stage 1 auditu pro PrincipalSupply.hSup byly vloženy stejné změny jako v předchozím kole:
UnpermittedExtraAxiom;
absent_landmarks_count = 0;
total_reachable_constants = 1.
Driver nyní správně zapsal čtyři diagnostické chyby:
nepovolený axiom;
neshoda axiomové množiny s baseline;
neshoda počtu dosažitelných konstant;
neshoda počtu nepřítomných landmarků.
Současně nastavil validation_passed = false, stav PHASE_C_VALIDATION_FAILED a skončil s exit 1.
Původní falešný PASS je tímto testem odstraněn.

Explicitní pokračování z archivních objektů
Pro 904 předem existujících archivních objektů správně vzniklo:
execution_mode = "resume";
preexisting_oleans_reused_total = 904;
dílčí reused_existing_count 7 + 495 + 402;
stav PHASE_C_ALL_STAGES_PASS_RESUMED.
Ověřil jsem zaznamenané velikosti a hashe všech 904 převzatých archivních objektů. Chyba R7-m1 se týká až odlišného počátečního stavu, kdy existují také projektové výstupy.

Doplňková kontrola validátoru
Čtrnáct cílených kontrol validate_stage_audit() dopadlo podle očekávání:
správná baseline prošla;
accepted = false bylo odmítnuto;
také accepted = 1 bylo odmítnuto — správně se vyžaduje skutečný boolean true;
nesprávný main_module byl odmítnut;
chybějící axiomový nebo BFS záznam očekávaného cíle byl odmítnut;
samostatná změna každého z osmi kontrolovaných BFS polí byla odmítnuta, včetně hodnoty uvnitř landmark_present.
Implementace na ř. 109–202 je skutečně zapojena na ř. 541–543, před rozhodnutím o výsledném stavu na ř. 556–562.

4. Uzavření R6b a N1–N8
Následující odkazy na řádky platí pro dodaný R7 zdroj. Zkratka R/ označuje receipts/v2_1_replay_20261127/.

Nález	Výsledek kontroly R7b	Konkrétní doklad
R6-M1 / N4 — nepodložený kauzální závěr o všech 372 odchylkách	Uzavřen. Závěr je omezen na jeden modul a čtyři samostatné běhy; dávkový stav je pracovní hypotéza.	TeX 104, 871; hlavní README 13, 20; AI disclosure 40; patch README 25; R/README.md 19; .zenodo.json 6.
R6-M2 A — validace před PASS	Uzavřen. Negativní test nyní končí PHASE_C_VALIDATION_FAILED, exit 1.	Driver 109–202, 541–562, 605–610.
R6-M2 B — chybějící TSV	Uzavřen. Oba TSV skutečně vznikají a souhlasí se souhrnem.	Driver 205–244, 525–533, 590–598; přímý funkční test.
R6-M2 C — tiché použití předchozích objektů při čistém běhu	Podstatná vada uzavřena. Čistý běh existující cílové objekty odmítá; resume má jiný stav. Zůstává pouze R7-m1 v čítači.	Driver 371–393, 556–568; testy odmítnutí a explicitního resume.
R6-M2 D / N3 — historický producent versus přenosná adaptace	Uzavřen. Rozdíl i syntetická povaha testování jsou výslovné.	Docstring driveru 4–11; TeX 871; R/README.md 15; patch README 30.
R6-m1 — původ časového rozkladu	Uzavřen. Strojově zaznamenané hodnoty jsou odděleny od autorského vysvětlení zbytku.	TeX 871; R/README.md 17.
R6-m2 — (dev01)	Uzavřen transparentním vysvětlením. Neomezené tvrzení o nulových identifikátorech hostu bylo odstraněno; historický handover zůstal beze změny.	Linux README 3; TeX 1206.
R6-m3 / N2 / N8 — role AI, počty recenzí a stav oprav	Uzavřen. Role jsou aktualizované; text odlišuje autorskou opravu od následně ověřeného uzavření; skutečně je přiloženo 16 zpráv.	AI disclosure 19–24, 45; reviews README 19–24; TeX 1206, 1233.
N1 — časy leanchecker	Uzavřen. Rozdělení 19 + 5 odpovídá datům.	TeX 879; shell header 5–6; linuxový receipt, modules[*].leanchecker_sec.
N5 — mock versus skutečný Elan	Uzavřen. Starší JSON je označen jako mock test; skutečné ověření je správně připsáno R6b.	R/README.md 13; TeX 877.
N6 — zachovaný session UUID	Uzavřen dokumentací. Zachování neprůhledného identifikátoru je výslovné.	Reviews README 24; TeX 1206.
N7 — tvrzení o verbatim podobě R5b	Dokumentační nejasnost vyřešena. Vysvětlení krátkého původního výstupu je explicitní.	Reviews README 24; soubor R5b zůstává bajtově nezměněný.

U N7 rozlišuji objasnění provenance od nezávislé kryptografické autentizace původního chatového výstupu. Samotná délka souboru není důkazem jeho zkrácení a nemám podklad pro opačné tvrzení.

Kauzální formulace je nyní přiměřená důkazům
Nejdůležitější změna je v R/README.md, ř. 19, a odpovídajících místech rukopisu. Text nyní správně říká, že:
změna počtu vláken z 1 na 4 nezměnila výsledek tohoto testovaného samostatného modulu;
dávkový stav je plausibilní hypotéza;
příčina všech 372 odchylek není prokázána;
346 odchylek připadá na CM moduly;
obecný nedeterminismus nebo interakce plánování vláken s dávkováním nejsou vyloučeny;
kontrolované dávkové A/B porovnání ani úplný export termů všech 372 modulů provedeny nebyly.
Tím je původní epistemický problém odstraněn. Historické recenze samozřejmě nadále citují staré znění; tyto historické citace nepovažuji za aktuální tvrzení kandidáta.

Časové údaje jsou nyní správně kvalifikované
Součet šesti zaznamenaných fází 72 823,24 s, celkový čas 75 891,05 s a rozdíl 3 067,81 s zůstávají správné.
Rozdělení zbytku na přibližně 1 620 s fronty a 1 447,81 s ostatních činností je nyní výslovně označeno jako autorská interpretace podle pracovních poznámek, nikoli jako samostatně časovaná pole JSON.
U linuxového leanchecker jsem nezávisle přepočítal:
19 hodnot v rozsahu 54,027–62,282 s;
zbývajících pět hodnot 15,446; 17,449; 17,532; 27,061; 37,501 s.
Zaokrouhlené formulace 54–62 s a 15–38 s tedy odpovídají podkladům.

5. Zachování dříve ověřených výsledků a epistemických hranic
Všech 15 dosavadních workstation datových artefaktů v příslušném adresáři, mimo měněné README, zůstalo bajtově totožných s R6. Totéž platí pro všech 34 souborů linuxového handoveru.
Nedochází tedy ke změně dat, na kterých spočívala předchozí ověření:
24/24 zaznamenaných cross-platform .olean hashů;
14/14 exportních velikostí a SHA-256;
151 axiomových cílů, z toho 8 bez axiomů;
1 712 konstant nezávislého linuxového auditu;
Stage 2 469/495 PF + 56/402 CM + 3/3 projektové = 528/900;
Stage 3 4/4, dohromady 7/7 konečných projektových objektů Stage 2–3.
Všech 65 staged Lean souborů / 19 547 řádků i všech 42 původních základních JSON receiptů zůstalo nezměněno.
Také hlavní tools/reproduce_lean4.py je bajtově totožný s R6. V run_linux_clean_replay.sh se změnil pouze komentář s časovým rozdělením; dříve skutečně otestovaný blok vyhledávání Elanu a obnovy cache zůstal beze změny. Uzavření B1 a m7 proto trvá.
Rozlišení mezi nezávislým Linuxem, autorovými workstation replayi a syntetickým testem nového driveru je nyní zřetelné. Externí linuxový --auto-external a nezávislý stock-Lake C4b zůstávají otevřené a jsou jako otevřené označeny. Jejich dokončení nepožaduji jako podmínku odstranění zde uvedeného minoru.

6. PDF, LaTeX a metadata
Provedl jsem vizuální kontrolu všech 38 stran dodaného PDF. Nezjistil jsem oříznuté tabulky, překrývání textu ani nevyřešené odkazy.
Výskyt ??: 0.
Matice replayů: tabulka 10, strana 27.
Historie šestnácti recenzí: tabulka 17, strana 36.
Labely: 53, bez duplicit a nevyřešených interních odkazů.
Bibliografické položky: 27, všechny citované, bez neexistujících citačních klíčů.
Abstrakt a bibliografie jsou proti R6 nezměněné.
Text matematického jádra §§2–6 je proti R6 nezměněný.
Verze 2.1.0 a datum 2026-11-28 jsou konzistentní mezi CITATION.cff a .zenodo.json.
Toto je kontrola dodaného PDF, zdroje a jejich návaznosti na archiv, nikoli nové nezávislé přeložení TeXu nebo úplné přehrání matematických důkazů.

Podmínka finálního uzavření
Před tagem a publikací zbývá jedna omezená oprava:
opravit význam nebo výpočet preexisting_oleans_reused_total;
do syntetického testu přidat případ s předexistujícími projektovými objekty;
zopakovat syntetické testy a aktualizovat PHASE_C_DRIVER_SELF_TEST.json.script_sha256, hlavní manifest a ZIP.
Další dvacetihodinový Lean rebuild není pro ověření této chyby čítače potřebný. Historické výsledky nejsou tímto nálezem zpochybněny.
Konečný verdikt pro archiv s SHA-256 32fa8cbb…51741ae1: MINOR REVISION — jeden konkrétní nedostatek telemetrie, žádný zbývající Blocking nebo Major Issue.
