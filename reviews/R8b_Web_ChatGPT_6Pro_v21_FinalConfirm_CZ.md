Verdikt Round 8b: ACCEPT
Finální zmrazený kandidát Paper #2, Release v2.1.0, prošel požadovanou kontrolou. R7-m1 je uzavřen; ochrana proti zastaralým auditům O2 funguje v přímých funkčních testech. Nezjistil jsem žádnou další závadu vyžadující revizi.
Kategorie	Otevřené nálezy po R8b
Blocking Issues	0
Major Issues	0
Minor Issues vyžadující opravu	0
Verdikt se vztahuje ke konkrétnímu dodanému archivu se SHA-256:
5e77f86800faae2b35ea2da6e3b98925bf60e9e2dbed666bf31ddcf6c5527532
1. Integrita zmrazeného balíku — PASS
Všechny následující hashe jsem přepočítal z dodaných souborů:
Soubor	Ověřený SHA-256
zenodo_release_v2.1.0.zip	5e77f86800faae2b35ea2da6e3b98925bf60e9e2dbed666bf31ddcf6c5527532
main_v21_r8.pdf	dfe81e72a64d9b18f7e6aef4f90145ec855f71ed803a3f00451d0e8d1bd0ca3b
main_v21_r8.tex	63b40732ef01aa222c9e4473a15f2b9cd2a5e770f6995eceb8a75401684ff147
tools/live_cuts/phaseC_clean_replay.py uvnitř archivu	c36ea24309f603c986293492a848ebd62c5e0a25463a53adb44ba1d83fa4237c
Všechny čtyři hodnoty přesně souhlasí se zadáním.
Výsledky obsahové kontroly
Kontrola	Výsledek
Počet souborů ZIP	223
Duplicitní názvy položek ZIP	0
CRC kontrola ZIP	Bez chyby
Hlavní SHA256SUMS.txt	222 unikátních záznamů; 222/222 hashů souhlasí
Úplnost hlavního manifestu	Pokrývá všechny soubory kromě samotného SHA256SUMS.txt
Striktní parsování JSON	64/64 PASS, včetně odmítání duplicitních klíčů a nestandardních konstant typu NaN/`Infinity`
Linuxový 01_default_replay/	34/34 souborů bajtově shodných s R7
Vnitřní linuxový SHA256SUMS.txt	33/33 PASS
Linuxový results/RESULT_SHA256SUMS.txt	24/24 PASS
Přiložené PDF versus paper/main.pdf	Bajtově totožné
Přiložený TeX versus paper/main.tex	Bajtově totožné
TeX	Čisté 7bitové ASCII, bez CR; konce řádků LF
PDF	38 stran, 0 výskytů ??
Kontrola zdroje dále nenašla duplicitní ani nedefinované odkazy mezi 53 LaTeXovými štítky; všech 27 bibliografických položek má odpovídající citace a žádný citovaný klíč nechybí.
Vizuálně jsem prošel rendery všech 38 stran a podrobně zkontroloval změněné pasáže provenance a rozšířenou tabulku historie recenzí, zejména strany 24 a 34–36. Nezjistil jsem oříznutí, překrývání textu ani rozbitou tabulku.
Také oba přiložené kontrolní nástroje skončily úspěšně:
tools/live_cuts/run_live_cuts_repro.py --verify-bundle: BUNDLE_VERIFIED, včetně sha256sums_cross_checked = 222.
tools/verify_receipt_redaction.py: REDACTION_VERIFIED, sanitized_receipts = 7, total_redacted_paths = 53.
Porovnání s R7 potvrdilo 213 nezměněných souborů, osm změněných souborů a dvě nově přidané recenze; žádný soubor nebyl odstraněn. Všech 65 Leanových zdrojů zůstalo bajtově nezměněných.
2. R7-m1: účtování převzatých a znovusestavených objektů — UZAVŘENO
Ověřil jsem změnu zdroje i skutečné chování dodaného Python skriptu.
V tools/live_cuts/phaseC_clean_replay.py se nyní součet začínající na ř. 595 skládá výhradně z:
s1_arch_stats["reused_existing_count"],
s2_pf_stats["reused_existing_count"],
s2_cm_stats["reused_existing_count"].
Výsledek se zapisuje do preexisting_oleans_reused_total na ř. 604. Detekované objekty a předexistující projektové objekty určené k novému sestavení mají samostatná pole na ř. 605 a 606. Projektová evidence používá project_detected_and_force_rebuilt na ř. 387.
Přesný regresní scénář z R7b
Vstup: 10 předexistujících projektových .olean, žádné předexistující cílové archivní .olean, explicitní --resume.
Pozorované pole nebo chování	Výsledek
Návratový kód	0
status	PHASE_C_ALL_STAGES_PASS_RESUMED
execution_mode	resume
preexisting_oleans_reused_total	0
preexisting_oleans_detected_total	10
preexisting_project_oleans_rebuilt_total	10
Archivní dávková volání	152
Finální projektová volání	3
Skutečně přepsané projektové soubory	10/10
Přepsání bylo ověřeno změnou SHA-256 všech deseti testovacích souborů. Evidence současně správně zachovala jejich původní velikosti a původní hashe.
Všechna tři finální volání předávala ALPOGE_FORCE_REBUILD=1; příslušná volání jsou na ř. 495, 532 a 549. Testovací frontend tento parametr respektoval: bez něj by již existující objekt ponechal. Ověření tedy zachycuje také případnou regresi samotného vynuceného sestavení.
Výsledek souhlasí s přiloženým receiptem:
receipts/v2_1_replay_20261127/PHASE_C_DRIVER_SELF_TEST.json
a jeho případem cases.case5_resume_preexisting_project_rebuilt.
Původní nesprávné započítávání znovusestavených projektových souborů mezi převzaté objekty je odstraněno.
3. O2: ochrana proti zastaralému CutClosedRH.audit.json — UZAVŘENO
Tuto změnu jsem ověřil samostatně pro Stage 1, Stage 2 i Stage 3.
Čistý režim
Pro každou etapu jsem připravil jediný starý CutClosedRH.audit.json, bez předexistujících cílových .olean.
Ve všech třech případech driver:
skončil s exit 1;
správně oznámil 0 předexistujících .olean a 1 starý audit;
neprovedl žádné archivní ani finální frontendové volání;
nevytvořil úspěšný souhrn.
Příslušná detekce začíná na ř. 392, odmítací podmínka je na ř. 407.
Režim --resume
Při vstupu do každého finálního frontendu jsem kontroloval existenci auditu. Ve všech třech etapách již starý soubor neexistoval. Odstranění je ve zdroji na ř. 493, 530 a 547.
Poté jsem ověřil oba relevantní výsledky:
Scénář	Pozorovaný výsledek
Frontend vytvoří nové platné audity	Exit 0, PHASE_C_ALL_STAGES_PASS_RESUMED, stale_audits_removed_total = 3; původní hashe starých auditů zaznamenány
Frontend vrátí 0, ale nový audit Stage 1 nevytvoří	Exit 1, bez nového úspěšného souhrnu
Totéž pro Stage 2	Exit 1, bez nového úspěšného souhrnu
Totéž pro Stage 3	Exit 1, bez nového úspěšného souhrnu
Chybějící nový audit v posledních třech případech vyvolal FileNotFoundError při následném čtení. Starý platný JSON již nemůže zakrýt skutečnost, že aktuální frontend žádný nový audit nevytvořil.
To funkčně potvrzuje tvrzení cases.case6_stale_audit_file_guarded v přiloženém self-test receiptu.
4. Regresní testy a jejich přesný rozsah
Celkem prošlo 12/12 samostatných testovacích scénářů, včetně uvedených variant pro všechny tři etapy.
Kromě R7-m1 a O2 byly znovu ověřeny tyto původní případy:
Scénář	Výsledek
Čistý nominální běh	Exit 0, PHASE_C_ALL_STAGES_PASS
Audit s UnpermittedExtraAxiom, absent_landmarks_count = 0 a total_reachable_constants = 1	Exit 1, PHASE_C_VALIDATION_FAILED, přesně 4 validační chyby
Předexistujících 904 archivních objektů bez --resume	Exit 1, 0 frontendových volání
Stejných 904 archivních objektů s --resume	Exit 0, stav …PASS_RESUMED, reused = 904, detected = 904, project_rebuilt = 0
Zde 904 archivních objektů znamená 7 + 495 + 402 objektů napříč etapami. V archivním resume scénáři byly ověřeny jejich zaznamenané původní hashe i délky.
U dokončených výstupů jsem také přepočítal obsah obou TSV: všech 900 řádků Stage 2 a 4 řádků Stage 3, včetně pořadí modulů, skupin, velikostí, rozdílů velikostí, referenčních a nových hashů a příznaků shody. Souhrnné počty a seznamy neshod odpovídaly těmto řádkům.
Rozsah tohoto funkčního důkazu: běžel přesný dodaný Python skript jako __main__ v samostatných procesech, se skutečným parsováním argumentů, souborovými operacemi, hashováním, validací, zápisem TSV a návratovými kódy. Externí rekonstrukce zdrojů a Lean frontend byly syntetické náhrady. Jde o přímé ověření řízení a výstupů driveru; úplný přibližně dvacetihodinový Lean rebuild jsem v R8b znovu neprováděl.
Přiložený PHASE_C_DRIVER_SELF_TEST.json má správný script_sha256 a v scope_note také výslovně označuje syntetickou povahu svého ověření.
5. Provenance, recenze a zmrazení archivu — PASS
Ověřil jsem následující konzistenci:
V reviews/ je skutečně 18 recenzí. Počet odpovídá katalogu reviews/README.md, AI_DISCLOSURE_AND_PROVENANCE.md a tabulce 17 na straně 36 PDF.
Katalog zachovává skutečné předchozí verdikty: R7a — ACCEPT, R7b — MINOR REVISION s jediným R7-m1. Oprava R7-m1 je popsána jako následně provedená a otestovaná; starý verdikt nebyl zpětně přepsán.
Opravená atribuce UUID na Antigravity producer-session UUID citované v R1b odpovídá původní citaci cesty .gemini/antigravity/brain/.... Viz reviews/README.md, ř. 26, a paper/main.tex, ř. 1206.
Odstranění osm řádků lokálního CLI warningu z R7a je transparentně uvedeno v reviews/README.md, ř. 30.
Necyklický postup pro závěrečná potvrzení R8 je shodně popsán v reviews/README.md, ř. 3, AI_DISCLOSURE_AND_PROVENANCE.md, ř. 45, a v rukopisu §7.2 a dodatku C, zdrojově ř. 845 a 1206: potvrzení patří do release notes a nemění ověřený archiv.
Dříve vymezené epistemické hranice zůstávají zachovány. Zejména nezávislý externí Linuxový běh --auto-external a nezávislý stock-Lake rebuild C4b nadále figurují jako otevřené ověřovací položky. Tento závěrečný sign-off je neoznačuje za dokončené.
Konečné rozhodnutí: ACCEPT. Z hlediska dokončené kontroly R8b je tento přesně identifikovaný zmrazený balík připraven ke git commitu, tagu v2.1.0 a publikaci na GitHubu, Zenodo a Hexagonu. Další úpravu balíku nepožaduji; toto potvrzení lze připojit k release notes při zachování uvedeného SHA-256 archivu.
