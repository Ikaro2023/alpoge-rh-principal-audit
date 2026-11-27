# Recenze revize – Deconstructing Alpöge’s Principal-Character RH Proof

27. 11. 2026 · Rob

## Celkové hodnocení

**Revize je výrazně lepší a většinu připomínek z 26. 11. řeší.** Před odesláním zůstávají tři věci. Je potřeba pustit nezávislý replay na čistém stroji, opravit popis mé recenze jako „human colleague review“ a sjednotit počty modulů u případových studií.

Rukopis se zkrátil ze 40 na 34 stran a ze zhruba 20 800 na 16 200 slov. Struktura je teď „audit first“: čtyři nálezy o archivu jsou vpředu a matematika následuje jako dvě případové studie. Přibyl glosář, přesný typ `PrincipalSupply.hSup`, smiřovací tabulka počtů a kompletní matice 27 landmarků. Telemetrie se přesunula do přílohy C.

Balíček nově obsahuje projektovou vrstvu (27 souborů), pětisouborový patch archivu (+2/−50 řádků) a SHA manifesty 900 + 4 `.olean` objektů. Tvrzení v §3 se tím dostala z kategorie „věřte nám“ do „zkontrolovatelné proti veřejnému archivu“, což je největší zlepšení revize.

Rozsah: znovu jsem četl jen PDF. Přepočítal jsem nové součty (Tab. 1, 2, 4, 9, 12, časy v příloze C) a nový krok v důkazu Thm 5.3. Všechno sedí.

## Stav připomínek z první recenze

Z 23 bodů je 15 vyřešeno, 7 částečně a 1 nevyřešen (M5).

| Bod | Stav | Co se změnilo / co zbývá |
| --- | --- | --- |
| M1 žánr a venue | Částečně | Struktura „audit first“ je hotová. Rukopis zůstal jeden a cílové místo nikde není. |
| M2 čitelnost | Částečně | Glosář a příloha C jsou hotové. Abstrakt má ale 254 slov a drží release detaily (+2/−50, 900+4, 32 GB). |
| M3 rámování | Vyřešeno | Thm 6.1 „equivalent to RH“ a „three-kernel (five-run)“ jsou opravené. Název je stále dlouhý (viz H4). |
| M4 reprodukovatelnost §3 | Vyřešeno | Typ hSup, projektová vrstva, patch, manifesty i Tab. 2 jsou doplněné. Zbytek je poctivě přiznán v §3.3. |
| M5 replay na čistém stroji | Nevyřešeno | Stále jen `--dry-run` (§7.3), viz H1. |
| M6 význam řezů | Vyřešeno | Nálezy jsou vpředu v §1.1, telemetrie v příloze C. |
| M7 AI provenience | Částečně | Prohlášení o odpovědnosti a klíčová slova jsou opravená. Nově ale vznikl problém H2 a popisek Tab. 15 stále uvádí verdikt. |
| M8 novost | Částečně | Kozma–Oravecz je teď „direct adaptation“ a srovnání s Behrendem je doplněné. Nový rozpor popisuje H3. |
| m1 √3 v Thm 5.3 | Vyřešeno | Krok je explicitní a sedí: (12 − 6√3)·12 log L > log L. |
| m2 reálné nuly ζ | Vyřešeno | Doplněno přes η-funkci. |
| m3 Lemma 6.2 | Vyřešeno | Vysvětlení závislostního uzávěru je doplněné. |
| m4 „The ninth“ | Vyřešeno | Odstraněno. |
| m5 lean4export | Vyřešeno | Commit 15f6055 a formát 3.1.0 jsou uvedené a odpovídají Sutherlandovi. |
| m6 časy Stage 1 | Vyřešeno | 1 061,05 + 1 559,74 + 520,69 = 3 141,48 s, sedí. |
| m7 matice landmarků | Vyřešeno | Tab. 12 je kompletní: 3, 21 a 27 absent souhlasí. |
| m8 smíření počtů | Vyřešeno | Tab. 2 je doplněná, rozdíl +15 784 proti Sutherlandovi je správně. |
| m9 jednotky v tabulce | Vyřešeno | Tab. 9 má oddělený sloupec Other items. |
| m10 formát referencí | Vyřešeno | [1] a [2] jsou rozdělené, poznámky jsou odstraněné. |
| m11 ověření referencí | Částečně | Miller–Stanton se stále cituje jako „arXiv v1, §7, Thm 7“. Slijepčević Prop. 2.2 jsem nemohl ověřit. |
| m12 Ingham | Částečně | Vazba je rozdělená, ale chybí, pro kterou funkci Ingham sign changes dokázal. |
| m13 produkční poznámky | Vyřešeno | Odstraněno. |
| m14 poznámka pod čarou | Částečně | Klíčové slovo je pryč, poznámka má ale stále 6 řádků a opakuje §7.2. |
| m15 K + 1 ≥ 4/ε + 16 | Vyřešeno | Doplněno. |

## Hlavní připomínky k revizi

H1 a H2 bych opravil před odesláním v každém případě. H3 až H5 jsou rychlé textové úpravy.

**H1 – Replay na čistém stroji stále chybí.** §7.3 pořád uvádí, že `reproduce_lean4.py` běžel jen s `--dry-run`. Díky novému balíčku je to teď levné. Tier (A) potřebuje jen Lean 4.33.1 a Mathlib a `run_live_cuts_repro.py --verify-bundle` podle vašeho textu nepotřebuje žádné stahování.

Pusťte obojí na čerstvém stroji, například na Linux VM nebo v CI, a výsledek (čas, hashe exportů, výstup verify-bundle) dejte do §7.3. Recenzent, který čte „machine-checked“ a zároveň „has not yet been executed“, to označí jako první.

**H2 – Příloha C popisuje AI recenzi jako lidskou.** Text uvádí „an informal human colleague PDF review … confirmed all checked proofs and tables while recommending an audit-first structural reorganization (or splitting) …“. Doporučení odpovídají bod po bodu mé recenzi z 26. 11. (M1, M2, M4). Tu ale napsal Claude, tedy AI, ne lidský kolega.

Pokud věta míní tuto recenzi, je fakticky špatně. V článku, který zkoumá kompetence lidí a LLM, je taková záměna obzvlášť citlivá. Zavádějící obsah je přesně to, co arXiv sankcionuje.

Navíc „confirmed all checked proofs and tables“ říká víc, než recenze tvrdila: četl jsem jen PDF, kód jsem nespouštěl a část referencí jsem ověřit nemohl. Návrh formulace: „An additional review by Claude (Anthropic, claude.ai, 26 November 2026; PDF only, no code executed) recommended …“. Recenzi archivujte v `reviews/` stejně jako ostatní. Pokud vás nezávisle recenzoval i člověk, uveďte jeho doporučení zvlášť.

**H3 – Rozpor v tvrzeních o novosti.** §1.3 řadí mezi „genuinely new contributions“ i „finite-band width barriers (Section 6.2)“. V §6.2 je ale Thm 6.6 „direct adaptation“ Kozma–Oravecz a Cor 6.7 je Stieltjesova sumace, u které verze z 26. 11. psala „no priority claimed“. Ta poznámka z revize zmizela.

Návrh: novost nechte superoscilační konstrukci (Prop 6.5) a použití šířkové meze na rozpočet pólů (`nonbinomial_bandlimited_log_barrier`). U Thm 6.6 a Cor 6.7 prioritu výslovně nenárokujte.

**H4 – Abstrakt: špatný počet modulů a smíšené báze.** Abstrakt i §1.1 bod 4 píší „two archive-free case studies (14 modules, 147 exported targets)“. Případové studie jsou ale 9 modulů a 121 targetů (§5: 3 / 37, §6: 6 / 84). Zbylých 5 modulů s 26 targety patří k §2.4 (`AlpogeHumanCore` a `CertificateGroundingFamP`), jak správně uvádí Tab. 1.

Věta „removing 27 tracked landmarks and 4,084 declarations relative to Stage 1“ míchá báze. 27 landmarků je oproti necutému kuželi, 4 084 deklarací oproti Stage 1, která už něco odstranila. Čtenář si 4 084 přečte jako celkový úbytek.

Abstrakt má 254 slov a stále obsahuje detaily z releasu (32 GB, +2/−50 řádků, 900+4 `.olean`, 806 bajtů). Krátká verze (zhruba 170 slov), která opravuje obě chyby:

> We audit the Lean 4 proof of the Riemann Hypothesis announced by L. Alpöge in November 2026, specialized to the principal Dirichlet character, whose dependency cone contains 1.26 million declarations. Archive-linked checks show that two of the four resolution-of-singularities leaves are redundant, isolate a character-independent rank-growth barrier, and show that the Stickelberger odd-prime bound is vacuous at the principal character because its conductor has degree 1. Live rebuilds that edit five upstream files remove 27 tracked landmark theorems while Lean's kernel still checks the result against Mathlib's RiemannHypothesis; we release the project layer, archive patches and object manifests needed to check these rebuilds against the public archive. A dependency scan finds 14 archive-free subgraphs and shows that the 10,308-declaration resolution-of-singularities library depends on a single external module. Two case studies, checked by three independent kernels, formalize a fixed-base Moser construction with explicit constant and a localized Landau window criterion equivalent to RH, together with barriers for sub-polynomial windows.

Název má stále čtyři podtituly a „Deconstructing“ se dá číst jako vyvracení důkazu. Neutrálnější varianta: „Auditing the principal-character cone of Alpöge’s Lean proof of the Riemann Hypothesis“.

**H5 – Upravené receipty a změněné hashe.** Poznámka u Tab. 14 říká, že sedm receiptů bylo dodatečně anonymizováno. Hashe v ledgeru se proto proti verzi z 26. 11. změnily: Stage 2 audit `f645d414…` → `96d2b520…`, Stage 3 `afe51d5a…` → `1c7d55ed…`, ClaudeAutopsy `c30d43f3…` → `8fee128f…`.

To je v pořádku, ale čtenář srovnávající releasy v1.0/v1.1 na Zenodu narazí na nesoulad. Přidejte do přílohy C krátkou tabulku starý hash → nový hash. Přidejte i skript, který anonymizaci deterministicky zopakuje a ukáže, že se měnily jen cesty.

## Drobné připomínky

Nové součty jsem přepočítal a sedí. Patch v Tab. 4 dává 33 + 14 + 1 + 1 + 1 = 50 odebraných a 2 přidané řádky. Tab. 9 má 65 souborů a 19 547 řádků. Moduly v Tab. 1 dávají 1 325 + 5 760 + 981 = 8 066 řádků a 37 + 84 + 26 = 147 targetů. V Tab. 12 je 3, 21 a 27 absent a rozdíl proti Sutherlandovi je +15 784.

1. **n1, Tab. 12.** Řádek 1 má `PositivityTheory.Resplug`, řádek 2 `PositivityTheory.ResPlug`. Ověřte velikost písmen proti `dag_names.tsv`.
2. **n2, glosář a projektová vrstva.** Glosář používá „27 Lean modules … together with 5 pure-Mathlib support modules“, Tab. 9 má support se 7 soubory. Upřesněte, které 2 support moduly do projektové vrstvy nepatří a zda má vrstva 27, nebo 32 souborů.
3. **n3, terminologie.** §1.3 a §7 píší „three-kernel (five-run)“, ale „five-checker“ se jako přívlastek stále objevuje na 8 místech (§5, §6, Tab. 9, 13). Vyberte jedno.
4. **n4, Ingham v §6.2.** Doplňte, pro kterou funkci jde (π(x) − li(x)), protože věta teď mluví o sign changes bez předmětu.
5. **n5, Miller–Stanton.** Citujete časopiseckou verzi (Monatsh. Math. 187), ale číslování „arXiv v1, §7, Theorem 7“. Buď převezměte číslování z časopisu, nebo napište, že se liší.
6. **n6, Slijepčević.** „Proposition 2.2 (arbitrary λ > 1)“ jsem z veřejné stránky ověřit nemohl, abstrakt zmiňuje jen [Y, Y^{3/2}]. Pokud jste to nekontroloval v PDF, udělejte to.
7. **n7, popisek Tab. 15.** Stále uvádí verdikt R4b („Accept with Minor Revisions, 0 E / 0 M / 6 m“). Verdikty AI recenzentů do popisku nepatří.
8. **n8, poznámka pod čarou na str. 1.** Má stále 6 řádků a opakuje §7.2. Stačí jedna věta o AI provenienci a odpovědnosti autora s odkazem na §7.2.
9. **n9, první věta úvodu.** Má zhruba 90 slov a vloženou závorku s počty souborů. Rozdělte ji a počty přesuňte do glosáře.
10. **n10, metadata PDF.** Pole Title má „Alpoge“ bez diakritiky. Nastavte `pdftitle` v hyperref s Unicode.
11. **n11, Gaussovský závěr v §6.2.** „v simultaneously o(W²/U) and Ω(U)“: nutná podmínka pro potlačení chvostů dává O(W²/U) a o(W²/U) je silnější postačující režim. Závěr W ≫ U platí v obou případech, napište ale O.
12. **n12, Tab. 2.** Rozdíl +15 784 proti Sutherlandovi je stále jen „plausibly“. Když je projektová vrstva teď v balíčku, dá se změřit a rozložit.

## Checklist před odesláním

První dvě položky jsou blokující, zbytek zabere spíš hodiny než dny.

- [ ] Pustit `reproduce_lean4.py --external-check` a `run_live_cuts_repro.py --verify-bundle` na čistém stroji a výsledek uvést v §7.3 (H1)
- [ ] Opravit v příloze C popis recenze z 26. 11. jako AI (Claude), „confirmed all“ zmírnit a recenzi archivovat v `reviews/` (H2)
- [ ] Opravit „14 modules, 147 targets“ u případových studií na 9 a 121 v abstraktu i §1.1 (H4)
- [ ] Zkrátit abstrakt a sjednotit báze u 4 084 a 27 landmarků (H4)
- [ ] Sjednotit tvrzení o novosti mezi §1.3 a §6.2 a vrátit „no priority claimed“ u Cor 6.7 (H3)
- [ ] Přidat tabulku starý → nový hash u sedmi anonymizovaných receiptů (H5)
- [ ] Odstranit verdikt z popisku Tab. 15 (n7)
- [ ] Rozhodnout o názvu (H4) a opravit metadata PDF (n10)
- [ ] Ověřit Slijepčević Prop. 2.2 a číslování Miller–Stanton (n5, n6)
- [ ] Projet zbylé drobnosti n1–n4, n8, n9, n11, n12

## Zdroje

- [A. V. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis](https://math.mit.edu/~drew/grh/index.html)
- [CERN Courier, arXiv’s one-strike rule on AI (23. 7. 2026)](https://cerncourier.com/a/arxivs-one-strike-rule-on-ai/)
- [První recenze z 26. 11. 2026](<REDACTED_CLAUDE_ARTIFACT_URL>)
