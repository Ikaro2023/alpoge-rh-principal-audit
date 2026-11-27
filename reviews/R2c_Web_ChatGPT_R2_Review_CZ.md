# Nezávislá druhá recenze rukopisu v4 a release v1.0.0

**Round 2 Referee Audit — 26. listopadu 2026**  
**Verze zprávy:** R2-v4-CZ-1.0  
**Posuzovaný rukopis:** Robert Kadlec, *Five-Checker Machine-Verified Results on Alpöge’s Riemann Hypothesis Architecture: Sphere-Free Behrend Sets, Positive L-Function Windows, Sub-Polynomial Barriers, and Structural Decompression*.  
**Podklady:** přiložený `main_v4.pdf` a `zenodo_release_v1.0.0.zip`, nikoli dodatečně opravená varianta.

## 1. Celkový verdikt

| Zamýšlená publikace | Doporučení | Odůvodnění a podmínky dokončení |
|---|---|---|
| **Hexagon** | **ACCEPT WITH MINOR REVISIONS** | Hlavní důkazy a vymezení vlastního přínosu jsou nyní dostatečně doloženy. Dokončit níže uvedené drobné opravy, skutečný veřejný odkaz na artefakt a kontrolu kompilace v cílovém prostředí. |
| **GitHub + Zenodo, verzovaný artefakt s DOI** | **ACCEPT WITH MINOR REVISIONS** | Integrita dodaného balíku je v pořádku. Opravit obsluhu relativních cest, doplnit definitivní identifikátory a zachovat výslovná omezení reprodukovatelnosti. |
| **arXiv, math.NT / cs.LO** | **ACCEPT WITH MINOR REVISIONS** | Vhodné jako samostatný preprint o formalizovaných analytických větách a auditu důkazové architektury. Doporučení není potvrzením přijetí moderací ani nezávislým ověřením celého upstream důkazu RH. |

**V kontrolovaném rozsahu jsem nenalezl chybu Critical ani Major. Nezůstal prokázaný matematický blokátor publikace.** Přesto nedoporučuji bezvýhradné ACCEPT: zůstává sedm skupin konkrétních drobných oprav a několik výslovně neprovedených exekučních kontrol.

Tento závěr vychází z vlastního čtení matematických argumentů, porovnání s Lean zdroji, primárních literárních pramenů a skutečně provedených kontrol. Není převzat z verdiktu Claude Fable. Jedno upřesnění historie Kaczorowského–Pintze naopak opravuje i směr předchozí recenze.

### Přesný význam nezávislosti a omezení

Audit provedl ne-Claude systém s oddělenými kontrolními větvemi pro analytický přenos, matematiku §§2 a 4 a release/formalizační infrastrukturu. Jde stále o AI recenzi; nepředstírá lidské recenzní řízení ani institucionální certifikaci.

Přečten byl celý rukopis včetně LaTeXového zdroje a příloh, zkontrolováno zobrazení všech 35 stran, přímo posouzeny požadované COI moduly a relevantní podpůrné deklarace. Starší recenze sloužily k rekonstrukci požadavků a historii oprav, nikoli jako důkaz správnosti.

**Nový Lean/kernel replay zde neproběhl.** V prostředí nebyl Lean, Lake, Elan ani potřebné externí checkery. Skutečný pokus skončil chybějícím executable `lean`. Hashová kontrola, statické čtení a dry run se v této zprávě nikde nevydávají za kompilaci nebo za opakované ověření pěti checkery.

## 2. Identita posuzovaných souborů

| Objekt | Velikost / rozsah | SHA-256 |
|---|---|---|
| `zenodo_release_v1.0.0.zip` | 1 039 159 B | `9b3702ce0afd5cfce29672105425ac0ca06f50dc0d460ff26ca9b7d5322660d9` |
| přiložený `main_v4.pdf` | 396 144 B; 35 stran | `b87a421e3d3167b37ac763623b216f19f6f947a22ead9949ea2477adf00fd2c6` |
| `paper/main.pdf` uvnitř ZIPu | 396 144 B; 35 stran | Tentýž hash; PDF jsou bajtově identická. |

Manifest uvnitř ZIPu pokrývá 95 souborů; s manifestem samotným má release 96 běžných souborů, celkem 3 393 872 B po rozbalení. Zpráva se vztahuje právě k těmto bajtům. Nová opravená verze potřebuje nový manifest a zřetelné označení verze.

## 3. Uzavření původního prvního kola

V archivované `reviews/R1c_Web_ChatGPT_Review_CZ.md` je skutečně osm prioritních řádků. Další požadavky z uživatelova zadání jsou jejich konkretizací nebo doplňujícími redakčními body.

| Původní priorita | Stav | Zjištění ve v4 |
|---|---|---|
| 1. Moser 1953 a poctivé vymezení originality konstrukce | **CLOSED** | Přímý předchůdce je uveden, popsán a odlišen od pevné báze `B = 4Ld`, signed `NoRel` a formální konstanty 12. Nejde již o nárok na novou myšlenku ukládání součtu čtverců. |
| 2. Dostupný vlastní artefakt s přesnou verzí | **PARTIAL** | Pro recenzi dodán úplný deklarovaný release, správné hashe, piny a reprodukční postup. Veřejná GitHub URL a Zenodo DOI jsou ještě zástupnými místy; nezávislý čistý build nebyl dokončen. |
| 3. Význam katalogu a „dekomprese“ | **CLOSED** | §5 rozlišuje mapu závislostí, dekompresi vnějšího rozhraní a nové odvození aritmetického jádra. Poslední úkol se již neprohlašuje za splněný. Význam 60 polí a `PrincipalArithmeticEngine S` je kalibrován. |
| 4. Cramérovy poměry a bibliografie Kozma–Oravecz | **CLOSED** | Uzavřený tvar, limitní poměr 9/4 i číselné hodnoty jsou správné. Časopisecké strany jsou opraveny na 447–454. |
| 5. Přesné srovnání s klasickými oscilacemi | **PARTIAL** | Ingham a Kaczorowski–Pintz jsou věcně zapojeni, nepřisvojuje se prvenství obecného lambda přenosu. Zůstává drobná nepřesnost o rozsahu Part I a o dosažení abscisy; viz M2. |
| 6. Rozšíření klíčových neformalizovaných analytických kroků | **CLOSED** | Doplněny dichotomie pólů, obě větve přenosu, indukce superoscilačních bloků, transformace a parciální sumace. Kontrolované kroky neobsahují nalezenou důkazovou mezeru. |
| 7. Smithův vzorec pro všechna K | **CLOSED** | Tvrzení 2.5 nyní obsahuje obecný důkaz, včetně přechodu od polynomů k formálním řadám; nespoléhá na konečnou tabulku. |
| 8. Vícepásmový důsledek řádu log² U | **CLOSED** | Důsledek 4.4 má relativní i absolutní variantu a správně odděluje konečné polynomy od explicitní formule s proměnnými amplitudami. |

### Další výslovně požadované položky

| Položka | Stav | Poznámka |
|---|---|---|
| Lemma 3.2 a rozšířený důkaz Věty 3.3 | **CLOSED** | Matematické jádro odpovídá `SelbergPositiveWindowRH.lean`; podrobnosti níže. |
| Induktivní konstrukce g* v Tvrzení 4.2 | **CLOSED** | Současná splnitelnost podmínek, znaménko, konvergence a póly jsou doloženy. |
| Absolutní varianta Důsledku 4.4 | **CLOSED** | Správný krajní člen a logaritmické konstanty. |
| Tři cíle §5 a procenta řezu | **CLOSED** | Poměry jsou vůči skutečnému základnímu kuželu; počet odstraněných orientačních bodů se nevydává za procento celého důkazu. |
| Kalibrační tabulka v Příloze A | **CLOSED v deklarovaném rozsahu** | Jde o reprezentativní kalibraci, nikoli o důkaz ekvivalence všech archivních listů se všemi klasickými pojmenovanými větami. |
| Přesné Lean signatury v Příloze B | **PARTIAL** | Plně kvalifikované názvy a věrné parafráze jsou přítomny. Doslovné úplné výpisy typů včetně implicitních parametrů chybějí; viz M6. |
| Zestručnění abstraktu | **CLOSED redakčně** | Přibližně 248 slov; abstrakt již nepřetéká na druhou stranu. Samostatné metadata pro upload ještě vyžadují kontrolu délky. |

Žádný původní hlavní matematický požadavek nezůstává ve stavu OPEN. PARTIAL neznamená, že by příslušná věta byla vyvrácena; označuje konkrétní dosud chybějící publikační nebo dokumentační krok.

## 4. Nezávislé matematické posouzení

All-K Smithův důkaz, uzavřený Cramérův výpočet, nekonečná konstrukce Tvrzení 4.2 a parciální sumace v Důsledku 4.4 zůstávají ručními argumenty Tier (C). Jejich matematická kontrola není tvrzením, že byly nově formalizovány. Základní shift-average věta a analytický přenos mají odpovídající formální deklarace.

### 4.1 Tvrzení 2.5: evaluační mřížka a Smithův tvar

Zvolme Newtonovy polynomy

\[
P_j(X)=\prod_{m=0}^{j-1}(X-2m).
\]

Jsou monické, takže přechod z monomické báze je unimodulární nad Z₂. Evaluační identita

\[
P_j(2i)=2^j j!\binom ij
\]

rozkládá matici na dolní jednotkovou Pascalovu matici a diagonálu. Protože jednotlivé diagonální členy dělí následující, dostáváme přímo Smithovy invarianty

\[
1,\;2,\;2^2 2!,\ldots,2^{K-1}(K-1)!.
\]

Zásadní doplnění důkazu je správné: dělení monickým polynomem se všemi evaluačními uzly redukuje polynomy na stupeň menší než K. Jejich evaluační obraz je uzavřený jako spojitý obraz kompaktního Z₂^K. Každý uzel 2i je 2-adicky topologicky nilpotentní, takže hodnoty formální řady jsou limity hodnot částečných součtů. Řady tudíž obraz nezvětší.

Největší invariantní valuace je

\[
e(K)=(K-1)+v_2((K-1)!)=2(K-1)-s_2(K-1).
\]

Platí i pro K=1. Přesný nezávislý výpočet celočíselného Smithova tvaru pro K=1,…,16 souhlasí. Konečný výpočet zde podporuje, ale nenahrazuje obecný důkaz. Vazba na Miller–Stanton, §7, Theorem 7, je správná [P2].

V sousedních konstrukcích nebyl nalezen problém s vyváženými číslicemi, znaménky `NoRel` nebo s uvedeným CRT/Vandermondovým odhadem. Konstanta 12 je v daném formálním tvrzení doložena; srovnání s archivním svědkem 32 není tvrzením o globální optimálnosti.

### 4.2 Lemma 3.2: dichotomie a izolace pólu

Argument nepředpokládá existenci nuly s maximální reálnou částí. Používá konečnost nul v kompaktním disku uvnitř otevřené pravé poloroviny. Buď lze vhodnou volbou středu na přímce Re z = sigma a malou perturbací jeho ordináty izolovat jedinečný nejbližší nereálný pól, nebo je rozhodující nejbližší pól reálný. Ordináta zvoleného středu nemusí být blízko nule.

Při posunu středu může rovnost vzdáleností dvou různých pólů vyloučit jen konečně mnoho ordinát. Nemůže být identická, protože relevantní póly mají reálné části pod 1 a střed má reálnou část sigma nad 2. Odečtení hlavní části pólu a Cauchyho odhad na menší kružnici jsou oprávněny lokální konečností a skutečnou mezerou mezi poloměry.

Odpovídající pomocná lemmata jsou v Lean zdroji. Je správné označovat jejich kontrolu jako součást exportovaného uzávěru závislostí veřejné věty, nikoli jako samostatné exporty každého soukromého helperu.

**Výsledek: bez nalezené chyby.**

### 4.3 Věta 3.3 a `SelbergPositiveWindowRH.lean`

Přímá kontrola zahrnovala vstupní strukturu, Mellinovu identitu, vznik pólů, odhady momentů i závěrečný spor. `PositiveLFunctionData` obsahuje silné, ale explicitní analytické předpoklady; neobsahuje skryté RH ani předpoklad o oknech.

Transformace jednotlivé rampy je

\[
\int_{\log n}^{\infty}(e^u/n-1)e^{-su}\,du
=\frac{n^{-s}}{s(s-1)}.
\]

V polorovině Re s > 1 je výměna integrálu a sumy založena na absolutní konvergenci Dirichletovy řady a nezápornosti koeficientů. Samotný hrubý růst O(y²) by tuto polorovinu nedokázal; zdroj správně používá silnější argument.

Pro H(s)=(s−1)^m L(s) vychází

\[
s(s-1)\Phi(s)=-\frac{H'(s)}{H(s)}+s\gamma_D+m(s-1).
\]

V bodě 1 se singularita odstraňuje díky H′(1)/H(1)=gamma_D. Nula rho násobnosti h dává reziduum −h/[rho(rho−1)], které je pro reálné 0<rho<1 kladné. Tato skutečnost je potřebná ve druhé větvi důkazu a ve v4 má správné znaménko.

Rozhodující jednostranný krok má tvar

\[
|A_k(\sigma+i\gamma)|+\operatorname{Re}A_k(\sigma)
\le\int_0^\infty (|g(u)|+g(u))\frac{u^k e^{-\sigma u}}{k!}\,du.
\]

Horní mez pro g se tedy aplikuje na jeho kladnou část. Nenachází se zde chybný přechod od horní jednostranné meze k odhadu absolutní hodnoty. Konstanta okna je pevná pro celou kofinální rodinu a k je voleno před univerzálním kvantifikátorem přes gamma; nesmí záviset na ordinátě a ve zdroji nezávisí.

Ve větvi s nereálným pólem je použit společný mezilehlý poloměr r′; ve větvi s reálným pólem kladné reziduum. Volba eta = 1/2 log(r′/d) a k≥U stačí k exponenciálnímu sporu. Není potřeba skrytá horní mez k≤const·U.

**Výsledek: tištěný důkaz a kontrolovaný Lean zdroj jsou v kritických znaménkách, předpokladech a kvantifikátorech v souladu.** To je statický a matematický závěr, nikoli nový výstup kernelu.

Nepodmíněné konstrukce `PositiveLFunctionData` je třeba dále odlišovat od podmíněného GRH závěru. Obecné plné GRH používá okna a symetrii nul; u konkrétních znakových součinů také uvedené předpoklady primitivity. V4 toto rozlišení převážně zachovává správně.

### 4.4 Cramérova poznámka

Pro J(t)=t−1−log t, a>0 a sigma>2 platí přesná identita

\[
J\!\left(a\left(1-\frac2\sigma\right)\right)
-\log\frac\sigma{\sigma-2}
=J(a)-\frac{2a}{\sigma}.
\]

S a₋=1/(1+delta/2), a₊=(1+delta)/(1+delta/2) proto dostáváme

\[
\sigma_{\mathrm{rate}}(\delta)
=\max\left\{\frac{2a_-}{J(a_-)},\frac{2a_+}{J(a_+)}\right\}.
\]

Zajištění správné horní strany Chernoffova chvostu je ve v4 doplněno: při sigma≥sigma_rate nerovnost J(a₊)<a₊−1 implikuje potřebnou podmínku t₊>1. Pro svědka sigma_witness=36/delta²+72/delta+44+8delta vychází

\[
\sigma_{\mathrm{rate}}
=\frac{16}{\delta^2}+\frac{88}{3\delta}+\frac{118}{9}
-\frac7{135}\delta+O(\delta^2),
\]

\[
\frac{\sigma_{\mathrm{witness}}}{\sigma_{\mathrm{rate}}}
=\frac94+\frac38\delta+\frac7{32}\delta^2+O(\delta^3).
\]

| delta | sigma_rate | sigma_witness | poměr |
|---|---:|---:|---:|
| 1 | 58,41386667469379… | 160 | 2,739075652893145… |
| 1/64 | 67 426,443643051… | 152 108,125 | 2,255912024742775… |

Osm uložených řádků bylo přepočteno se 70 desetinnými místy; největší relativní odchylka uloženého floatu činí přibližně 6,95·10⁻¹⁴. Všech 24 výsledků konečného-U bisekce bylo nezávisle přepočteno kladnými Poissonovými rekurencemi při 45 místech, bez importu release skriptu a bez SciPy gamma funkcí. Z uložené hodnoty se obnovila její 3% geometrická závorka, nezávisle se vyhodnotily obě hrany a třicet bisekcí; celý původní první průchod mřížkou se neopakoval.

Jde o shodu konkrétního mřížkového závorkování a bisekce. Nespojité změny k neumožňují tuto shodu vydávat za certifikát globálního minima pro konečné U. Rukopis toto omezení již správně uvádí.

### 4.5 Dosažené supremum a Tvrzení 4.2

Abstraktní Bohrův argument je správný: absolutní součtovost umožňuje uniformní aproximaci konečnými polynomy a relativní hustota skoro-period dává kladné špičky v intervalech pevné délky. Pro dosažené supremum B stačí eventualita W(U)≥L_ap. Není nutné W(U)→∞. Ve zeta aplikaci lze dominovanou konvergenci použít i bez kladné mezery mezi B a ostatními reálnými částmi nul.

Inghamova Věta A skutečně předpokládá dosažení supremu a pracuje se změnami znaménka pi−li v intervalech (x,Ax). Tento historický rozsah je ve v4 popsán správně [P3].

V Tvrzení 4.2 jsou jednotlivé bloky zvoleny s b_n rostoucím k 1, malou amplitudou a_n a nosičem P_n, jehož reálná část je kladná na příslušném krátkém oblouku. Pro pevné n plyne z W(U)=o(U), že L_n=o(U_n); exponenciální potlačení lze proto učinit silnější než růst koeficientů nosiče. Současně lze zajistit malé hodnoty nového bloku na všech dříve vybraných oknech.

Kontrola obou směrů indukce je podstatná: součet starších bloků i budoucí ocas mají na n-tém okně každý absolutní hodnotu nejvýše (1/4) a_n e^{b_n u}, zatímco hlavní blok je nejvýše −(1/2) a_n e^{b_n u}. To zachovává nekladnost g* na všech vybraných oknech, nejen při jejich jednotlivém vzniku.

Absolutní a lokálně uniformní konvergence, globální majoranta, Fubini v Re s > 1 i lokálně normální konvergence pokračované transformace mimo póly jsou odůvodněny. Frekvence unikají do nekonečna; různé b_n vylučují vyrušení pólů mezi bloky a koeficienty uvnitř bloku jsou nenulové. Přesné algebraické identity nosičů byly navíc ověřeny pro L=1,…,9.

**Výsledek: konstrukce je platný obecný Laplaceův protimodel. Není protimodelem pro Riemannovu zeta funkci.** Nedodává její rezidua, funkcionální rovnici ani aritmetickou strukturu; v4 tyto hranice výslovně uvádí.

### 4.6 Důsledek 4.4 včetně absolutní varianty

Při N(q₀⁻)=0 platí

\[
\sum_j\frac1{\lambda_j}
=\frac{N(T)}T+\int_{q_0}^T\frac{N(t)}{t^2}\,dt.
\]

Pro relativní rozpočet N(t)≤C₀t(1+log(t/q₀)) a H=log(T/q₀) je pravá strana nejvýše C₀(1+2H+H²/2). Ze shift-average věty proto skutečně plyne

\[
W<\pi C_0(1+2H+H^2/2).
\]

Pro absolutní rozpočet N(t)≤C₀t log t, q₀≥e, dostáváme

\[
W<\pi C_0\left(\log T+\frac{\log^2T-\log^2q_0}{2}\right).
\]

Krajní člen nebyl ztracen. Ostrá nerovnost závisí na P(a)>0, zatímco na celém intervalu stačí P≥0; nulová frekvence musí být vyloučena. Podmínky jsou ve v4 uvedeny. Relativní verze dává řád log² U při T/q₀≤U^A. U absolutní verze nelze bez další kontroly q₀ nahradit všechny logaritmy pouhým poměrem T/q₀; v4 tento nepřípustný krok nečiní.

Důsledek se týká konečného trigonometrického polynomu s konstantními koeficienty. Exponenciální amplitudy e^{(Re rho−B)u} v nedosaženém supremovém případě zeta funkce tento předpoklad nesplňují. Závěr proto správně neuzavírá otevřený zeta problém.

## 5. Nezávislá kontrola oblastí označených COI

| Oblast | Vlastní zjištění | Závěr |
|---|---|---|
| `KLevelChainIIArcs.lean` | Úplně přečteno 392 řádků. Cyklický rozklad, součet délek a no-run odhady odpovídají popisu. `WordShape` je typový skelet bez skrytých velikostních nerovností. Exhaustivní konečné kontroly do délky 10 souhlasí. | Bez nalezené chyby; obecné `PerCutAlt` pro R≥4 zůstává výslovně nedodáno. |
| `SelbergPositiveWindowRH.lean` | Úplně přečten hlavní modul; ověřeny pozitivní reálné reziduum, pořadí kvantifikátorů, konstantní koeficient okna a obě větve sporu. | Důkaz Věty 3.3 odpovídá zdroji. |
| `ClaudeAutopsy` A1 | Dva argumenty se odstraňují dosazením již dostupného svědka `ResK`. | Redundance konkrétního rozhraní; nikoli důkaz obecné matematické nepotřebnosti resolution. |
| `ClaudeAutopsy` A2 | Rozlišuje `TextWord` od `PrimWord/ArcWord` s nutným výskytem `down`; R=3 přenos má ošetřené znaménkové předpoklady a h=0. | Bez nalezené chyby; chybějící geometrie pro R≥4 se netvrdí. |
| `ClaudeAutopsy` A3 | Algebraická bariéra platí pro specificky definované extremální Err a Gx. Samostatné SizeWindows/RankVal věty skutečně ukazují rostoucí rank stávajícího rozhraní. | Formální obsah správný; prose §5.2 potřebuje zachovat extremální kvantifikaci, viz M4. |
| `CertificateGroundingFamP.lean` | Přímo předpokládá `PrincipalWindowsCert`, používá vlákna `Unit` a vstup hLit ignoruje. | Platná podmíněná konstrukce rozhraní; nedokazuje okna ani RH ze 60 klasických slotů. |
| `ReadonlyArchive_portable.c` | Kontrola headeru, commitu, rozsahu, zarovnání, prázdných závislostí a adresy mapování. Dvouargumentové C/Lean FFI staticky souhlasí. | Rozumný zdrojový návrh; přesná ABI a běhová správnost cleaned portu zůstávají neověřeny. |
| `PrincipalizationCertRepro.lean` | Typ má elementárního obyvatele `PCert.toOrd OCert.base`; v testovaném historickém checker buildu jde o nepodporovaný reflexivní induktivní případ. | Exit 2 není důkaz nesoundnosti Lean. Diagnostika je správně mimo univerzální 5/5 sadu. |
| Absolutní Důsledek 4.4 a Cramér | Nezávislé algebraické odvození a numerické přepočty výše. | Bez nalezené chyby. |
| Ingham / Kaczorowski–Pintz / Ruzsa | Relevantní primární formulace přímo ověřeny; u Inghama byl načten a vizuálně přečten první list s Větou A, nikoli celé jedenáctistránkové dílo. | Citace věcně opodstatněné, s upřesněním M2. |

`CertificateGroundingFamP.lean` má 156 řádků a patří do companion. Nesmí se zaměňovat s archivně závislým `AlpogeHumanCore/CertificateGrounding.lean`, který má 288 řádků.

### Co ukazuje §5 a co neukazuje

V4 správně odděluje tři různé výsledky: zmapování grafu, zpřehlednění rozhraní a nové odvození aritmetického jádra. `PrincipalArithmeticEngine S` je u triviálního schématu v uvedeném smyslu RH-ekvivalentní vstup. Samotné přebalení takového záznamu do srozumitelných struktur není novým nezávislým důkazem RH.

Uváděné rozdíly velikosti kuželu jsou řádově malé: 869 z 1 264 848 deklarací odpovídá přibližně 0,06870 %, simulovaných 3 751 odpovídá 0,29656 %. Rozdíl 869 však zahrnuje také změnu klasifikátoru `isArchiveOrProjectMod`; není čistým počtem deklarací odstraněných řezem. Absence 3 z 21 vybraných landmarků není odstraněním 3/21 celého důkazu. Přepočet a rozlišení živého řezu od grafové simulace jsou nyní v pořádku.

Nebyly však přiloženy konkrétní patch diffy živého řezu, rebuilt moduly ani `CutClosedRH.lean`; samotný receipt s úspěchem neukazuje úplný typ `closedRH`. Proto o tomto bodě platí pouze „reported trusted-import live cut“, přesně jak v4 již deklaruje.

## 6. Integrita a reprodukovatelnost releasu

### 6.1 Skutečně provedené kontroly

| Kontrola | Výsledek |
|---|---|
| ZIP CRC a rozbalení | Bez chyby; žádné duplicitní názvy, nebezpečné cesty ani symlinky. |
| Úplnost `SHA256SUMS.txt` | 95/95 shod; pokryty všechny soubory kromě manifestu samotného. |
| Přísná JSON syntaxe | 38/38 souborů, z toho 36/36 receipts; bez duplicitních klíčů, NaN a Infinity. |
| SHA-256 Lean zdrojů odkazovaných z receipts | 23/23 shod; jde o 14 hlavních, 6 archive-linked a 3 diagnostické zdroje. |
| Zdrojové počty a target ledger | Souhlasí s PDF a metadaty. |
| Lexikální sken 30 Lean souborů | Po odstranění komentářů a řetězců nenalezeny zakázané proof-placeholder/trust-bypass tokeny; v receipts žádné sorryAx. |
| Pět Python skriptů | Úspěšná syntaktická kontrola. |
| Reprodukční `--dry-run --external-check` | Úspěšný plán 24 modulů, správné pořadí lokálních importů. |
| Skutečné spuštění reprodukce | Zastaveno chybějícím `lean`; žádný kernel replay. |
| Matematické kontrolní výpočty | SNF K=1…16, 8 Cramérových řádků, 24 konečných-U hodnot, nosiče L=1…9, konečné WordShape/no-run kontroly úspěšné. |
| `reviews/` | Pět recenzních zpráv R1a/R1b/R1c/R2a/R2b a README, všech šest souborů zahrnuto do manifestu; redakce citlivých údajů jsou dokumentovány. |

### 6.2 Přesná účetní shoda modulů

| Skupina pod `lean/` | Soubory | Řádky | Vztah k hlavním targetům |
|---|---:|---:|---|
| core | 8 | 5 670 | 103 hlavních |
| companion | 6 | 2 396 | 44 hlavních |
| support | 7 | 5 976 | Závislosti; nepočítají se jako další hlavní targety. |
| archive_linked | 6 | 972 | Mimo archive-free sadu. |
| checker_diagnostics | 3 | 87 | 4 diagnostické, mimo hlavních 147. |
| **Celkem** | **30** | **15 101** | **147 hlavních + 4 diagnostické** |

Čtrnáct hlavních modulů má dohromady 8 066 řádků. Clean runner má 24 modulů: 14 hlavních, 7 support a 3 diagnostické. Další dva Lean soubory v `tools/` nejsou součástí počtu třiceti pod `lean/`.

Součet historicky zaznamenaných velikostí exportů je přesně 2 870 657 457 B pro 11 hlavních exportů a 3 diagnostické exporty. Čtyři HumanCore moduly používají společný 21-targetový export. Surové několika-gigabajtové exporty nejsou v malém ZIPu; zde bylo ověřeno účetnictví a konzistence odkazů, nikoli znovu vytvořeny tyto exporty.

Pět běhů kontrolerů představuje tři uváděné kernelové linie a jeden sdílený exportní krok. Tento počet se nesmí převyprávět jako pět zcela nezávislých implementací celého ověřovacího řetězce.

### 6.3 Omezení, která integrita nemůže odstranit

SHA-256 dokazuje shodu bajtů vzhledem k dodanému manifestu. Nedokazuje autorství, externí časové razítko, pravdivost historických logů ani to, že zdroj byl skutečně přeložen deklarovanou binárkou. Strict JSON validita analogicky není sémantickým důkazem čísel či matematických tvrzení.

V tomto auditu nebyly zopakovány všechny původní FLINT/Arb experimenty, testy Frobeniových charakterů ani výpočet celého upstream DAGu. Jejich receipts byly syntakticky a strukturálně kontrolovány a vybrané hlavní numerické výsledky nezávisle přepočteny. Původní archive přibližně 94 GB a `dag_cache.npz` nejsou součástí ZIPu.

Nebyla nezávisle ověřena deklarovaná shoda se skutečným `git archive HEAD`, protože dodávka neobsahuje Git historii. Byla ověřena úplná shoda ZIPu s jeho manifestem a přiloženého PDF s PDF uvnitř ZIPu.

Opakovaný překlad PDF rovněž neproběhl: místní pdfLaTeX nemá formát `pdflatex.fmt` a Tectonic nemohl stáhnout chybějící bundle. To není diagnostika chyby LaTeXového zdroje. Dodané PDF bylo přímo vizuálně zkontrolováno.

## 7. Zbývající chyby a slabiny

### Critical: 0

Nenalezeno poškození releasu, skrytý placeholder v kontrolované sadě, rozporný hlavní důkaz ani doložené vydávání podmíněného závěru za nepodmíněnou RH v hlavním vymezení v4.

### Major: 0

V posouzených hlavních tvrzeních nebyla nalezena mezera vyžadující nový základní argument. Tento závěr nemění níže popsané meze exekuční evidence.

### Minor: sedm skupin oprav

#### M1 — Skutečná chyba relativních cest v Python harnessech

**Místo:** `tools/verify_lean5.py`, `resolve_bin` a `collect_pkg_libs`; `tools/reproduce_lean4.py`, `resolve_bin` a předávání cest externím nástrojům.

Nalezená relativní cesta k executable zůstane relativní. Následný subprocess přepne cwd do adresáře modulu, a tentýž řetězec pak označuje jinou nebo neexistující cestu. Příklad s `--lean-bin bin` byl nezávisle reprodukován na neškodném spustitelném stubu; absolutní cesta funguje. Obdobná slabina se týká explicitního relativního `--lean4export`, `--checker-bin` a ve `verify_lean5.py` také relativního `--packages-dir` v LEAN_PATH.

**Oprava:** jednorázově převést tyto cesty na absolutní při parsování/řešení argumentů. V `reproduce_lean4.py` je cesta k packages již normalizována; nepřepisovat zbytečně fungující část. Zdokumentovaný postup s absolutními cestami má funkční obchvat, proto Minor.

#### M2 — Upřesnění Kaczorowski–Pintz I–II

**Místo:** §1, §3 a souběžný popis v README.

Part I (1986), Theorem 1, s. 175, (2.2)–(2.3), již obsahuje mocninné intervaly a amplitudu oscilace. Charakteristika Part I pouze pomocí liminf počtu změn znaménka je příliš úzká. Rovněž není vhodné omezovat citovaný kontext na singularity ležící na dosažené hraniční přímce: prameny připouštějí nedosaženou abscisu. Part II rozšiřuje třídu singularit [P4–P5].

**Oprava:** upravit historickou větu a zachovat potřebné předpoklady o nereálných singularitách. Nepřebírat neomezenou verzi staré formulace: v původním Part I je vytištěno gamma_nu≥0, zatímco Part II má gamma_nu>0. Změna znaménka neplatí pro samotný kladný reálnopólový model. Nejde o chybu nového důkazu v4.

#### M3 — Gaussovský odstavec zaměňuje řádovou a little-o podmínku

**Místo:** §4, `paper/main.tex` kolem řádků 910–916.

Standardní Vinogradovovo h²/(2v)≫U není ekvivalentní v=o(W²/U). Při h srovnatelném s W odpovídá řádové horní mezi, zatímco little-o je silnější postačující volba.

**Oprava:** výslovně uvést h srovnatelné s W a jako silnou postačující volbu napsat h²/(vU)→∞, ekvivalentně v=o(W²/U). Nesdělovat obecnou nutnost této silnější podmínky. Formální scale lemmata tím nejsou dotčena.

#### M4 — Zachovat extremální kvantifikaci A3

**Místo:** prose §5.2, srovnání s `ClaudeAutopsy/A3Barrier.lean`, `growth_inequality_forces_m`.

Věta definuje konkrétní extremální Err a Gx. Výsledek m≥4x^{1/2−3epsilon} nelze bez tohoto určení vztáhnout na libovolnou menší skutečnou chybu.

**Oprava:** formulovat závěr jako bariéru uniformního odhadu pro přípustná extremální numerická data. Ponechat samostatný, silněji archivně specifický argument přes SizeWindows/RankVal. Formální algebra je správná.

#### M5 — Rozšířit existující Scope Erratum

**Místa:** historické komentáře v core/support, které stávající erratum ještě výslovně nepokrývá.

- `SelbergPositiveWindowRH.lean` označuje samotný pravostranný beznulový závěr jako „full GRH“, i když obecná symetrie nul patří do další věty.
- `SubPolynomialWindowRH.lean` má v jednom komentáři max(0,−t₀) místo max(0,t₀); samotný typ je správně.
- Tamtéž komentář o v=o(U) opomíjí další předpoklad potlačení prostorového chvostu.
- `CoreGeometricLemmas.lean` a `ZetaAnalyticEngine.lean` mají staré odhady počtu řádků; `ArchitectureSimplified.lean` má příliš širokou hlavičku o RH bez pojmenování explicitního supply vstupu.

**Oprava:** rozšířit erratum, pokud je cílem zachovat původní hashované zdroje. Již pokryté historické komentáře, například starý název `kappa_quadratic` nebo vynechaný engine v hlavičce HumanCore, nejsou znovu počítány jako nové otevřené nálezy.

#### M6 — Příloha B ještě neobsahuje doslovné úplné typy

Příloha se sama správně označuje jako soubor věrných matematických parafrází. Obsahové porovnání prošlo, včetně sekčních parametrů E a hLit, oken, symetrie a primitivity. Doslovný původní požadavek na přesné Lean signatury však dokončen není.

**Oprava:** k dalšímu skutečnému buildu přiložit strojově generované výpisy úplných headline typů a relevantních vstupních struktur, s dostatečným nastavením pretty-printeru pro implicitní argumenty. Nemá jít o ručně přepsanou další parafrázi.

#### M7 — Dokončení publikačního balíčku

V §6.3 zůstávají skutečná GitHub URL a Zenodo DOI nedoplněné; `CITATION.cff` rovněž potřebuje finální identifikátory. To je pro pre-deposit legitimní, ale původní požadavek na veřejně dostupný verzovaný artefakt se tím ještě neuzavírá.

**Oprava:** doplnit konečné odkazy, potom znovu vytvořit PDF a manifest. Připravit samostatný minimální TeX balíček pro submission a samostatný abstrakt do metadat. Přibližně 248 slov v PDF samo neověřuje arXiv limit 1 920 znaků metadat. Zpráva nestanovuje, že skutečně odeslaný abstrakt limit porušuje; takový formulář zatím nebyl dodán ani odeslán.

### Neprovedené exekuční kontroly — nezaměňovat s nalezenou chybou

**E1. Čistý nový Lean a external-checker replay.** Zůstává nedokončen. Příští běh by měl uchovat úplné příkazy, přesné verze a hashe binárek, nanoda konfiguraci, typy targetů a axiomové závislosti. Historický receipt HumanCore tiskne jen část jednotlivých axiomových seznamů; aktuální konfigurace runneru sama nedokazuje historické nastavení.

**E2. Překlad a běhová kontrola přesného `ReadonlyArchive_portable.c`.** Cleaned reference port nebyl přeložen ani na Windows, ani na POSIX. Dřívější producer-side Windows běh nedokazuje správnost právě této přepracované C verze. V4 to uvádí, a proto nevzniká nový rozpor v hlavních tvrzeních.

**E3. Reprodukce archivně závislých auditů a živého řezu.** Vyžaduje externí upstream archive, cache a pro živý řez chybějící konkrétní zdroje/diffy. Dodaný ZIP sám nestačí k nezávislé reprodukci celého tohoto experimentu. Jeho status musí zůstat „reported“.

Pro publikaci poctivě ohraničeného preprintu nejsou tyto výslovně uvedené meze samy nově objeveným matematickým Major nálezem. Pro silnější tvrzení „celý release byl nezávisle end-to-end reprodukován“ však představují skutečně neuzavřené požadavky.

## 8. Doporučení pro jednotlivé platformy

**Hexagon.** Doporučení se týká vhodnosti zveřejnění matematického preprintu. Hexagon je repozitář s kontrolou při přijetí, nikoli klasické časopisecké peer review. Jeho pravidla počítají s lidským autorem odpovědným za AI práci; samotné AI systémy nejsou autory. Lean zdroje patří do odkazovaného externího artefaktu, nikoli do matematického TeX uploadu. V4 má odpovídající rozlišení původu práce; zbývá konečná kompilace a odkazy [V1].

**GitHub + Zenodo.** Dodaný balík je obsahově vhodný pro verzované zveřejnění. DOI lze podle dokumentace Zenodo rezervovat ještě před publikací a vložit do souborů. Pro reprodukovatelnost se má citovat DOI konkrétní verze, nejen proměnlivý odkaz na nejnovější vydání [V4–V5]. Tato recenze nic nepublikuje a nevytváří DOI.

**arXiv.** Pro obsah studie dává smysl math.NT s případným cs.LO cross-listem; konečná kategorizace je na moderátorech. Při submission je nutné ověřit TeX výstup skutečného arXiv procesoru, délku metadat, případný endorsement a zachovat transparentní AI disclosure. To jsou standardní kroky submission, nikoli garance přijetí [V2–V3]. Samotný hlavní text musí stát na svých důkazech; předchozí AI verdikty tuto roli nemají.

## 9. Závěrečné recenzní stanovisko

V4 odstraňuje důvody původního MAJOR REVISION v jejich hlavním matematickém a epistemickém jádru. Zlepšení je podstatné: klasické předchůdce již odděluje od vlastní formalizace, rozepisuje dříve zkrácené analytické kroky, dokazuje all-K Smithův vzorec a omezuje interpretaci dekomprese i živého řezu.

**Doporučuji ACCEPT WITH MINOR REVISIONS pro všechny tři požadované publikační cesty.** Sedm uvedených skupin oprav je lokalizovaných a nevyžaduje přestavbu hlavních důkazů. Nová nezávislá kernelová certifikace se tímto doporučením netvrdí; byla by samostatným výsledkem budoucího skutečného replay.

## Primární a oficiální zdroje použité při auditu

Odkazy jsou uvedeny pro ověřitelnost; vlastní kontrolní výpočty a posouzení přiložených souborů jsou odděleny od externích pramenů. U Inghama byl ověřen originální list s Větou A a oficiální bibliografický záznam, ne úplný důkaz v celém historickém článku.

- **[P1] Moser (1953), §2, s. 246–248:** [originální PDF vydavatele](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8EEC5A032BCEA2A71CED8677D6574DBD/S0008414X00043911a.pdf/on_nonaveraging_sets_of_integers.pdf), DOI [10.4153/CJM-1953-027-0](https://doi.org/10.4153/CJM-1953-027-0).
- **[P2] Miller–Stanton, §7, Theorem 7, s. 15 autorského textu:** [autorské PDF](https://www-users.cse.umn.edu/~stant001/PAPERS/StantonMillerFinal.pdf), DOI [10.1007/s00605-017-1082-6](https://doi.org/10.1007/s00605-017-1082-6).
- **[P3] Ingham, Theorem A, s. 201:** [scan obsahující první stranu článku](https://matwbn.icm.edu.pl/ksiazki/aa/aa1/aa123.pdf); [oficiální záznam vydavatele](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/1/2/93180/a-note-on-the-distribution-of-primes), DOI [10.4064/aa-1-2-201-211](https://doi.org/10.4064/aa-1-2-201-211). Vydavatel vede svazek jako 1 (1935), s. 201–211; v4 tuto dataci svazku výslovně odlišuje od označení 1936.
- **[P4] Kaczorowski–Pintz I (1986), Theorem 1, s. 175:** [originální PDF v univerzitním archivu](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1986.Kaczorowski_1.pdf), DOI [10.1007/BF01949062](https://doi.org/10.1007/BF01949062).
- **[P5] Kaczorowski–Pintz II (1987), s. 441–442:** [originální PDF v univerzitním archivu](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1987.Kaczorowski_2.pdf), DOI [10.1007/BF01951008](https://doi.org/10.1007/BF01951008). Relevantní stránky byly staženy a vizuálně přečteny i přes timeout textového webového načítání.
- **[P6] Ruzsa (1993), Theorem 2.3, s. 263:** [primární článek](https://bibliotekanauki.pl/articles/1391676.pdf). Příslušné tvrzení se týká invariantních rovnic typu (l,1).
- **[P7] Kozma–Oravecz:** [autorský preprint](https://arxiv.org/pdf/math/0601021); [institucionální záznam s časopiseckými stranami 447–454](https://weizmann.elsevierpure.com/en/publications/on-the-gaps-between-zeros-of-trigonometric-polynomials/).
- **[V1] Hexagon:** [oficiální popis a pravidla](https://hexagonmath.org/about).
- **[V2] arXiv:** [moderace](https://info.arxiv.org/help/moderation/index.html), [endorsement](https://info.arxiv.org/help/endorsement.html).
- **[V3] arXiv:** [metadata a limit abstraktu](https://info.arxiv.org/help/prep.html), [TeX submission](https://info.arxiv.org/help/submit_tex.html).
- **[V4] Zenodo:** [rezervace DOI](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/).
- **[V5] Zenodo:** [verze a DOI konkrétního vydání](https://zenodo.org/help/versioning).

## Doprovodná auditní evidence

Samostatný balíček `Round2_Audit_Evidence_v4_2026-11-26.zip` obsahuje tuto zprávu, `release_integrity_audit.json`, `sections2_4_independent_checks.json`, samostatný matematický kontrolní skript a dostupné logy dry run / skutečného neúspěšného pokusu o Lean replay. Neobsahuje přebalený původní release ani kopie cizích historických článků. Pracovní poznámky dílčích kontrol nejsou dodatečnou kernelovou certifikací.
