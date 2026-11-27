# Recenze rukopisu – Five-Checker Machine-Verified Results on Alpöge’s RH Architecture
26. 11. 2026 · @Rob
Celkové hodnocení
Doporučení: před odesláním zásadně přepracovat formu, obsah nechat. Matematiku i čísla, která jsem přepočítal, jsem našel v pořádku. Problém není správnost, ale to, že recenzent v textu těžko najde, co je vlastně příspěvek.
Článek spojuje čtyři žánry: (i) Moserovu konstrukci s explicitní konstantou C = 12, (ii) lokalizovaný Landauův teorém pro pozitivní L-funkce, (iii) bariéry pro subpolynomiální okna a (iv) strukturální audit Alpögeho archivu včetně živých řezů. Části (i)–(iii) jsou podle vašich vlastních disclaimerů převážně formalizace známých výsledků. Část (iv) je zajímavá, ale z balíčku ji nelze reprodukovat.
Silné stránky: poctivé rozvrstvení tvrzení do tierů A/A*/B/C, explicitní vzdání se priority tam, kde patří, a vnitřní číselná konzistence napříč 11 tabulkami. To je nadprůměrné a v revizi by to mělo zůstat.
Rozsah recenze: četl jsem jen PDF (40 stran). Lean kód ani Zenodo balíček jsem nespouštěl, protože nebyly přiloženy. Důkazy jsem ručně prošel, numerické hodnoty přepočítal v Pythonu a klíčové reference ověřil online.
Co jsem ověřil
Všechno níže sedí, takže tyto části není potřeba věcně měnit. Výjimkou je jen formální zpřesnění u Theorem 2.3 (viz m1).
Místo v článku
Co jsem kontroloval
Výsledek
Thm 2.2
radix argument, identita jD = i(i−j)Σw², injektivita, odhad rozsahu
sedí
Thm 2.3
všechny odhady; stačí konstanta 6√3 ≈ 10,39, rezerva pokryje faktor 1/L
sedí, důkaz ale nezmiňuje √3
Thm 2.4, příklad K = 3
interpolační formule, (0,2,0) nelze zvednout, −X(X−4) funguje
sedí
Prop 2.5, Tab. 2
rozklad v Newtonově bázi; valuace, index, e(K) a (K−1)d pro K = 2–8
všech 28 hodnot sedí
Thm 3.3
oba řádky Mellinovy identity, rezidua −h/(ρ(ρ−1)), jednostranný Landauův krok
sedí
§3.1 Cramér
σ(1) = 160, σ_rate(1) = 58,413867, poměr 2,739076; σ(1/64) = 152 108,125, σ_rate = 67 426,443643, poměr 2,255912; limita 9/4
sedí na 6 desetinných míst
§3.1 Erlang, minimax
a_k ≤ 2/√k, α*(γ) = γ/(1+γ)
sedí
§4.3, Prop 4.2
identita pro 1 − P, mez (729/1024)^N/4, vzorec koeficientů, induktivní podmínky (1) a (2)
sedí
Thm 4.3, Cor 4.4
průměrování posuny, Stieltjesova sumace, všechny tři meze
sedí
Tab. 1, 6, 11
součty řádků a targetů (5 670 + 2 396 = 8 066; 103 + 44 = 147; celkem 15 420)
sedí
Tab. 8
145 listů = 18 singletonů + 42 konjunkcí, pilíře 23 + 12 + 9 + 8 + 8 (spočítáno ručně)
sedí
Tab. 4, 5, §5.1, §5.4
procenta, rozdíly −3 862 / −222 / −4 084, 0,323 %, 0,392 %, 869
sedí
§3.3 prvočísla
17 983 = π(200 000) − 1, 429 = π(3 000) − 1, 6 005 ≈ třetina
věrohodné
Reference: [Sutherlandův ověřovací web](https://math.mit.edu/~drew/grh/index.html) potvrzuje Lean 4.33.1 (819816b2), Mathlib 0df444a3 a 175 187 modulů. Potvrzuje také, že con-leche a con-ron z Lean v4.36.0 končí na reflexivním induktivním typu s kódem 2. [Alpögeho poznámka](https://alpo.ge/remark.pdf) má 4 strany, nemá název a uvádí spolupráci s Claude, jak píšete.
[Jaswal v2](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf) (21. 11. 2026) skutečně obsahuje Theorem 3.2 pro libovolné λ > 1. [Slijepčevićův preprint](https://hexagonmath.org/2611.00812v1) na Hexagonu existuje. Jeho abstrakt ale zmiňuje jen okna [Y, Y^{3/2}] a Proposition 2.2 jsem ověřit nemohl. Klasické reference [3]–[8], [10]–[23] a [26] jsou bibliograficky správně.
Hlavní připomínky
Nejdůležitější jsou M1, M4 a M5. Bez nich bude první reakce recenzenta pravděpodobně „není jasné, co je nové, a nejde to ověřit“.
M1 – Žánr a cílové místo. Jeden rukopis obsahuje čtyři různé články. Matematické části §2–§4 jsou podle vašich vlastních disclaimerů převážně formalizace známého (Moser, Kaczorowski–Pintz, Ingham, Kozma–Oravecz, Miller–Stanton), takže číselně-teoretický časopis uvidí málo nové matematiky. Formální venue (ITP, CPP, JAR, Annals of Formalized Mathematics) ocení §5–§6. Chce ale jinou strukturu: návrhová rozhodnutí, ukázky Lean kódu a poučení.
Návrh: rozdělit na (a) formalizačně-auditní článek (§5–§6, s §2–§3 jako případovými studiemi) a (b) krátkou matematickou poznámku k §4. Superoscilační konstrukce v Prop 4.2 a bariéry ve Thm 4.3 a Cor 4.4 jsou nejoriginálnější matematika v textu.
M2 – Čitelnost. Abstrakt je plný interních identifikátorů, které čtenář nezná: PrincipalSupply.hSup, NoRel, Λ_K, Chain II, P + F + cm, „806-byte dep“. První věta úvodu má přes 150 slov s vnořenými závorkami. SHA prefixy, velikosti binárek, časy běhů a názvy JSON souborů jsou v hlavním textu.
Archivní termíny (thick places, TextWord, PrimWord, ArcWord, Chain I/II, Case III, supply root) se používají bez definice. Text se také hodně opakuje: srovnání C = 12 vs. C = 32 je v abstraktu, §1.2, Tab. 1 a dvakrát v §2.2. Pasáže o Moserovi a Ruzsovi i o Kaczorowski–Pintz jsou téměř doslova dvakrát (§1.2 a §2.2, §1.2 a §3.1).
Návrh: abstrakt o 150–200 slovech matematickým jazykem (návrh níže). Provenienci přesunout do přílohy nebo README. Archivní termíny buď definovat v jednom odstavci, nebo vypustit.
M3 – Rámování názvu a „conditional full GRH“. Podmínka W_λ je podle Thm 3.1 pro ζ ekvivalentní RH. Formulace „conditional full GRH“ proto zní silněji, než jaký výsledek skutečně je. Text §5.3 to poctivě říká, abstrakt a název ne.
Název se „Riemann Hypothesis Architecture“ a „Machine-Verified“ se snadno špatně přečte, hlavně na sociálních sítích. Navrhuji střízlivý název a formulaci „window criteria equivalent to RH“. Místo „five-checker“ pište „three independent kernels (five runs)“, protože tak to v §6.1 sami vysvětlujete.
M4 – Reprodukovatelnost §5 (Tier A*). Jsou tu čtyři konkrétní mezery:
PrincipalSupply.hSup je definován ve vaší nezveřejněné projektové vrstvě. Celá §5 je o jeho kuželu, ale jeho Lean typ čtenář nikde nevidí. Doplňte ho do Tab. 10.
Audit JSONy živých řezů nevypisují typ closedRH, jen accepted: true. Zapište elaborovaný typ (nebo jeho hash) a #print axioms.
Znovupoužité .olean soubory se kontrolují jen podle existence a nenulové velikosti. Přidejte SHA manifest.
PrincipalDirect.lean se mezi fázemi mění a v balíčku není. Projektová vrstva je váš vlastní kód, takže ji zveřejněte i s patch diffy.
Doplňte také jednu větu k velikosti kužele. Kužel hSup má v externím prostředí 1 484 202 deklarací. [Sutherland](https://math.mit.edu/~drew/grh/index.html) uvádí, že con-leche u celého Alpögeho Main.lean akceptuje 1 468 418 deklarací. Čtenáře zarazi, že specializace ψ = 1 je větší než celý důkaz. Nejspíš jde o projektovou vrstvu, ale je potřeba to napsat.
M5 – Tier (A) bez nezávislého replay. §6.3 přiznává, že reproduce_lean4.py nikdy neběžel na čistém stroji. U článku, jehož hlavní tvrzení zní „machine-verified“, to recenzent zkusí jako první. Je to levné, tak to udělejte před odesláním a výsledek (čas, hashe exportů) uveďte v §6.3.
M6 – Význam řezů v §5. Redukce o 4 084 deklarací je 0,32 % kužele a text jí sám říká „methodological“. Recenzent se zeptá, co se z toho dozvídá. Nejsilnější nálezy jsou: dva Hironakovy listy jsou redundantní, Stickelbergerův obchvat při ψ = 1 přes deg = 1, mrtvá pole hypotéz a bariéra A3 (m ≥ 4x^{1/2−3ε}). Začněte jimi jako „findings about the archive“. Časy, pagefile a mapování souborů patří do přílohy.
M7 – AI provenience a pravidla arXivu. Článek uvádí, že žádný odstavec nenapsal člověk. arXiv v roce 2026 zpřesnil pravidla: za důkazy nezkontrolovaného výstupu AI hrozí roční suspendace ([CERN Courier](https://cerncourier.com/a/arxivs-one-strike-rule-on-ai/)). Patří sem například vymyšlené reference. Samotné použití AI zakázané není.
S klíčovým slovem „pure AI-generated research“ bude moderace text číst pozorně. Přidejte výslovné prohlášení, že jste text i reference prošel a nesete za ně odpovědnost. Ověřte AI politiku cílového časopisu. Tab. 7 s verdikty AI recenzentů („ACCEPT W/ MINOR REV.“) přesuňte do supplementu bez sloupce verdiktů, protože v hlavním textu působí jako signalizace přijetí.
M8 – Tvrzení o novosti. Rozšíření Kozma–Oravecz na reálné frekvence je doslova tentýž argument, takže ho nazvěte „direct adaptation“. Srovnání C = 12 se svědkem C = 32 v kódu archivu matematicky nic neříká. Srovnejte raději s literaturou: Behrend dává pro 3-AP exponent 2√(2 log 2)·√(log n) ≈ 2,35√(log n), zatímco při L = 2 máte 12√(log 2)·√(log n) ≈ 9,99√(log n). Pro obecné L je relevantní Ruzsa pro rovnice typu (ℓ, 1).
Drobné připomínky
m1, Thm 2.3. Krok „(2 + 3 + 1)AH ≤ 12√(log n log L)“ zamlčuje, že AH = √(H log n) ≤ √3·√(log n log L), protože H ≤ 3 log L. Mez je tedy 6√3 ≈ 10,39. Zbylých ≈ 1,6√(log n log L) pokryje log L, protože log n > 144 log L. Napište to explicitně.
m2, §4.1. Tvrzení „boundary series has mean zero since all its frequencies are nonzero“ využívá, že ζ nemá reálné nuly v (0, 1). Uveďte to.
m3, Lemma 3.2. Štítek „Tier (A) by dependency closure“ vysvětlete, například že lemma není exportovaný target, ale je v uzávěru.
m4, úod §2. „The ninth, GeneralizedWindowRH“ při 14 modulech mate. Přeformulujte.
m5, lean4export. Uvádíte verzi 3.1.0, Sutherland lean4export v4.33.0 (15f6055e). Upřesněte, zda 3.1.0 je verze nástroje, nebo formátu exportu, a doplňte commit.
m6, časy Stage 1. 139,43 + 279,0 + 382,7 + 399,3 = 1 200,4 s, ale celkem uvádíte 3 141,5 s. Vysvětlete zbylých zhruba 1 941 s.
m7, landmarky. Stage 2 má „+18 of 21“, ale jmenujete jen 17 (15 F, GaussManinTop.main, serreTateGoodReduction). Přidejte tabulku všech 27 landmarků se stavem v každé fázi.
m8, počty deklarací. Pro tentýž kořen uvádíte 1 264 848, 1 477 692 a 1 484 202 a k tomu 1 887 povrchových deklarací. Malá tabulka „co se kde počítá“ ušetří čtenáři hledání.
m9, Tab. 6. Sloupec Targets má u archive-linked hodnotu „19†“, která míchá jednotky (vytištěné teorémy, clustery, replay). Rozdělte ji nebo jednotku napište přímo do buňky.
m10, formát referencí. [1] spojuje Alpögeho poznámku s komunitním repozitářem, rozdělte je. Poznámky typu „volume dated 1935“ [8], „Springer publisher record 1906“ [15], „repository created 2020“ [2] a SHA prefix i velikost PDF u [9] do bibliografie nepatří. Provenienci přesuňte do přílohy.
m11, ještě ověřit. Slijepčević Prop. 2.2 (abstrakt zmiňuje jen [Y, Y^{3/2}]). Miller–Stanton „arXiv v1, §7, Theorem 7“: citujte časopiseckou verzi, číslování se může lišit. Dále čísla teorémů a stran u Kaczorowski–Pintz I/II a Kozma–Oravecz.
m12, Ingham v §4.1. Jedna závorka spojuje π(x) − li(x), ψ(x) − x a V(T) ≫ log T. Rozdělte, co dokázal Ingham a co Kaczorowski.
m13, produkční poznámky. Věty o „0 Overfull \hbox“, větvi pdfLaTeX a Windows pagefile patří do README. Před odesláním na arXiv ověřte, že se zdroj přeloží jejich toolchainem, protože Tectonic/XeTeX není výchozí.
m14, klíčová slova a poznámka pod čarou. „Pure AI-generated research“ jako klíčové slovo nahraďte popisem v sekci Provenance. Poznámka pod čarou na str. 1 téměř doslova opakuje §6.2, stačí jedna věta s odkazem.
m15, §2.1. „K of order at least 1/ε“ lze upřesnit: výpočet dává K + 1 ≥ 4/ε + 16.
Návrh abstraktu
Návrh má zhruba 170 slov a nepoužívá žádné interní identifikátory. Pokud článek podle M1 rozdělíte, ponechte jen příslušnou polovinu.
We audit the Lean 4 formalization of the Riemann Hypothesis announced by L. Alpöge in November 2026, specialized to the principal Dirichlet character, and present fourteen self-contained Lean 4 modules (about 8,000 lines, depending only on Mathlib) motivated by it. The modules formalize: (i) a fixed-base variant of Moser's sum-of-squares construction, giving sets of size at least (n/L)·exp(−12√(log n log L)) with no signed linear relation of height L; (ii) a localized one-sided Landau theorem for Dirichlet series with nonnegative coefficients and a pole of arbitrary order, yielding window criteria that are equivalent to RH for ζ and, with the functional equation, imply GRH for several abelian products such as ζ(s)L(s, χ₋₄); and (iii) barriers for sub-polynomial windows, including the bound W < π Σ 1/λⱼ for nonnegative trigonometric polynomials and a superoscillation construction showing that one-sided bounds on such windows do not control the singularities of general Laplace transforms. Every module is checked by three independent kernels. On the archive side, we map the 1.26-million-declaration dependency cone, identify dead hypothesis fields and two redundant uses of resolution of singularities, and report rebuilds with them removed.
Konstrukce v Prop 4.2 je Tier (C), tedy ruční důkaz s formalizovanými klíčovými odhady. Pokud ji v abstraktu ponecháte, doplňte do textu jasné označení, která část je formalizovaná.
Checklist před odesláním
Položky jsou seřazené podle toho, jak moc ovlivní první dojem recenzenta.
Zvolit cílové místo a podle něj rozhodnout o rozdělení článku (M1)
Pustit reproduce_lean4.py --external-check na čistém stroji a výsledek uvést v §6.3 (M5)
Zveřejnit projektovou vrstvu a patch diffy, nebo zmírnit tvrzení o živých řezech v abstraktu (M4)
Do receiptů zapsat typ closedRH a #print axioms a přidat SHA manifest .olean souborů (M4)
Doplnit Lean typ PrincipalSupply.hSup do Tab. 10 a vysvětlit velikost jeho kužele (M4)
Přepsat název, abstrakt a první odstavec úvodu bez interních identifikátorů (M2, M3)
Přesunout SHA prefixy, časy, velikosti binárek a Tab. 7 do přílohy nebo supplementu (M2, M7)
Přidat prohlášení o odpovědnosti autora a ověřit AI politiku cílového časopisu (M7)
Ručně ověřit zbývající reference z m11 (M7)
Přeformulovat tvrzení o novosti u Kozma–Oravecz a srovnání C = 12 (M8)
Odstranit duplicitní pasáže v §1.2, §2.2 a §3.1 (M2)
Opravit drobnosti m1–m15
Zdroje
[A. V. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis](https://math.mit.edu/~drew/grh/index.html)
[L. Alpöge, untitled note](https://alpo.ge/remark.pdf)
[M. Jaswal, The Riemann hypothesis for Dirichlet L-functions \[after Levent Alpöge\], v2](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf)
[S. Slijepčević, Outline of Alpöge’s proof of the generalised Riemann hypothesis (Hexagon)](https://hexagonmath.org/2611.00812v1)
[CERN Courier, arXiv’s one-strike rule on AI (23. 7. 2026)](https://cerncourier.com/a/arxivs-one-strike-rule-on-ai/)
