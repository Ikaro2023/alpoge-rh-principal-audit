# Recenze rukopisu

**Rukopis:** Five-Checker Machine-Verified Results on Alpöge’s Riemann Hypothesis Architecture: Sphere-Free Behrend Sets, Positive L-Function Windows, Sub-Polynomial Barriers, and Structural Decompression  
**Autor rukopisu:** Robert Kadlec  
**Posuzovaná verze:** main(2).pdf, 28 stran, 26. listopadu 2026  
**Datum recenze:** 26. listopadu 2026  
**Doporučení:** Zásadní revize před přijetím k publikaci (major revision).

> Tento soubor obsahuje úplný text recenze z předchozí odpovědi. Citace byly převedeny na přenosné Markdownové odkazy; seznam zdrojů je na konci dokumentu.

**Můj verdikt: rukopis obsahuje matematicky solidní materiál a má hodnotu jako studie formalizace a struktury důkazu. V současné podobě bych ale doporučil zásadní revizi před přijetím k publikaci — především kvůli vymezení originality, doložení formálních artefaktů a významu deklarované „dekomprese“.**

Nejpodstatnější zjištění je konkrétní: **konstrukce založená na uložení součtu čtverců do vyšších číslic má velmi blízkého předchůdce u Lea Mosera z roku 1953, který v bibliografii chybí.** Dále jsem našel dvě nesprávné číselné aproximace. Naopak v kontrolovaných důkazech hlavních vět jsem nenašel chybu, která by je vyvracela.

Podkladem recenze je 28stránková verze `main(2).pdf` z 26. listopadu 2026 *(private account-scoped ChatGPT file link redacted prior to public archiving)*.

Přečetl jsem celý text, zkontroloval klíčové matematické kroky, přepočítal vybrané hodnoty a porovnal zásadní tvrzení s původní literaturou. **K dispozici jsem měl PDF, nikoli vlastní zdrojový balík článku. Úspěšné běhy 147 vybraných Lean cílů proto hodnotím jako tvrzení autora; v této recenzi jsem je znovu nespouštěl.**

## 1. Celkové hodnocení: kde je skutečná hodnota práce

Článek spojuje několik druhů příspěvků, které je potřeba posuzovat různými měřítky.

| Část rukopisu | Hodnocení | Hlavní omezení |
|---|---|---|
| Konstrukce množin splňujících signed `NoRel` | Čitelný a přesvědčivý důkaz; užitečná explicitní varianta | Základní kvadratické kódování má přímého historického předchůdce |
| Interpolace pro $K$ ideálů a překážka při $K=3$ | Korektní algebraická infrastruktura a názorný příklad | Samotné argumenty jsou převážně elementární; návaznost na hlavní aritmetickou konstrukci zůstává otevřená |
| Lokalizovaný Landauův přenos a `PositiveLFunctionData` | Dobře vymezené předpoklady a prakticky použitelná formalizační architektura | Obecný analytický mechanismus navazuje na známé výsledky; potřebná okna nejsou nově zkonstruována |
| Subpolynomiální okna a spektrální překážky | Zajímavé rozlišení případů a užitečné dílčí výsledky | Některé závěry platí jen pro určitý model nebo typ spektra |
| Audit závislostí a skutečně přeložený řez | Potenciálně hodnotný příspěvek k práci s rozsáhlými formálními důkazy | Grafová dosažitelnost, logická nutnost a matematické vysvětlení jsou odlišné věci |
| Ověřování několika kontrolery | Silná stránka, pokud je plně reprodukovatelné | Z PDF samotného nelze potvrdit shodu formulací, zdrojů a zaznamenaných kontrol |

**Nejsilnější obhajitelná charakteristika článku je podle mě tato:** soubor samostatných formalizovaných konstrukcí a kritérií, doplněný pečlivým auditem určité specializace velkého důkazového archivu.

Naopak z předloženého textu zatím nevyplývá:

- zásadně nový obecný princip konstrukce hustých množin bez krátkých lineárních vztahů;
- nový nepodmíněný důkaz GRH pro uvedené produkty;
- nahrazení milionového aritmetického jádra krátkým vysvětlujícím důkazem;
- obecné vyřešení problému subpolynomiálních oken.

Rukopis většinu těchto omezení výslovně přiznává. To oceňuji. **Úkolem revize proto není přidat další drobná upozornění, ale promítnout tato omezení do hlavního sdělení a hodnocení originality.**

---

## 2. Nejdůležitější problém originality: chybí Moserova práce

### Kde je problém

V §2.2, na stranách 6–7, používáte konstrukci

$$
s(a)=\sum_{m<r}a_mB^m+
\left(\sum_{m<r}a_m^2\right)B^r.
$$

Její podstatou je, že součet čtverců souřadnic uložíte do horního koeficientu. Nepřítomnost přenosů mezi nižšími číslicemi převede zakázaný vztah na souřadnicové rovnosti a kvadratická identita následně vynutí shodu bodů.

**Velmi blízký mechanismus už obsahuje Leo Moser, *On Non-Averaging Sets of Integers*, Canadian Journal of Mathematics 5 (1953), 245–252.** V §2 ukládá součet čtverců dolních digitových bloků do horních bloků, vyloučení aritmetické posloupnosti dokazuje kvadratickou identitou a získává odpovídající hustotu bez výběru nejpočetnější sféry. Jde o přímou obsahovou příbuznost. [Zdroj 1: Moser](https://doi.org/10.4153/CJM-1953-027-0).

### Co z toho plyne pro váš článek

**Samotné „odstranění sféry pomocí horního kvadratického digitového bloku“ nelze bezpečně prezentovat jako nový základní nápad.**

Vlastní přínos může spočívat v přesné kombinaci:

- konečné konstrukce v pevné bázi $B=4Ld$;
- podmínky se všemi přípustnými kladnými i zápornými koeficienty;
- explicitního odhadu s $C=12$, včetně okrajových případů;
- formalizace v Lean;
- přizpůsobení konkrétnímu rozhraní auditovaného archivu.

Ani u této kombinace však samotné srovnání s jedním předchůdcem ještě nezakládá úplný důkaz literární priority. Doporučuji konstrukci označit jako **variantu Moserovy kvadratické digitové konstrukce** a potom přesně formulovat, co navíc dokazuje vaše věta.

Také srovnání $C=12$ proti $C=32$ musí zůstat srovnáním se **svědkem v konkrétním archivu**. Není automaticky srovnáním s nejlepšími známými konstantami v aditivní kombinatorice. Zvlášť zde záleží na tom, že signed `NoRel` je silnější podmínka než pouhá nepřítomnost tříčlenné aritmetické posloupnosti.

**Tuto opravu považuji za nezbytnou před publikací.** Nemění platnost konstrukce, ale podstatně mění způsob, jakým se má hodnotit její novost.

---

## 3. Matematické důkazy: co při kontrole obstálo

### 3.1 Věty 2.1–2.3: digitové kódování a hustota

Zde je text přesvědčivý.

U lemmatu o zápisu v bázi $B$ je správné, že horní koeficient nemusí být omezen. Postupné redukce modulo $B$ vynulují dolní koeficienty a nakonec i horní člen.

Ve větě 2.2 fungují všechny klíčové kroky:

$$
|ju_m-iw_m|\le 2L(d-1)<B/2
$$

umožní použít radixové lemma a získat souřadnicový vztah $ju=iw$. Následující identita

$$
jD=i(i-j)\sum_m w_m^2
$$

je správná. Protože $i\ne0$ a $i\ne j$, musí být $w=0$, což je spor s různými body.

Také důkaz věty 2.3 je konzistentní. Parametry zajišťují potřebnou rezervu pro zaokrouhlení a odhad velikosti množiny. Konstanta 12 je konzervativní, ale z vytištěných nerovností skutečně plyne.

**Závěr:** tato část nepotřebuje opravu důkazu; potřebuje opravu literárního zasazení.

### 3.2 Věta 2.4 a překážka pro tři ideály

Konstrukce

$$
E_i=\prod_{j\ne i}v_{ij},
\qquad
f=\sum_i c_iE_i
$$

správně dává požadované současné kongruence. Výsledná ztráta $\varpi^{(K-1)d}$ odpovídá argumentu.

Příklad s ideály

$$
(X),\qquad(X-2),\qquad(X-4)
$$

a hodnotami $(0,2,0)$ je také správný: párové podmínky jsou splněny, ale interpolující polynom by musel být dělitelný $X(X-4)$, takže jeho hodnota v bodě 2 by byla dělitelná čtyřmi. Zdvojený vektor už interpoluje $-X(X-4)$.

Je to dobrý příklad rozdílu mezi párovou a globální kompatibilitou. **Jeho význam bych stavěl na názornosti a využitelnosti ve formalizaci, nikoli na tvrzení o zásadně nové algebraické překážce.**

### 3.3 Mellinova identita ve větě 3.2

Nezávislý přepočet potvrzuje

$$
\int_0^\infty
\left(\frac{e^u}{n}-1\right)_+e^{-su}\,du
=
\frac{n^{-s}}{s(s-1)}.
$$

Pro uvedené centrování proto skutečně dostáváme

$$
s(s-1)\Phi_D(s)
=
-\frac{L'(s)}{L(s)}
-\frac{m}{s-1}-m+(m+\gamma_D)s
=
-\frac{H'(s)}{H(s)}+s\gamma_D+m(s-1).
$$

Souhlasí i reziduum u nuly $\rho$ násobnosti $h$:

$$
-\frac{h}{\rho(\rho-1)}.
$$

Pro reálnou nulu v intervalu $(0,1)$ je kladné, jak argument potřebuje.

Kritický analytický přenos je však na straně 10 podán jen stručným náčrtem. **Pro matematický článek bych doplnil přesné pomocné lemma o výběru centra a nejbližšího pólu a odhad zbytku.** Právě zde je větší důkazová náročnost než v samotné Mellinově identitě.

### 3.4 Produkty a podmíněná GRH

Tato část je vymezena poctivě. Při násobení se správně sčítají logaritmické derivace, řády pólů, příslušné konstanty i centrované součty. Pro kvadratické charaktery je pozitivita vah

$$
\Lambda(n)(1+\chi(n))\ge0
$$

v pořádku. U delších seznamů charakterů správně vyžadujete samostatnou kontrolu součtu vah, včetně ramifikovaných argumentů.

Oceňuji zejména rozlišení mezi:

- nepodmíněným sestavením analytického záznamu;
- předpokladem existence kofinálních oken;
- závěrem o nulách po doplnění tohoto předpokladu.

**Nepodmíněné sestavení `PositiveLFunctionData` není nepodmíněný důkaz GRH. Text tento rozdíl skutečně zachovává.**

### 3.5 Věty 4.1 a 4.2

Oba vytištěné argumenty jsou správné.

U téměř periodicity funguje konečné rozdělení fází, odříznutí absolutně konvergentního ocasu i odvození kladných výkyvů s omezenými mezerami.

U posunového průměrování operátory

$$
A_jf(t)=\frac{f(t)+f(t+\pi/\lambda_j)}2
$$

postupně odstraní jednotlivé frekvence. Pokud by všechny posuny zůstaly v nezáporném intervalu, kladný příspěvek počáteční hodnoty by dal spor. Mez

$$
W<\pi\sum_j\frac1{\lambda_j}
$$

tedy z uvedených předpokladů plyne.

---

## 4. Konkrétní početní chyba na straně 9 — a přesnější oprava

V §3.1 uvádíte přibližné poměry formálního Chernoffova parametru k Cramérovu prahu. **Dvě uvedené hodnoty neodpovídají vytištěnému kritériu.**

Pro

$$
J(t)=t-1-\log t,
$$

$$
t_-=\frac{1-2/\sigma}{1+\delta/2},
\qquad
t_+=(1+\delta)t_-
$$

a podmínku

$$
\min\{J(t_-),J(t_+)\}
\ge \log\frac{\sigma}{\sigma-2}
$$

vychází:

| $\delta$ | Formální parametr $\sigma$ | Práh podle vytištěného kritéria | Správný poměr | Poměr v rukopisu |
|---|---:|---:|---:|---:|
| $1$ | $160$ | $58{,}413866675$ | $2{,}739075653$ | $2{,}735$ |
| $1/64$ | $152\,108{,}125$ | $67\,426{,}443643052$ | $2{,}255912025$ | $2{,}253$ |

Výpočet jsem ověřil s vysokou přesností. **Vedoucí asymptotika $16/\delta^2$ a limita poměru $9/4$ zůstávají správné.** Jde o lokální numerický nesoulad, nikoli o vyvrácení hlavní věty.

Navíc lze tuto pasáž zpřesnit bez numerického hledání kořene. Položme

$$
a_-=\frac1{1+\delta/2},
\qquad
a_+=\frac{1+\delta}{1+\delta/2}.
$$

Pro $t=a(1-2/\sigma)$ platí přesná identita

$$
J(t)-\log\frac{\sigma}{\sigma-2}
=
J(a)-\frac{2a}{\sigma}.
$$

Hranice uvedeného kritéria je tedy

$$
\boxed{
\sigma_{\mathrm{rate}}(\delta)=
\max\left\{
\frac{2a_-}{J(a_-)},
\frac{2a_+}{J(a_+)}
\right\}.
}
$$

**Doporučuji nahradit numericky hledaný práh tímto uzavřeným výrazem.** Je přehlednější a umožní snadno kontrolovat uložené výpočetní záznamy.

Je ovšem nutné zachovat význam výsledku: jde o přesnou hranici **vytištěného asymptotického kritéria pro zvolené centrování**. Není to automaticky optimální konstanta konečného odhadu platného pro všechna $U\ge1$.

---

## 5. „Dekomprese“ zatím vysvětluje rozhraní, nikoli celé aritmetické jádro

Tohle je podle mě druhá nejdůležitější obsahová otázka po Moserově předchůdci.

### 5.1 Co článek skutečně dosahuje

§5.3 a Remark 5.1 otevřeně uvádějí, že:

- katalog 60 polí není v čisté vrstvě skutečně využíván k provedení hlavního aritmetického důkazu;
- `hLit` je v příslušných konstrukcích předán neprůhledně nebo ignorován;
- archivní napojení využívá již existující `windows_constant_one`;
- `FamPSkel` předpokládá `PrincipalWindowsCert`;
- milionové vnitřní jádro se v tomto balíku znovu nedokazuje.

**To samo není logická chyba.** Je to legitimní abstrakce. Ukazuje, jak na sebe části důkazu navazují a jaké rozhraní potřebují.

Ale krátký důkaz skládající devět podmíněných vstupů nevysvětluje, proč těch devět vstupů platí. A katalog názvů klasických vět nenahrazuje matematický argument, který je propojuje.

Proto bych rozlišoval tři dosažené cíle:

1. **Mapa struktury:** co na čem závisí.
2. **Zjednodušení rozhraní:** jak složit závěr z menšího počtu explicitních předpokladů.
3. **Matematické vysvětlení:** proč jsou tyto předpoklady splněny a kde vzniká rozhodující odhad.

První dva cíle rukopis plní podstatně lépe než třetí. **Právě tak by měl být jeho přínos popsán.**

### 5.2 Katalog potřebuje kontrolu matematického významu

V příloze A není dostatečné připojit k Lean identifikátoru známé jméno teorie. Je potřeba doložit vztah mezi přesným typem deklarace a klasickou větou.

Konkrétní příklad: položka **T3_01** označuje `recTExists` jako „Local Langlands for $GL_n$“. Jaswalova analýza přitom výslovně rozlišuje tento slabší archivní objekt od plné lokální Langlandsovy korespondence; upozorňuje, že některé třídy reprezentací mohou dostávat náhradní parametry splňující jen požadované omezené zákony. Tento rozdíl musí katalog vysvětlit. [Zdroj 2: Jaswal, zejména s. 3 a 40–42](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf).

Neříkám tím, že je archivní důkaz chybný. **Říkám, že nadpis katalogové položky může slibovat silnější matematický obsah, než má příslušné rozhraní.**

Pro významné položky bych doplnil:

| Položka | Co má čtenář zjistit |
|---|---|
| Přesná archivní deklarace | Jaké má objekty, předpoklady a závěr |
| Klasický protějšek | Přesná věta a bibliografický odkaz |
| Vztah obou formulací | Ekvivalence, speciální případ, slabší důsledek nebo jen tematická podobnost |
| Použití v důkazu | Která část jejího obsahu se skutečně využívá |

Taková tabulka by byla pro slibované lidské porozumění mnohem hodnotnější než další zpřesnění počtu uzlů.

### 5.3 Rozsah skutečně provedeného zjednodušení

Rozdíl mezi uvedeným výchozím počtem a živým řezem je 869 deklarací, přibližně **0,069 %** výchozího počtu. Sám rukopis navíc vysvětluje, že rozdíl zahrnuje i klasifikační predikát, takže jej nelze celý vydávat za čistou úsporu způsobenou řezem.

Simulovaný řez 3 751 deklarací představuje přibližně **0,297 %** výchozího počtu.

To může být metodicky cenný výsledek — zvlášť pokud ukazuje, jak bezpečně odstranit konkrétní závislosti a stále dojít až k cílové větě. **Čísla však zatím nedokládají rozsáhlé zmenšení celého důkazu.**

Silnější argument pro význam této části by byl konkrétní příklad, kdy odstranění závislosti zpřístupní matematické porozumění, zmenší nutnou vstupní teorii nebo významně zlevní ověřování.

---

## 6. Reprodukovatelnost: dobrá evidence musí být také dostupná

Rukopis věnuje značný prostor hashům, počtům deklarací, výstupům kontrolerů a rozdělení ověřovacích režimů. To je vhodné pro článek, jehož přínos stojí na formální verifikaci.

**V předloženém PDF ale není jednoznačný odkaz na vlastní vydaný balík — konkrétní URL repozitáře, identifikátor vydání nebo DOI.** §6.3 hovoří o připravené verzi 1.0.0. Z textu se mi nepodařilo identifikovat dostupný balík, na kterém bych mohl kontroly zopakovat.

To není důkaz, že soubory neexistují. Je to překážka nezávislé recenze.

Před publikací bych požadoval alespoň:

- trvalý odkaz na přesnou verzi zdrojů odpovídající PDF;
- přesné verze a zdrojové revize kontrolerů, nejen hashe binárních souborů;
- reprodukční postup od čistého prostředí;
- seznam hlavních matematických tvrzení s jejich úplnými Lean typy a předpoklady;
- jednoznačné přiřazení tvrzení k exportům a ověřovacím záznamům;
- postup obnovy nezahrnutých velkých dat, pokud jsou nutná k reprodukci auditu.

Velké exporty nemusí být všechny přímo přiloženy. Musí však být jasné, jak je znovu vytvořit a jak poznat, že vznikl odpovídající artefakt.

### Co je na současném popisu správně

Rozlišení **pěti běhů a tří linií kontrolerů** je podstatně přesnější než tvrzení o pěti zcela nezávislých jádrech. Stejně tak je správně odděleno ověřování čistých modulů od kontrol závislých na důvěryhodných archivních importech.

Veřejné ověřovací záznamy původního Alpögeho archivu skutečně uvádějí rozsáhlé kompilace, přehrání důkazů i porovnání cílových formulací. **Tyto výsledky se však vztahují k příslušnému původnímu artefaktu; samy nepotvrzují nové soubory tohoto článku.** [Zdroj 3: Sutherland, veřejné ověřovací záznamy](https://math.mit.edu/~drew/grh/).

### Zpřesnění poznámky o nepodporovaném induktivním typu

Popis omezení testovaných sestavení `con-leche` a `con-ron` je užitečný. Veřejný ověřovací záznam ale zároveň uvádí, že starší přibalené verze tento případ odmítly zpracovat, zatímco novější sestavení ze zdrojového repozitáře jej podporovala. Doporučuji tento kontext výslovně doplnit a reproduktor prezentovat jako charakteristiku přesných testovaných verzí. [Zdroj 3: ověřovací záznamy, řádek o starších sestaveních con-leche a con-ron](https://math.mit.edu/~drew/grh/).

---

## 7. Dvě konkrétní možnosti, jak matematický obsah posílit

### 7.1 Smithův vzorec lze dokázat pro všechna $K$

Tabulka 2 uvádí empirickou shodu do $K=8$. Pro uzly $x_i=2i$ však platí obecně

$$
\boxed{
a_j=j+v_2(j!),\qquad 0\le j<K,
}
$$

a tedy

$$
\boxed{
e(K)=(K-1)+v_2((K-1)!).
}
$$

Krátký důkaz používá Newtonovu bázi

$$
P_j(X)=\prod_{m=0}^{j-1}(X-2m).
$$

Tyto polynomy jsou monické, takže změna báze je unimodulární. Přitom

$$
P_j(2i)=2^j j!\binom{i}{j}.
$$

Evaluační matice je proto součinem Pascalovy unimodulární matice a diagonály

$$
\operatorname{diag}(2^j j!)_{j=0}^{K-1}.
$$

Diagonální členy se postupně dělí, takže jde o Smithovu formu.

Pro formální řady se obraz nezvětší: jejich hodnoty jsou limitami hodnot polynomiálních částečných součtů, zatímco polynomiální evaluační mřížka je uzavřená.

**Tím lze nahradit omezenou výpočetní tabulku obecnou větou.** Nejde však o nový objev: stejný výsledek plyne ze specializace obecnější věty Millera a Stantona, *Orthogonal polynomials and Smith normal form*, §7, Theorem 7. [Zdroj 4: Miller–Stanton](https://arxiv.org/pdf/1704.03539).

Do Tier (A) by tento obecný výsledek patřil až po skutečné formalizaci. Už jako řádně citovaný krátký důkaz ale článek zlepší.

### 7.2 Z vlastní věty 4.2 plyne i multipásmová mez $O((\log U)^2)$

Tohle je další odvození, které může zpřesnit závěrečné otevřené otázky. **Netvrdím zde jeho literární prioritu.**

Uvažujme konečný trigonometrický polynom s různými kladnými frekvencemi

$$
q_0\le\lambda_j\le T,
\qquad q_0>0,
$$

a stejnoměrným počítacím odhadem

$$
N(t)=\#\{j:\lambda_j\le t\}
\le C_0t\log(et/q_0).
$$

Parciální sumace dává

$$
\sum_j\frac1{\lambda_j}
=
\frac{N(T)}T+
\int_{q_0}^{T}\frac{N(t)}{t^2}\,dt.
$$

Pro $H=\log(T/q_0)$ tedy

$$
\sum_j\frac1{\lambda_j}
\le
C_0\left(1+2H+\frac{H^2}{2}\right).
$$

Dosazením do věty 4.2 získáme pro nezáporné okno s kladným levým koncem

$$
W<
\pi C_0\left(1+2H+\frac{H^2}{2}\right).
$$

Pokud navíc $T/q_0\le U^A$, kde $A$ je pevné, potom

$$
\boxed{
W<
\pi C_0\left(
1+2A\log U+\frac{A^2}{2}(\log U)^2
\right).
}
$$

Výhoda: **není potřeba jedno pásmo s pevným poměrem horní a dolní frekvence.** Výsledek pokrývá více pásem za cenu slabšího řádu $(\log U)^2$.

Omezení je zásadní: jde o konečný trigonometrický polynom s konstantními koeficienty. U skutečného součtu přes nuly s různými reálnými částmi se po jedné exponenciální normalizaci amplitudy stále mění s $u$. Tento argument tedy neřeší obecný případ nedosaženého suprema.

Přesto by vhodně doplnil článek: ukazuje, že mimo jediné relativní pásmo lze získat alespoň částečnou obecnou bariéru.

---

## 8. Co doplnit v literatuře a kde zachovat opatrnost

### Lokalizované oscilace

Přiznání priority obecného $\lambda>1$ Jaswalovi a Slijepčevićovi je správné. Jaswalova věta 3.2 tento parametr skutečně obsahuje. [Zdroj 2: Jaswal, Theorem 3.2](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf).

Doplnil bych ale také Kaczorowski–Pintz, *Oscillatory properties of arithmetical functions. I* (1986). Jejich výsledky o změnách znaménka v intervalech $[Y^{1-\varepsilon},Y]$ jsou bezprostředně relevantní ke zdejším mocninným oknům. Je třeba porovnat přesné předpoklady; netvrdím, že jejich věta automaticky nahrazuje všechny vaše formulace. [Zdroj 5: Kaczorowski–Pintz](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1986.Kaczorowski_1.pdf).

### Posunové průměrování

Vztah ke Kozmovi a Oraveczovi je nyní popsán rozumně. Jejich původní práce již obsahuje mechanismus půlperiodových posunů a reciprokého součtu frekvencí. Přechod k reálným frekvencím je přirozené rozšíření tohoto mechanismu; hlavní přínos vaší verze bych hledal ve formalizaci, přesné formulaci a aplikaci. [Zdroj 6: Kozma–Oravecz](https://arxiv.org/pdf/math/0601021).

V referenci [6] rukopisu je přitom konkrétní bibliografická chyba: **správné stránky jsou 447–454, nikoli 477–480.** [Zdroj 7: institucionální bibliografický záznam](https://weizmann.elsevierpure.com/en/publications/on-the-gaps-between-zeros-of-trigonometric-polynomials/).

### Subpolynomiální okna

V této části bych zachoval tři současná omezení velmi viditelně:

- Konstanta $L$ u téměř periodicity závisí na konkrétním hraničním spektru.
- Gaussovský práh $\beta=1/2$ je výsledkem určitého škálovacího modelu, nikoli obecným prahem platnosti RH.
- Laplaceovy protimodely se správným řádem počtu pólů nejsou protimodely se všemi aritmetickými vlastnostmi zeta funkce.

Poslední bod rukopis správně přiznává. Počet pólů a reciproká součtovatelnost neurčují správná rezidua, Eulerův součin ani funkcionální symetrii.

### Nekonečná superoscilační konstrukce

Zde bych doplnil plnější důkaz. Odstavec s volbou „dostatečně pozdního $U_n$“ současně zajišťuje dominanci nového bloku, malost na starších oknech, zachování znamének po přidání budoucích bloků, globální růstový odhad a lokálně normální konvergenci transformací.

**Nenašel jsem v tom rozpor, ale na významný neformalizovaný výsledek je tento krok příliš stlačený.** Samostatné lemma s explicitními indukčními nerovnostmi by výrazně zvýšilo přesvědčivost.

---

## 9. Redakční úpravy a pořadí další práce

Abstrakt je příliš zatížen technickými metrikami. Přesahuje na druhou stranu a čtenář v něm dostává počty deklarací, názvy modulů, genealogii kontrolerů, diagnostické výjimky i otevřené problémy dříve, než se zorientuje v hlavním výsledku.

Doporučuji jej zkrátit přibližně na 200–300 slov a postavit na čtyřech otázkách: jaký problém řešíte, co přesně dokazujete, jaký je vlastní příspěvek a co zůstává otevřené. Počty řádků, velikosti exportů, binární hashe a historie interních oprav patří do ověřovací části a příloh.

Podobně bych z hlavního textu zkrátil historii interních AI recenzí. Transparentní popis původu práce je vhodný. Počty dřívějších nálezů a prohlášení, že byly všechny vyřešeny, však mají pro čtenáře menší hodnotu než dostupná konečná tvrzení, důkazy a reprodukční postup.

### Doporučené priority

| Priorita | Úprava | Důvod |
|---|---|---|
| **Nutné** | Doplnit Mosera a přepsat vymezení originality §2.2 | Přímý předchůdce hlavního konstrukčního mechanismu |
| **Nutné** | Uvést dostupný vlastní artefakt s přesnou verzí | Bez něj nelze nezávisle posoudit hlavní formalizační tvrzení |
| **Nutné** | Zpřesnit význam katalogu a „dekomprese“ | Rozhraní a graf závislostí ještě nejsou vysvětlením aritmetického jádra |
| **Nutné** | Opravit Cramérovy poměry a bibliografii [6] | Konkrétní ověřené chyby |
| **Výrazně doporučené** | Doplnit přesné srovnání s klasickými oscilacemi | Přesvědčivější vymezení analytické novosti |
| **Výrazně doporučené** | Rozepsat klíčové neformalizované analytické kroky | Čtenář musí mít možnost zkontrolovat i Tier (C) |
| **Užitečné posílení** | Dokázat Smithův vzorec pro všechna $K$ | Obecný výsledek místo tabulky konečných experimentů |
| **Užitečné posílení** | Přidat multipásmový důsledek $O((\log U)^2)$ | Přesnější vymezení zbývající spektrální překážky |

## Závěrečné publikační doporučení

**Jako recenzent bych doporučil „major revision“ a nové posouzení po úpravách.** Důvodem není nalezené selhání hlavních matematických důkazů. Důvodem je, že zatím není dostatečně přesně odděleno, co je nový matematický výsledek, co je adaptace klasického argumentu, co je nová formalizace a co je audit konkrétního softwarového artefaktu.

Pro práci o formalizované matematice a analýze rozsáhlých důkazů je zde podstatný potenciál. Pro prezentaci jako zásadního nového výsledku v analytické teorii čísel zatím vymezení originality nestačí.

**Největší přínos další revize podle mě přinese přesnější identifikace vlastního výsledku, doplnění chybějící literatury a zpřístupnění ověřitelného balíku.** Přidání dalších modulů nebo dalších tisíců ověřených deklarací by samo tyto tři otázky nevyřešilo.

---

## Zdroje použité v recenzi

Čísla v tomto seznamu označují zdroje této recenze; nejde o číslování bibliografie posuzovaného rukopisu. Odkazy byly použity při recenzi 26. listopadu 2026.

1. **Moser, Leo.** *On Non-Averaging Sets of Integers.* Canadian Journal of Mathematics 5 (1953), 245–252. DOI: [10.4153/CJM-1953-027-0](https://doi.org/10.4153/CJM-1953-027-0). [Úplný text PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8EEC5A032BCEA2A71CED8677D6574DBD/S0008414X00043911a.pdf/on-non-averaging-sets-of-integers.pdf). Relevantní je zejména §2, s. 246–247.

2. **Jaswal, Manvir.** *The Riemann hypothesis for Dirichlet L-functions [after Levent Alpöge].* Version 2, November 21, 2026. [Úplný text PDF](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf). Pro tuto recenzi jsou relevantní zejména Theorem 3.2 a rozlišení archivního `RecTExists` od plné lokální Langlandsovy korespondence.

3. **Sutherland, Andrew V.** *Verification files for the Lean proof of the Riemann Hypothesis.* MIT. [Veřejné ověřovací záznamy](https://math.mit.edu/~drew/grh/). Jde o záznamy kontrol původního Alpögeho archivu, nikoli o ověření vlastního balíku posuzovaného rukopisu.

4. **Miller, Alexander R.; Stanton, Dennis.** *Orthogonal polynomials and Smith normal form.* arXiv:1704.03539 (2017). [Úplný text PDF](https://arxiv.org/pdf/1704.03539). Relevantní je §7, Theorem 7, s. 15.

5. **Kaczorowski, Jerzy; Pintz, János.** *Oscillatory properties of arithmetical functions. I.* Acta Mathematica Hungarica 48 (1986), 173–185. [Úplný text PDF](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1986.Kaczorowski_1.pdf). Relevantní jsou Theorem 1 a Corollary 1.

6. **Kozma, Gady; Oravecz, Ferenc.** *On the gaps between zeros of trigonometric polynomials.* Real Analysis Exchange 28(2) (2002/2003), 447–454. DOI: [10.14321/realanalexch.28.2.0447](https://doi.org/10.14321/realanalexch.28.2.0447). [Autorský text na arXiv](https://arxiv.org/pdf/math/0601021). Relevantní jsou Theorem 1 a §2.

7. **Weizmann Institute — institucionální publikační záznam práce Kozma–Oravecz.** [On the gaps between zeros of trigonometric polynomials](https://weizmann.elsevierpure.com/en/publications/on-the-gaps-between-zeros-of-trigonometric-polynomials/). Použito k ověření správného stránkového rozsahu 447–454.

