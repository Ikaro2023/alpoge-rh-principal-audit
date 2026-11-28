# Paper #2 v2.0.0 – nezávislé ověření na Linuxu (výchozí režim)

**Výsledek: PROŠLO.**

Vydání `zenodo_release_v2.0.0.zip` (SHA-256 `d94603cd…8739b59f`) jsem rozbalil beze změn a spustil `bash tools/run_linux_clean_replay.sh` bez `--auto-external`. Běh proběhl 27. 11. 2026 mezi 11:44 a 12:34 UTC na čistém Ubuntu 26.04.1 (x86_64, AMD EPYC, 62 GiB RAM, bez swapu). Limit paměti byl 24 GiB a `LEAN_NUM_THREADS=4`.

## Co prošlo

- **[1/4] Kontrola balíku:** `BUNDLE_VERIFIED` (155 kontrol SHA-256, 897 modulů, 900 + 4 řádků `.olean`). Kontrola anonymizace: `REDACTION_VERIFIED` (7 receiptů, 53 cest, vazba Stage 3 → Stage 2).
- **[2/4]** Nainstalován čerstvý Lean 4.33.1.
- **[3/4]** Mathlib `0df444a3` naklonována načisto, stažených 8 690 souborů cache, `lake build Mathlib` OK (8 705 úloh).
- **[4/4]** Všech 24 modulů (7 podpůrných, 8 hlavních, 6 doplňkových, 3 diagnostické) prošlo překladem `lean` i kontrolou `leanchecker` s návratovým kódem 0. Receipt má `ALL_CHECKS_PASSED`.
- **Shoda `.olean`:** 17 ze 17 souborů, jejichž hash je v přibalených receiptech, vyšlo na Linuxu **bajtově stejně**. U 7 podpůrných modulů receipt hash neuvádí; linuxové hashe jsou v `modules_olean_compare.tsv`.
- **Zdroje a vydání:** všech 24 zdrojů odpovídá `SHA256SUMS.txt`. Po běhu je 155/155 souborů vydání nezměněných.
- **Axiomy:** zvlášť jsem zkontroloval všech 151 cílů z receiptů. Všechny závisí jen na `propext`, `Classical.choice` a `Quot.sound` (8 nemá žádný axiom). Totéž platí pro všech 1 712 konstant definovaných ve 24 modulech. Žádné `sorryAx`, `native_decide` ani vlastní axiom.
- **Zdroje stroje:** celkový čas 49:55, nejvyšší spotřeba paměti 12,07 GiB, žádné OOM.

## Připomínky

1. **Odhad „~3–5 min“ v hlavičce `run_linux_clean_replay.sh` neodpovídá.**
   - Jen krok [4/4] trval 35:40.
   - `leanchecker` potřebuje u téměř každého modulu 55–62 s, bez ohledu na jeho velikost.
   - Kroky 2–3 trvaly zhruba 14 minut. Záleží na síti a disku (tady NFS).
   - Reálnější odhad je 40–60 min.
2. **`KLevelChainIIArcs`:** `#print axioms` vypisuje u 14 cílů `choice` místo `Classical.choice`, protože soubor má `open Finset Classical`. Je to tak v receiptu i na Linuxu. Samostatná kontrola potvrdila, že jde o `Classical.choice`. Pro jasnost doporučuji `set_option pp.fullNames true` před blokem `#print axioms`.
3. **18 cílů nemá ve zdrojích `#print axioms`** (14 v GOAL_B clean layer, 4 diagnostické), takže výchozí běh jejich axiomy neukáže. Doplnil jsem je samostatnou kontrolou. Bylo by dobré to zahrnout přímo do receiptu.
4. **Výpis `reproduce_lean4.py` do souboru je bufferovaný.** Nadpisy sekcí se pak objeví až na konci logu. Pomohlo by `flush=True` nebo `python3 -u`.

## Co ověřeno nebylo

- **`--auto-external`** (lean4export, con-leche/con-ron v4.36.0, nanoda_bin). Nebyl požadován a na stroji chybí `cargo`. Tvrzení o třech jádrech a pěti bězích tedy tady znovu ověřeno není.
- **Živý replay Stage 1–3** proti archivu `79c751e0` (94 GB) a moduly `lean/archive_linked` a `lean/project_layer`, včetně GOAL_B `grounded_layer`.

Podrobnosti jsou ve `VERIFICATION_REPORT.md` (anglicky), souhrn v `SUMMARY.json`/`.md` a `steps.tsv`, surové výstupy v `results/`. Výstupy jsou anonymizované: stroj, uživatel, IP adresy a domovské cesty jsou nahrazené zástupnými značkami.
