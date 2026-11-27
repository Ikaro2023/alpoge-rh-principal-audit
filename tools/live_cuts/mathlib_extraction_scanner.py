#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
mathlib_extraction_scanner.py -- Mission C2 (Wave 3): Mathlib Extraction Scanner over the
1,264,848-declaration DAG of PrincipalSupply.hSup  (LeanXRay "Vylepseni 3").

Run (isolated interpreter; the user's numpy/scipy live in the user site, appended explicitly below):

    python -I mathlib_extraction_scanner.py ^
        --xray <...>\\alpoge_breakthrough_20261125\\phase1_dag_xray ^
        --src  <...>\\leanprover-community-rh\\src ^
        --out  <...>\\wave3_breakthroughs\\claude_klevel_and_extraction ^
        --workers 4
    python -I mathlib_extraction_scanner.py ... --render-only      # re-render the MD from the two JSON reports

INPUTS ARE READ-ONLY.  Everything is written to --out only.

Two graph variants are computed with the SAME code and reported side by side:
  raw      the DAG exactly as stored in dag_cache.npz / dag_names.tsv (what the specification literally asks for);
  refined  the same DAG after correcting ONE artifact class: lazily generated auxiliary declarations
           (`f.eq_N`, `f.eq_def`, `f.congr_simp`, `f.splitter`, `f.induct`, ...) which Lean creates on demand in whichever
           module first needs them.  (R1) a non-private such node whose base `f` is a DAG node is re-attributed to the module of
           `f`; (R2) such a node whose base is NOT a DAG node (an equation lemma of a Mathlib/Std/Init/Lean function, i.e.
           not an archive declaration) and which only points at other such nodes is removed.  Nothing else is changed.
  The refined variant is the faithful implementation of "archive declarations outside S ... excluding Mathlib/Std/Init/Lean".

Graph semantics (verified in `verify_semantics`, results stored in the JSON and printed at the top of the MD):
  * node i  <->  line i of dag_names.tsv ("<declaration name>\\t<module>")
  * CSR arrays indptr (int64, N+1) / indices (int32, M):  edge u -> v  means  "the type or value of u
    mentions the constant v", i.e. u USES v.  Edges are de-duplicated per source and have no self-loops.
  * the node set is exactly the declarations reachable from PrincipalSupply.hSup that live in the archive / project;
    Mathlib/Init/Std/Lean constants are NOT nodes (their edges were dropped when the DAG was built).

Definitions (S = set of declarations; every number below is an exact count on the graph variant named):
  |S|              declarations in S, n_mods = number of distinct modules containing them
  d_out(S)         { v not in S : some u in S has u -> v }                       (direct external dependencies)
  d_in(S)          { v in S     : some u not in S has u -> v }                   (incoming interface / entry decls)
  Cl(S)            reach(S) \\ S  (forward closure outside S) = everything outside S needed to compile S
  score_out(S)     |S| / (1 + |d_out(S)|)          score_closure(S) = |S| / (|S| + |Cl(S)|)
"""
import os
import sys

TRUSTED_SITE = os.environ.get("ALPOGE_EXTRA_SITE_PACKAGES", "")
if TRUSTED_SITE and TRUSTED_SITE not in sys.path:      # `python -I` hides the user site; add trusted path if configured
    sys.path.append(TRUSTED_SITE)
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

import argparse
import collections
import datetime
import json
import os
import pickle
import re
import time
from pathlib import Path

import numpy as np

# ----------------------------------------------------------------------------------------------------------
# constants / configuration
# ----------------------------------------------------------------------------------------------------------
SIX = ("Development", "Formalism", "GroundTheory", "ReciprocityTheory", "CompanionTheory", "PositivityTheory")
TOPS = list(SIX) + ["Other"]
EXT_LIB_ROOTS = ("Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets",
                 "ImportGraph", "LeanSearchClient", "Cli", "Lake")
GEM_MIN_DECLS = 200
GEM_STRICT, GEM_MID, GEM_RELAXED = 20, 50, 100          # direct external-boundary thresholds (in declarations)
DOM_MIN = 200                                           # dominator-rooted candidates: every non-root node with dom_size >= 200
IMPORT_CAP = 3000                                       # max outside modules followed by the import cross-check
ENT_ALL = 700                                           # max entry declarations (by external fan-in) examined per gem/pillar/depth-2 candidate
CASE_PREFIXES = ["Formalism.DistinguishedUnitIdeals",                                                               # A2 Chain I  (ThmEFull.lean)
                 "Formalism.SharpRestriction.LevelLetterCocycles",                                                  # A2 Chain II home directory
                 "Formalism.SharpRestriction.LevelLetterCocycles.RepresentationCongruences"]                        # ArcPropositionAlternative.lean lives here
CASE_NODES = ["Formalism.MainNotions.N.FrobeniusPowerSeries.arc_proposition_alternative",
              "Formalism.MainNotions.N.FrobeniusPowerSeries.arcBasic",
              "Formalism.MainNotions.N.Ln17.thmB_at",
              "Formalism.MainNotions.N.Ln17.sumAltW",
              "Formalism.MainNotions.N.Ln17.sumOneW",
              "Formalism.ExponentWindows.E.Full.constLift_of_word",
              "Formalism.ExponentWindows.E.theorem_E_full_form",
              "Formalism.ExponentWindows.E.word_constants_holds"]

PRIV_RE = re.compile(r"^_private\.(.+?)\.0\.")
AUX_COMP = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|proof_\d+|_auxLemma|_aux_.*|match_\d+|_match_\d+|_unary|_sunfold|_cstage\d|"
    r"_lambda_\d+|_elambda_\d+|_closed_\d+|_rarg|_boxed|_eq_\d+|eq_\d+|eq_def|eq_unfold|_simp_\d+|_spec_\d+|rec|recOn|"
    r"casesOn|noConfusion|noConfusionType|below|brecOn|binductionOn|ibelow|sizeOf_spec|_sizeOf_\d+|injEq|inj|"
    r"congr_simp(?:_\d+)?|hcongr_\d+|splitter|induct|induct_unfolding|mutual_induct|fun_cases|fun_cases_unfolding|"
    r"_override|_implemented_by|_mutual|_irreducible_def)$")
# last name components that Lean generates ON DEMAND in the module that first needs them
LAZY_RE = re.compile(r"^(?:eq_\d+|eq_def|eq_unfold|congr_simp|congr_simp_\d+|hcongr_\d+|induct|induct_unfolding|"
                     r"mutual_induct|fun_cases|fun_cases_unfolding|splitter)$")
LIT_MOD_RE = re.compile(
    r"(^|\.)(PublishedTheorems|PublishedInputs|LiteratureResults|Published[A-Za-z0-9_\u2080-\u2089]*|"
    r"Literature[A-Za-z0-9_\u2080-\u2089]*)(\.|$)")

# textbook pillars: explicit, documented, case-sensitive regexes.  mod_re is matched against the MODULE path,
# name_re against the declaration name with the `_private.<module>.0.` prefix stripped.
PILLARS = [
    dict(id="bost_slope", title="Bost slope inequality", primary="module-path OR decl-name", label="HEURISTIC",
         note="NO declaration or module is named 'Bost' (the 3 case-insensitive hits are truncated '...OffBoStatement' module names). "
              "Nearest content = slope / determinant-slope inequalities for Hermitian lattices and bundles.",
         mod_re=r"(^|\.)(LatticeSlopes|HermiteSiegelSlopes)(\.|$)|\.Slopes(\.|$)|SlopeInequ|SlopeBound|DeterminantSlope",
         name_re=r"[Dd]eterminantSlopeInequality|hermitianSystemSlope|[Ll]atticeSlope|maxSlope|[Ss]lopeInequality|[Ss]lopeBound"),
    dict(id="hironaka", title="Hironaka / resolution of singularities", primary="module-path",
         label="CLEAN module directory (Development.ResolutionOfSingularities) + HEURISTIC name seeds",
         note="Directory is a clean namespace; the name regex adds FunctorialResolution.*, PositivityTheory.Res[Pp]lug.* and the 4 PrincipalDirect entry leaves.",
         mod_re=r"^Development\.ResolutionOfSingularities(\.|$)",
         name_re=r"^(FunctorialResolution|PositivityTheory\.Res[Pp]lug)\.|[Hh]ironaka|resolutionCharZero|principalis[ae]tion|principaliz"),
    dict(id="prismatic_bs", title="Prismatic / Bhatt-Scholze", primary="module-path OR decl-name", label="HEURISTIC",
         note="module-path = ~140 declarations in modules named Prismatic*/BhattScholze* (partly 'Published*' statement modules, scattered over AbelianVarietyTheory sub-directories); decl-name additionally pulls in the real GlobalTheory.Prism / PerfdLat / BSP / BSCoeff developments, which dominate the union.",
         mod_re=r"[Pp]rismatic|[Bb]hatt|[Ss]cholze",
         name_re=r"[Pp]rismatic|[Bb]hattScholze|bhattScholze|^GlobalTheory\.(Prism|PerfdLat|BSP|BSCoeff)\."),
    dict(id="poitou_tate", title="Poitou-Tate duality", primary="module-path OR decl-name", label="HEURISTIC",
         note="GroundTheory.ProfiniteCohomology.PoitouTate.* is a real proof development; Development.WeilBound...PublishedTheorems.PoitouTateDuality is a statement bundle.",
         mod_re=r"[Pp]oitou",
         name_re=r"[Pp]oitou|^GroundTheory\.ProfCoh\.(PoitouTate|TatePoitouTate)"),
    dict(id="galois_cohomology", title="Galois / profinite cohomology", primary="module-path", label="CLEAN module directory (GroundTheory.ProfiniteCohomology) + HEURISTIC name seeds",
         note="",
         mod_re=r"^GroundTheory\.ProfiniteCohomology(\.|$)|^Formalism\.GaloisCohomology(\.|$)",
         name_re=r"^GroundTheory\.ProfCoh\.|[Ll]ocalTateDuality|[Gg]reenbergWiles|[Bb]lochKato"),
    dict(id="deligne_ribet", title="Deligne-Ribet", primary="module-path OR decl-name", label="HEURISTIC",
         note="Tiny footprint; roughly half of it sits in 'Published*' statement modules (see lit%). The case-insensitive token 'DR' gives only false positives and is NOT used.",
         mod_re=r"[Dd]eligne_?[Rr]ibet",
         name_re=r"[Dd]eligne_?[Rr]ibet|^PositivityTheory\.PfDRL\."),
    dict(id="zarhin", title="Zarhin", primary="module-path OR decl-name", label="HEURISTIC",
         note="Spread over Development.WeilBound...ZarhinTrick (318 decls) and ~25 single-lemma modules under AbelianVarietyTheory/Proofs/DivisorProofs.",
         mod_re=r"[Zz]arhin",
         name_re=r"[Zz]arhin|^PositivityTheory\.PrwZar\."),
    dict(id="weil_bound", title="Weil bound", primary="module-path",
         label="CLEAN module directory, HEURISTIC w.r.t. the textbook meaning",
         note="module-path = directory Development.WeilBound, a catch-all (Siegel-Weil, p-adic Hodge comparison, GL_n rep theory, ...) that is NOT only the classical Weil bound; decl-name = names containing WeilBound / HasseWeil / Kloosterman.",
         mod_re=r"^Development\.WeilBound(\.|$)",
         name_re=r"[Ww]eilBound|[Hh]asseWeil|[Kk]loosterman"),
    dict(id="etale", title="Etale cohomology", primary="module-path", label="CLEAN module directory (Development.EtaleCohomology) + HEURISTIC name seeds",
         note="",
         mod_re=r"^Development\.EtaleCohomology(\.|$)",
         name_re=r"[Ee]taleCohomology|[Ee]taleSheaf|^LateralTheory\.(CohomologicalPurity|EtaleTrace)\."),
    dict(id="abelian_varieties", title="Abelian varieties", primary="module-path",
         label="CLEAN module directory (Development.AbelianVarietyTheory), but a catch-all (525k decls)",
         note="Contains the DivisorProofs/InertiaEigenvalues/... dumping grounds; do not read it as 'abelian varieties' in the textbook sense.",
         mod_re=r"^Development\.AbelianVarietyTheory(\.|$)", name_re=None),
    dict(id="llc_wd", title="Local Langlands / Weil-Deligne", primary="module-path OR decl-name", label="HEURISTIC",
         note="",
         mod_re=r"LocalLanglands|WeilDeligne",
         name_re=r"^GlobalTheory\.WeilDeligne\.|^UpperTheory\.Zero\.LLC\.|recTExists|hasLocalLanglands|^PositivityTheory\.Pf1\.LocalLanglands"),
    dict(id="arakelov", title="Arakelov geometry", primary="module-path OR decl-name", label="HEURISTIC",
         note="", mod_re=r"[Aa]rakelov", name_re=r"[Aa]rakelov"),
    dict(id="kawamata_viehweg", title="Kawamata-Viehweg vanishing", primary="module-path OR decl-name", label="HEURISTIC",
         note="Tiny footprint; a minority sits in 'Published*' statement modules (see lit%) and the statements pull in a large cone of scheme/divisor foundations.",
         mod_re=r"[Kk]awamata|[Vv]iehweg", name_re=r"[Kk]awamata|[Vv]iehweg"),
    dict(id="nadel", title="Nadel vanishing", primary="module-path OR decl-name", label="HEURISTIC",
         note="Case-SENSITIVE regex: case-insensitive 'nadel' false-matches '...ProjectioN ADELic...'. Almost entirely a 'Published*' statement bundle (see lit%).",
         mod_re=r"(^|\.)Nadel|Nadel[A-Z]", name_re=r"(?<![A-Za-z])[Nn]adel"),
]

W = {}      # per-process graph state (workers and, for the cross-check, the main process)


# ----------------------------------------------------------------------------------------------------------
# small utilities
# ----------------------------------------------------------------------------------------------------------
def log(msg):
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def short_name(n):
    if n.startswith("_private."):
        m = PRIV_RE.match(n)
        if m:
            return n[m.end():]
    return n


def is_aux(sn):
    for c in sn.split("."):
        if AUX_COMP.match(c):
            return True
    return False


def lp(p):
    """Windows long-path safe version of a path string (module files can exceed MAX_PATH)."""
    s = str(Path(p).resolve())
    if os.name == "nt" and not s.startswith("\\\\?\\"):
        s = "\\\\?\\" + s
    return s


def mod_path(src_root, mod):
    return Path(src_root) / (mod.replace(".", os.sep) + ".lean")


# ----------------------------------------------------------------------------------------------------------
# graph helpers (use global W, which is filled by init_state)
# ----------------------------------------------------------------------------------------------------------
def init_state(work_npz):
    w = np.load(work_npz)
    W["indptr"] = w["indptr"]
    W["indices"] = w["indices"]
    W["N"] = int(W["indptr"].size - 1)
    W["src_all"] = np.repeat(np.arange(W["N"], dtype=np.int32), np.diff(W["indptr"]))
    W["mod_id"] = w["mod_id"]
    W["aux"] = w["aux"]
    W["top_id"] = w["top_id"]
    W["euler"] = w["euler"]
    W["ghost"] = w["ghost"]
    W["claim"] = np.zeros(W["N"], dtype=np.int32)


def _gather_dst(nodes):
    ip, ix = W["indptr"], W["indices"]
    st = ip[nodes]
    ln = ip[nodes + 1] - st
    tot = int(ln.sum())
    if tot == 0:
        return np.empty(0, dtype=np.int32)
    cs = np.cumsum(ln)
    idx = np.arange(tot, dtype=np.int64) + np.repeat(st - (cs - ln), ln)
    return ix[idx]


def _bfs(blocked, seeds):
    """Forward BFS from `seeds`, never entering nodes with blocked[v]=True. Returns int32 array of visited nodes."""
    vis = blocked.copy()
    seeds = np.unique(np.asarray(seeds, dtype=np.int64))
    seeds = seeds[~vis[seeds]]
    vis[seeds] = True
    parts = [seeds.astype(np.int32)]
    frontier = seeds
    claim = W["claim"]
    while frontier.size:
        nb = _gather_dst(frontier)
        if nb.size == 0:
            break
        nb = nb[~vis[nb]]
        if nb.size == 0:
            break
        pos = np.arange(nb.size, dtype=np.int32)
        claim[nb] = pos
        nb = nb[claim[nb] == pos]            # exactly one representative per distinct node
        vis[nb] = True
        parts.append(nb.astype(np.int32))
        frontier = nb
    return np.concatenate(parts)


def analyze(task):
    """Exact boundary / closure statistics of one node set S."""
    try:
        key = task["key"]
        if "euler_range" in task:
            a, b = task["euler_range"]
            S = W["euler"][a:b]
            S = np.sort(S[~W["ghost"][S]])
        else:
            S = task["S"]
        N = W["N"]
        inS = np.zeros(N, dtype=bool)
        inS[S] = True
        mod_id = W["mod_id"]
        res = {"key": key, "size": int(S.size)}
        res["n_mods"] = int(np.unique(mod_id[S]).size)
        res["n_main"] = int((~W["aux"][S]).sum())
        dst = _gather_dst(S)
        ext = ~inS[dst]
        res["n_ext_edges_out"] = int(ext.sum())
        bout, bcnt = np.unique(dst[ext], return_counts=True)
        del dst, ext
        res["n_out"] = int(bout.size)
        res["n_out_mods"] = int(np.unique(mod_id[bout]).size) if bout.size else 0
        order = np.argsort(-bcnt, kind="stable")
        keep = bout.size if bout.size <= task.get("bout_full_le", 60) else task.get("bout_top", 12)
        res["bout"] = [(int(bout[i]), int(bcnt[i])) for i in order[:keep]]
        if not task.get("skip_in"):
            src_all, dst_all = W["src_all"], W["indices"]
            cin = inS[dst_all] & ~inS[src_all]
            d_in = dst_all[cin]
            ent, ecnt = np.unique(d_in, return_counts=True)
            res["n_in"] = int(ent.size)
            res["n_ext_edges_in"] = int(d_in.size)
            K = task.get("top_entries", 40)
            if ent.size:
                top = np.argsort(-ecnt, kind="stable")[:K]
                res["entries"] = [(int(ent[i]), int(ecnt[i])) for i in top]
            else:
                res["entries"] = []
            del cin, d_in, ent, ecnt
        cmax = task.get("closure_max_nout")
        if cmax is None or res["n_out"] <= cmax:
            cl = _bfs(inS, bout) if bout.size else np.empty(0, dtype=np.int32)
            res["closure"] = int(cl.size)
            res["closure_main"] = int((~W["aux"][cl]).sum()) if cl.size else 0
            res["closure_mods"] = int(np.unique(mod_id[cl]).size) if cl.size else 0
            res["closure_by_top"] = np.bincount(W["top_id"][cl], minlength=len(TOPS)).tolist() if cl.size else [0] * len(TOPS)
        return res
    except Exception as exc:          # never kill a worker
        import traceback
        return {"key": task.get("key"), "error": f"{type(exc).__name__}: {exc}", "tb": traceback.format_exc()}


def entry_stats(task):
    try:
        S = task["S"]
        N = W["N"]
        inS = np.zeros(N, dtype=bool)
        inS[S] = True
        notS = ~inS
        zero = np.zeros(N, dtype=bool)
        aux = W["aux"]
        ents = list(task["entries"])
        withins = [(int(e), int(_bfs(notS, np.array([e])).size)) for e in ents]          # cone of e INSIDE S (cheap: bounded by |S|)
        want_full = set(ents[: task.get("full_first", 8)]) | {e for e, w in sorted(withins, key=lambda x: -x[1])[:10]}
        out = []
        for e, w in withins:
            rec = {"node": e, "desc_in_S": w}
            if e in want_full:                                                            # global cone (may be large): only for a few entries
                full = _bfs(zero, np.array([e]))
                rec.update({"reach_total": int(full.size), "reach_in_S": int(inS[full].sum()), "reach_main": int((~aux[full]).sum())})
            out.append(rec)
        return {"key": task["key"], "entries": out}
    except Exception as exc:
        import traceback
        return {"key": task.get("key"), "error": f"{type(exc).__name__}: {exc}", "tb": traceback.format_exc()}


def run_task(task):
    return entry_stats(task) if task.get("kind") == "entry_stats" else analyze(task)


# ----------------------------------------------------------------------------------------------------------
# loading, classification, refinement
# ----------------------------------------------------------------------------------------------------------
def load_inputs(xray):
    t0 = time.time()
    z = np.load(xray / "dag_cache.npz")
    ctx = {"indptr": z["indptr"], "indices": z["indices"], "root": int(z["root_id"]),
           "type_deg": z["type_deg"], "val_deg": z["val_deg"]}
    d = np.load(xray / "dominators_cache.npz")
    ctx["idom"], ctx["dom_size"] = d["idom"], d["dom_size"]
    names, mod_idx, mod_to_id, umods = [], [], {}, []
    with (xray / "dag_names.tsv").open("r", encoding="utf-8") as f:
        for line in f:
            n, m = line.rstrip("\n").rsplit("\t", 1)
            names.append(n)
            j = mod_to_id.get(m)
            if j is None:
                j = len(umods)
                mod_to_id[m] = j
                umods.append(m)
            mod_idx.append(j)
    ctx["names"], ctx["umods"], ctx["mod_to_id"] = names, umods, mod_to_id
    ctx["mod_id"] = np.array(mod_idx, dtype=np.int32)
    ctx["N"] = len(names)
    assert ctx["N"] == ctx["indptr"].size - 1
    log(f"loaded N={ctx['N']:,} M={ctx['indices'].size:,} modules={len(umods):,} in {time.time()-t0:.1f}s")
    return ctx


def classify_names(ctx):
    """One pass over all names: aux flag + pillar name-regex masks."""
    t0 = time.time()
    names, N = ctx["names"], ctx["N"]
    aux = np.zeros(N, dtype=bool)
    pil_name, pats = {}, {}
    for p in PILLARS:
        if p["name_re"]:
            pats[p["id"]] = re.compile(p["name_re"])
            pil_name[p["id"]] = np.zeros(N, dtype=bool)
    for i, n in enumerate(names):
        sn = n if not n.startswith("_private.") else short_name(n)
        if is_aux(sn):
            aux[i] = True
        for pid, pat in pats.items():
            if pat.search(sn):
                pil_name[pid][i] = True
    ctx["aux"], ctx["pil_name"] = aux, pil_name
    log(f"classified names in {time.time()-t0:.1f}s: aux={int(aux.sum()):,} ({100*aux.mean():.1f}%)")


def refine_graph(ctx):
    """R1 re-attribute lazily generated aux nodes to the module of their base; R2 drop foreign sink artifacts."""
    t0 = time.time()
    names, N = ctx["names"], ctx["N"]
    indptr, indices = ctx["indptr"], ctx["indices"]
    mod_id = ctx["mod_id"].copy()
    name_to_id = {n: i for i, n in enumerate(names)}
    lazy, base_of = [], {}
    for i, n in enumerate(names):
        j = n.rfind(".")
        if j < 0 or not LAZY_RE.match(n[j + 1:]):
            continue
        lazy.append(i)
        b = name_to_id.get(n[:j])
        if b is None and n.startswith("_private."):
            m = PRIV_RE.match(n)
            if m:
                b = name_to_id.get(n[m.end():j])
        base_of[i] = b
    del name_to_id
    cand = {i for i in lazy if base_of[i] is None}
    C = set(cand)
    while True:                                   # keep only nodes whose out-neighbours all lie inside the artifact class
        drop = [i for i in C if any(int(v) not in C for v in indices[int(indptr[i]):int(indptr[i + 1])])]
        if not drop:
            break
        C.difference_update(drop)
    ghost = np.zeros(N, dtype=bool)
    if C:
        ghost[np.array(sorted(C), dtype=np.int64)] = True
    orig_mod = ctx["mod_id"]
    reat = [(i, base_of[i]) for i in lazy if base_of[i] is not None and not names[i].startswith("_private.")
            and orig_mod[i] != orig_mod[base_of[i]]]
    for i, b in reat:
        mod_id[i] = orig_mod[b]
    src = np.repeat(np.arange(N, dtype=np.int32), np.diff(indptr))
    keep = ~(ghost[src] | ghost[indices])
    indices2 = indices[keep]
    counts = np.bincount(src[keep], minlength=N)
    indptr2 = np.zeros(N + 1, dtype=np.int64)
    np.cumsum(counts, out=indptr2[1:])
    raw_into_ghost = int(np.count_nonzero(ghost[indices]))
    reat_mask = np.zeros(N, dtype=bool)
    if reat:
        reat_mask[np.array([i for i, _ in reat], dtype=np.int64)] = True
    stats = {
        "lazy_named_nodes": len(lazy),
        "lazy_pattern_counts": dict(collections.Counter(re.sub(r"\d+", "N", names[i].rsplit(".", 1)[1]) for i in lazy)),
        "lazy_base_found": len(lazy) - len(cand),
        "lazy_base_not_in_dag": len(cand),
        "R2_foreign_sink_artifacts_removed": int(ghost.sum()),
        "R2_raw_edges_into_removed_nodes": raw_into_ghost,
        "base_not_in_dag_but_depends_on_archive_nodes_kept": len(cand) - len(C),
        "R1_nodes_reattributed_to_base_module": len(reat),
        "R1_raw_edges_into_reattributed_nodes": int(np.count_nonzero(reat_mask[indices])),
        "private_lazy_nodes_embedded_module_equals_recorded": None,
        "edges_raw": int(indices.size), "edges_refined": int(indices2.size),
        "seconds": round(time.time() - t0, 1),
    }
    tot = ok = 0
    for i in lazy:
        if names[i].startswith("_private."):
            m = PRIV_RE.match(names[i])
            if m:
                tot += 1
                ok += int(m.group(1) == ctx["umods"][int(orig_mod[i])])
    stats["private_lazy_nodes_embedded_module_equals_recorded"] = [ok, tot]
    log(f"refinement: lazy={len(lazy):,}  R2 removed {int(ghost.sum())} foreign sink artifacts ({raw_into_ghost} edges); "
        f"R1 re-attributed {len(reat):,} nodes ({stats['R1_raw_edges_into_reattributed_nodes']:,} edges); {time.time()-t0:.1f}s")
    return indptr2, indices2, ghost, mod_id, stats


def verify_semantics(ctx, src_root):
    t0 = time.time()
    N, indptr, indices, root = ctx["N"], ctx["indptr"], ctx["indices"], ctx["root"]
    names = ctx["names"]
    v = {}
    v["N"], v["M"], v["root"] = N, int(indices.size), names[root]
    v["indptr_monotone_and_total"] = bool(np.all(np.diff(indptr) >= 0) and int(indptr[-1]) == indices.size)
    src = np.repeat(np.arange(N, dtype=np.int32), np.diff(indptr))
    v["self_loops"] = int(np.count_nonzero(src == indices))
    key = src.astype(np.int64) * N + indices.astype(np.int64)
    v["duplicate_edges"] = int(key.size - np.unique(key).size)
    del key, src
    outdeg = np.diff(indptr)
    v["out_degree_le_type_plus_val_deg"] = bool(np.all(outdeg <= ctx["type_deg"].astype(np.int64) + ctx["val_deg"].astype(np.int64)))
    ext_mods = [m for m in ctx["umods"] if m.split(".")[0] in EXT_LIB_ROOTS]
    v["external_library_module_names"] = len(ext_mods)
    v["nodes_with_external_library_module"] = int(sum(int(np.count_nonzero(ctx["mod_id"] == ctx["mod_to_id"][m])) for m in ext_mods))
    v["decl_name_roots_in_external_libs"] = int(sum(1 for n in names if n.split(".")[0] in ("Nat", "Int", "List", "Mathlib", "Std", "Lean", "Init", "Real", "Complex", "Polynomial")))
    vis = np.zeros(N, dtype=bool)
    vis[root] = True
    fr = np.array([root], dtype=np.int64)
    cnt, lv, claim = 1, 0, W["claim"]
    while fr.size:
        nb = _gather_dst(fr)
        nb = nb[~vis[nb]]
        if nb.size == 0:
            break
        pos = np.arange(nb.size, dtype=np.int32)
        claim[nb] = pos
        nb = nb[claim[nb] == pos]
        vis[nb] = True
        cnt += nb.size
        fr = nb.astype(np.int64)
        lv += 1
    v["reachable_from_root"], v["bfs_levels_from_root"] = int(cnt), lv
    idom, dom = ctx["idom"].astype(np.int64), ctx["dom_size"].astype(np.int64)
    nonroot = np.arange(N) != root
    child_sum = np.bincount(idom[nonroot], weights=dom[nonroot], minlength=N)
    v["idom_root_is_root"] = bool(idom[root] == root)
    v["dom_size_root_equals_N"] = bool(dom[root] == N)
    v["dom_size_equals_1_plus_children_sum_all_nodes"] = bool(np.all(child_sum + 1 == dom))
    rng = np.random.default_rng(20261125)
    pool = np.flatnonzero((dom >= 300) & (dom <= 3000))
    picks = rng.choice(pool, size=min(3, pool.size), replace=False) if pool.size > 0 else np.array([], dtype=np.int64)
    sc = []
    for p in picks:
        blk = np.zeros(N, dtype=bool)
        blk[p] = True
        r = _bfs(blk, np.array([root]))
        sc.append({"node": names[int(p)], "dom_size": int(dom[p]), "N_minus_reach_avoiding_node": int(N - r.size),
                   "match": bool(N - r.size == dom[p])})
    v["dominator_spot_checks"] = sc
    nid = {}
    for i in range(N):
        n = names[i]
        if n.startswith("AlpogeSimplified.ZetaEngine.Gz") or n == "Formalism.ExponentWindows.E.Full.constLift_of_word":
            nid[n] = i

    def outn(u):
        return {names[int(x)] for x in indices[int(indptr[u]):int(indptr[u + 1])]}
    chk = {}
    u, g = nid.get("AlpogeSimplified.ZetaEngine.Gz_eq_DeductionG"), nid.get("AlpogeSimplified.ZetaEngine.Gz")
    if u is not None and g is not None:
        chk["Gz_eq_DeductionG -> {Gz, DeductionG}"] = bool({"AlpogeSimplified.ZetaEngine.Gz", "AlpogeSimplified.ZetaEngine.DeductionG"} <= outn(u))
        chk["Gz has no edge back to the theorem (direction)"] = bool("AlpogeSimplified.ZetaEngine.Gz_eq_DeductionG" not in outn(g))
    u = nid.get("Formalism.ExponentWindows.E.Full.constLift_of_word")
    if u is not None:
        o = outn(u)
        need = ["Formalism.ExponentWindows.E.CL.lifts_mod_const_of_words", "Formalism.ExponentWindows.E.ArcWord",
                "Formalism.ExponentWindows.levels_mod_const_iff_of_no_down", "Formalism.ExponentWindows.descent_estimate_down",
                "Formalism.ExponentWindows.descent_estimate_down_up", "Formalism.ExponentWindows.levels_mod_const_iff_of_down_down",
                "Formalism.ExponentWindows.descent_estimate_up_down"]
        chk["constLift_of_word: all 7 references of ThmEFull.lean lines 19-31 are out-edges"] = bool(all(x in o for x in need))
    v["direction_checks"] = chk
    rng2 = np.random.default_rng(7)
    sample = rng2.choice(len(ctx["umods"]), size=min(3000, len(ctx["umods"])), replace=False)
    found = sum(1 for i in sample if os.path.exists(lp(mod_path(src_root, ctx["umods"][int(i)]))))
    v["module_file_mapping_sample"] = {"sampled": int(len(sample)), "found_on_disk": int(found)}
    for mname in ("Formalism.SharpRestriction.LevelLetterCocycles.RepresentationCongruences.ArcPropositionAlternative",
                  "Formalism.DistinguishedUnitIdeals.DistinguishedOrderProofs.ThmEFull"):
        v[f"module_in_dag_and_file_exists::{mname.split('.')[-1]}"] = bool(mname in ctx["mod_to_id"] and os.path.exists(lp(mod_path(src_root, mname))))
    v["seconds"] = round(time.time() - t0, 1)
    log(f"semantics verified in {v['seconds']}s")
    return v


# ----------------------------------------------------------------------------------------------------------
# vectorised direct-boundary scan of a partition of the nodes (chunked, exact)
# ----------------------------------------------------------------------------------------------------------
def build_prefix_maps(umods, k):
    d, names, arr = {}, [], np.empty(len(umods), dtype=np.int32)
    for i, m in enumerate(umods):
        p = m if k is None else ".".join(m.split(".")[:k])
        j = d.get(p)
        if j is None:
            j = len(names)
            d[p] = j
            names.append(p)
        arr[i] = j
    return names, arr


def scan_partition(P_node, nP1, src_all, dst_all, mod_id, nmods, N, chunk=3_500_000):
    ext_out_edges = np.zeros(nP1, dtype=np.int64)
    ext_in_edges = np.zeros(nP1, dtype=np.int64)
    parts_out, parts_om, parts_in = [], [], []
    M = dst_all.size
    for a in range(0, M, chunk):
        b = min(M, a + chunk)
        Pu = P_node[src_all[a:b]]
        Pv = P_node[dst_all[a:b]]
        cross = Pu != Pv
        if not cross.any():
            continue
        cu = Pu[cross].astype(np.int64)
        cv = Pv[cross].astype(np.int64)
        cd = dst_all[a:b][cross].astype(np.int64)
        ext_out_edges += np.bincount(cu, minlength=nP1)
        ext_in_edges += np.bincount(cv, minlength=nP1)
        parts_out.append(np.unique(cu * N + cd))
        parts_om.append(np.unique(cu * nmods + mod_id[cd]))
        parts_in.append(np.unique(cv * N + cd))

    def merged(parts, modulus):
        if not parts:
            return np.zeros(nP1, dtype=np.int64)
        u = np.unique(np.concatenate(parts))
        return np.bincount(u // modulus, minlength=nP1)
    return dict(n_out=merged(parts_out, N), n_out_mods=merged(parts_om, nmods), n_in=merged(parts_in, N),
                ext_out_edges=ext_out_edges, ext_in_edges=ext_in_edges)


# ----------------------------------------------------------------------------------------------------------
# dominator-tree Euler tour (single-entry subtrees)
# ----------------------------------------------------------------------------------------------------------
def dominator_euler(idom, dom_size, root):
    t0 = time.time()
    N = idom.size
    ids = np.arange(N, dtype=np.int32)
    nonroot = ids[ids != root]
    par = idom[nonroot]
    order = np.argsort(par, kind="stable")
    ch = nonroot[order].tolist()
    cnt = np.bincount(par, minlength=N)
    cptr = np.zeros(N + 1, dtype=np.int64)
    np.cumsum(cnt, out=cptr[1:])
    cp = cptr.tolist()
    tin = [0] * N
    euler = [0] * N
    t = 0
    stack = [root]
    while stack:
        v = stack.pop()
        tin[v] = t
        euler[t] = v
        t += 1
        s, e = cp[v], cp[v + 1]
        if e > s:
            stack.extend(ch[s:e])
    assert t == N, "dominator tree does not span all nodes"
    tin = np.array(tin, dtype=np.int32)
    euler = np.array(euler, dtype=np.int32)
    ds = dom_size.astype(np.int64)
    ok = np.all(tin[nonroot].astype(np.int64) + ds[nonroot] <= tin[idom[nonroot]].astype(np.int64) + ds[idom[nonroot]])
    ok2 = np.all(tin[nonroot] > tin[idom[nonroot]])
    log(f"dominator Euler tour built in {time.time()-t0:.1f}s; consistency ok={bool(ok and ok2)}")
    return tin, euler, bool(ok and ok2)


# ----------------------------------------------------------------------------------------------------------
# module-import cross-check (reads the archive .lean headers, read-only)
# ----------------------------------------------------------------------------------------------------------
IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([^\s]+)")


class ImportIndex:
    def __init__(self, src_root, cache_path=None):
        self.src = Path(src_root)
        self.cache = {}
        self.cache_path = cache_path
        if cache_path and Path(cache_path).exists():
            try:
                self.cache = pickle.loads(Path(cache_path).read_bytes())
            except Exception:
                self.cache = {}

    def save(self):
        if self.cache_path:
            Path(self.cache_path).write_bytes(pickle.dumps(self.cache))

    def imports(self, mod):
        if mod in self.cache:
            return self.cache[mod]
        p = lp(mod_path(self.src, mod))
        res = None
        try:
            if os.path.exists(p):
                imps = []
                in_block = False
                with open(p, "r", encoding="utf-8", errors="ignore") as f:
                    for i, line in enumerate(f):
                        if i > 6000:
                            break
                        s = line.strip().lstrip("\ufeff")
                        if in_block:
                            if "-/" in s:
                                in_block = False
                            continue
                        if not s or s.startswith("--"):
                            continue
                        if s.startswith("/-"):
                            if "-/" not in s[2:]:
                                in_block = True
                            continue
                        m = IMPORT_RE.match(line.lstrip("\ufeff"))
                        if m:
                            imps.append(m.group(1))
                            continue
                        if s.startswith("prelude"):
                            continue
                        break
                res = imps
        except OSError:
            res = None
        self.cache[mod] = res
        return res

    def closure(self, S_mods, cap=IMPORT_CAP):
        S_set = set(S_mods)
        seen = set(S_mods)
        stack = list(S_mods)
        out_mods, ext_imports, missing, direct_out = set(), set(), set(), set()
        capped = False
        while stack:
            m = stack.pop()
            imps = self.imports(m)
            if imps is None:
                missing.add(m)
                continue
            for im in imps:
                if im.split(".")[0] in EXT_LIB_ROOTS:
                    ext_imports.add(im)
                    continue
                if m in S_set and im not in S_set:
                    direct_out.add(im)
                if im in seen:
                    continue
                seen.add(im)
                if im not in S_set:
                    out_mods.add(im)
                    if len(out_mods) > cap:
                        capped = True
                        stack.clear()
                        break
                stack.append(im)
        return {"out_mods": out_mods, "direct_out": direct_out, "ext_imports": ext_imports, "missing": missing, "capped": capped}


_TEXT_CACHE = {}
_AUDIT_CACHE = {}
_COMMENT_BLOCK = re.compile(r"/-.*?-/", re.S)
_COMMENT_LINE = re.compile(r"--[^\n]*")
_AUDIT_PATS = {
    "sorry": re.compile(r"\bsorry\b"),
    "axiom": re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected)[ \t]+)?axiom\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "partial": re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable)[ \t]+)*partial\b"),
    "implemented_by": re.compile(r"implemented_by|@\[extern|@\[export"),
    "opaque": re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable)[ \t]+)*opaque\b"),
}


def read_module_text(src_root, mod):
    if mod in _TEXT_CACHE:
        return _TEXT_CACHE[mod]
    p = lp(mod_path(src_root, mod))
    txt = None
    try:
        if os.path.exists(p):
            with open(p, "r", encoding="utf-8", errors="ignore") as f:
                txt = f.read()
    except OSError:
        txt = None
    if len(_TEXT_CACHE) < 3000:
        _TEXT_CACHE[mod] = txt
    return txt


def audit_module(src_root, mod):
    """Counts of axiom-like / unsafe constructs in one module's source, after stripping comments. None if the file is missing."""
    if mod in _AUDIT_CACHE:
        return _AUDIT_CACHE[mod]
    txt = read_module_text(src_root, mod)
    if txt is None:
        res = None
    else:
        t = _COMMENT_LINE.sub("", _COMMENT_BLOCK.sub("", txt))
        res = {k: len(p.findall(t)) for k, p in _AUDIT_PATS.items()}
        res["bytes"] = len(txt)
    _AUDIT_CACHE[mod] = res
    return res


def source_audit(src_root, mods):
    tot = {k: 0 for k in _AUDIT_PATS}
    tot["bytes"] = 0
    found = missing = 0
    for m in mods:
        a = audit_module(src_root, m)
        if a is None:
            missing += 1
            continue
        found += 1
        for k in tot:
            tot[k] += a[k]
    tot["files_found"], tot["files_missing"] = found, missing
    return tot


def source_kind(src_root, mod, full_name):
    """HEURISTIC: look the declaration's short name up in its module's source file and report its keyword."""
    sn = short_name(full_name)
    last = sn.split(".")[-1]
    if not last or last.startswith("_"):
        return None
    text = read_module_text(src_root, mod)
    if text is None:
        return None
    pat = re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped)[ \t]+)*"
                     r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque)[ \t]+(?:[A-Za-z0-9_\u2080-\u2089'.]*\.)?"
                     + re.escape(last) + r"(?![A-Za-z0-9_\u2080-\u2089'])")
    m = pat.search(text)
    return m.group(1) if m else None


# ----------------------------------------------------------------------------------------------------------
# one full pipeline run on one graph variant
# ----------------------------------------------------------------------------------------------------------
def run_pipeline(args, ctx, mode, crosscheck_ids=None):
    import multiprocessing as mp
    xray, src_root, out = Path(args.xray), Path(args.src), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    T0 = time.time()
    N, umods, names = ctx["N"], ctx["umods"], ctx["names"]
    nmods = len(umods)
    aux = ctx["aux"]
    log(f"===== pipeline start: graph variant = {mode} =====")

    tin, euler, dom_ok = dominator_euler(ctx["idom"], ctx["dom_size"], ctx["root"])
    top_of_mod = np.array([SIX.index(m.split(".")[0]) if m.split(".")[0] in SIX else len(SIX) for m in umods], dtype=np.int8)
    lit_mod = np.array([bool(LIT_MOD_RE.search(m)) for m in umods], dtype=bool)

    # work files: raw graph first (needed for the semantic verification in the refined run too)
    zero_ghost = np.zeros(N, dtype=bool)
    work_raw = out / "c2_scratch_work_raw.npz"
    np.savez(work_raw, indptr=ctx["indptr"], indices=ctx["indices"], mod_id=ctx["mod_id"], aux=aux,
             top_id=top_of_mod[ctx["mod_id"]], euler=euler, ghost=zero_ghost)
    verified, refinement = None, None
    if mode == "raw":
        work_npz = work_raw
        mod_id, ghost = ctx["mod_id"], zero_ghost
        init_state(work_npz)
        verified = verify_semantics(ctx, src_root)
    else:
        init_state(work_raw)
        verified = verify_semantics(ctx, src_root)
        indptr2, indices2, ghost, mod_id, refinement = refine_graph(ctx)
        work_npz = out / "c2_scratch_work_refined.npz"
        np.savez(work_npz, indptr=indptr2, indices=indices2, mod_id=mod_id, aux=aux,
                 top_id=top_of_mod[mod_id], euler=euler, ghost=ghost)
        del indptr2, indices2
        init_state(work_npz)
        # sanity of the refined graph: every non-ghost node is still reachable from the root
        r = _bfs(np.zeros(N, dtype=bool), np.array([ctx["root"]]))
        refinement["reachable_from_root_after_refinement"] = int(r.size)
        refinement["expected_reachable"] = int(N - ghost.sum())
        log(f"refined graph: reachable from root {r.size:,} (expected {N - int(ghost.sum()):,})")
    verified["dominator_euler_consistent"] = dom_ok
    top_id = top_of_mod[mod_id]
    lit_node = lit_mod[mod_id]
    nghost = int(ghost.sum())
    log(f"literature/statement-module regex matches {int(lit_mod.sum()):,} modules / {int(lit_node.sum()):,} declarations")

    # ---- vectorised direct-boundary scans on every directory depth and on single modules
    src_all, dst_all = W["src_all"], W["indices"]
    has_node = np.bincount(mod_id[~ghost], minlength=nmods) > 0
    fams = [("d2", 2), ("d3", 3), ("d4", 4), ("d5", 5), ("d6", 6), ("mod", None)]
    scans, P_nodes = {}, {}
    for fam, k in fams:
        t1 = time.time()
        pnames, pmap = build_prefix_maps(umods, k)
        nP = len(pnames)
        P = pmap[mod_id].astype(np.int32)
        P[ghost] = nP                                   # ghost nodes go to a dummy group that is never selected
        sc = scan_partition(P, nP + 1, src_all, dst_all, mod_id, nmods, N)
        sc = {kk: vv[:nP] for kk, vv in sc.items()}
        sc["names"] = pnames
        sc["size"] = np.bincount(P, minlength=nP + 1)[:nP]
        sc["n_mods"] = np.bincount(pmap[has_node], minlength=nP)
        sc["n_main"] = np.bincount(P[~aux], minlength=nP + 1)[:nP]
        sc["n_lit"] = np.bincount(P[lit_node], minlength=nP + 1)[:nP]
        sc["top_ok"] = np.array([n.split(".")[0] in SIX for n in pnames], dtype=bool)
        scans[fam] = sc
        P_nodes[fam] = P
        log(f"scan {fam}: {nP:,} prefixes in {time.time()-t1:.1f}s")
    grp = {}
    for fam, _ in fams:
        P = P_nodes[fam]
        nP = len(scans[fam]["names"])
        order = np.argsort(P, kind="stable").astype(np.int32)
        starts = np.zeros(nP + 1, dtype=np.int64)
        np.cumsum(scans[fam]["size"], out=starts[1:])
        grp[fam] = (order, starts)

    def S_of(fam, pid):
        order, starts = grp[fam]
        return order[starts[pid]:starts[pid + 1]].copy()

    # ---- candidate lists
    cands, tasks = {}, []

    def add_cand(key, family, label, S, extra=None, **tk):
        meta = {"id": key, "family": family, "label": label, "size_nodes": int(S.size)}
        if extra:
            meta.update(extra)
        cands[key] = meta
        t = {"key": key, "S": S}
        t.update(tk)
        tasks.append(t)

    quick = args.quick
    sc = scans["d2"]
    for pid in np.flatnonzero(sc["top_ok"] & (sc["size"] > 0)):
        add_cand(f"d2:{sc['names'][pid]}", "depth2", sc["names"][pid], S_of("d2", pid), {"prefix": sc["names"][pid], "depth": 2, "vec_pid": int(pid)})
    sc = scans["d3"]
    sel3 = np.flatnonzero(sc["top_ok"] & (sc["size"] >= 20))
    if quick:
        sel3 = sel3[np.argsort(-sc["size"][sel3])[:40]]
    for pid in sel3:
        add_cand(f"d3:{sc['names'][pid]}", "depth3", sc["names"][pid], S_of("d3", pid), {"prefix": sc["names"][pid], "depth": 3, "vec_pid": int(pid)})
    gem_sig = {}
    for fam, k in fams:
        sc = scans[fam]
        sel = np.flatnonzero(sc["top_ok"] & (sc["size"] >= GEM_MIN_DECLS) & (sc["n_out"] <= GEM_RELAXED))
        log(f"gem screen {fam}: {sel.size} prefixes with >= {GEM_MIN_DECLS} decls and <= {GEM_RELAXED} external decls")
        if quick:
            sel = sel[np.argsort(-sc["size"][sel])[:30]]
        for pid in sel:
            S = S_of(fam, pid)
            sig = (int(S.size), int(S[0]), int(S[-1]), int(S.astype(np.int64).sum()))
            key = f"{fam}:{sc['names'][pid]}"
            if sig in gem_sig:
                cands[gem_sig[sig]].setdefault("also_as", []).append(key)
                continue
            gem_sig[sig] = key
            if key in cands:
                cands[key]["gem_screen"] = True
                continue
            add_cand(key, "gem", sc["names"][pid], S, {"prefix": sc["names"][pid], "depth": (k if k else 99), "vec_pid": int(pid), "vec_fam": fam})
    # pillars (module regex, name regex, union)
    for p in PILLARS:
        mmask = None
        if p["mod_re"]:
            pat = re.compile(p["mod_re"])
            mod_hit = np.array([bool(pat.search(m)) for m in umods], dtype=bool)
            mmask = mod_hit[mod_id] & ~ghost
        nmask = ctx["pil_name"].get(p["id"])
        if nmask is not None:
            nmask = nmask & ~ghost
        variants = []
        if mmask is not None:
            variants.append(("module-path", mmask))
        if nmask is not None:
            variants.append(("decl-name", nmask))
        if mmask is not None and nmask is not None:
            variants.append(("module-path OR decl-name", mmask | nmask))
        for vname, msk in variants:
            S = np.flatnonzero(msk).astype(np.int32)
            if S.size == 0:
                continue
            add_cand(f"pillar:{p['id']}:{vname}", "pillar", f"{p['title']} [{vname}]", S,
                     {"pillar": p["id"], "variant": vname, "title": p["title"], "primary": p["primary"], "classification": p["label"], "note": p["note"],
                      "mod_re": p["mod_re"], "name_re": p["name_re"]})
    # case studies: footprint of the A2 chains (cross-reference to Mission C1) -- always analysed, whatever their boundary
    ds = ctx["dom_size"].astype(np.int64)
    for pref in CASE_PREFIXES:
        mod_hit = np.array([(m == pref or m.startswith(pref + ".")) for m in umods], dtype=bool)
        S = np.flatnonzero(mod_hit[mod_id] & ~ghost).astype(np.int32)
        if S.size:
            add_cand(f"case:prefix:{pref}", "case", pref, S, {"case_kind": "module-prefix", "prefix": pref})
    wanted = set(CASE_NODES)
    found = {n: i for i, n in enumerate(names) if n in wanted}
    for n in CASE_NODES:
        v0 = found.get(n)
        if v0 is None:
            log(f"   case study node not in DAG: {n}")
            continue
        add_cand(f"case:cone:{n}", "case", f"{n}  [dependency cone, S={{v}}]", np.array([v0], dtype=np.int32), {"case_kind": "node-cone", "case_node": int(v0)})
        if ds[v0] >= 2:
            a0 = int(tin[v0])
            key0 = f"case:dom:{n}"
            cands[key0] = {"id": key0, "family": "case", "label": f"{n}  [dominated cone D(v)]", "case_kind": "dominator-cone",
                           "case_node": int(v0), "size_nodes": int(ds[v0])}
            tasks.append({"key": key0, "euler_range": (a0, a0 + int(ds[v0])), "skip_in": True, "closure_max_nout": None, "top_entries": 1})
    # dominator-rooted candidates
    allmask = (ds >= DOM_MIN) & (np.arange(N) != ctx["root"])
    dom_c = np.flatnonzero(allmask)
    ndom_all = int(dom_c.size)
    if quick:
        dom_c = dom_c[np.argsort(-ds[dom_c])[:150]]
    log(f"dominator-rooted candidates: {ndom_all:,} nodes with dom_size >= {DOM_MIN}; analysing {dom_c.size:,}")
    for v in dom_c:
        a = int(tin[v])
        key = f"dom:{int(v)}"
        cands[key] = {"id": key, "family": "dom", "label": names[int(v)], "root_node": int(v), "size_nodes": int(ds[v])}
        tasks.append({"key": key, "euler_range": (a, a + int(ds[v])), "skip_in": True, "closure_max_nout": GEM_RELAXED, "top_entries": 1})
    for t in tasks:
        fam_ = cands[t["key"]]["family"]
        if fam_ in ("depth2", "depth3", "pillar", "gem"):
            t.setdefault("closure_max_nout", None)
        if fam_ in ("depth2", "pillar", "gem"):
            t["top_entries"] = ENT_ALL
    log(f"{len(tasks):,} analysis tasks")
    tasks.sort(key=lambda t: -cands[t["key"]]["size_nodes"])
    del P_nodes, grp

    # ---- run tasks
    results = {}
    nw = max(1, args.workers)
    t1 = time.time()
    if nw == 1:
        for i, t in enumerate(tasks):
            r = run_task(t)
            results[r["key"]] = r
    else:
        ctxp = mp.get_context("spawn")
        with ctxp.Pool(processes=nw, initializer=init_state, initargs=(str(work_npz),)) as pool:
            for i, r in enumerate(pool.imap_unordered(run_task, tasks, chunksize=1)):
                results[r["key"]] = r
                if (i + 1) % 500 == 0 or (i + 1) == len(tasks):
                    log(f"  analysed {i+1}/{len(tasks)}  ({time.time()-t1:.0f}s)")
    errs = [r for r in results.values() if "error" in r]
    log(f"analysis done in {time.time()-t1:.0f}s; errors={len(errs)}")
    for e in errs[:5]:
        log(f"   ERROR {e['key']}: {e['error']}")

    # ---- cross-validation: per-candidate exact numbers vs the independent vectorised scan
    mism = []
    for key, r in results.items():
        if "error" in r:
            continue
        m = cands[key]
        if "vec_pid" in m:
            fam = m.get("vec_fam") or ("d2" if m["family"] == "depth2" else "d3")
            for fld in ("n_out", "n_in", "n_out_mods", "size", "n_mods", "n_main"):
                a_, b_ = int(r[fld]), int(scans[fam][fld][m["vec_pid"]])
                if a_ != b_:
                    mism.append((key, fld, a_, b_))
    verified["vector_vs_per_candidate_mismatches"] = len(mism)
    verified["vector_vs_per_candidate_compared"] = int(sum(1 for k_ in results if "vec_pid" in cands[k_] and "error" not in results[k_]))
    log(f"vectorised-vs-per-candidate cross-validation: {verified['vector_vs_per_candidate_compared']} compared, {len(mism)} mismatches {mism[:3]}")
    dom_checked = dom_bad = 0
    for key, r in results.items():
        if cands[key]["family"] != "dom" or "error" in r or "closure" not in r or dom_checked >= 25:
            continue
        dom_checked += 1
        full = _bfs(np.zeros(N, dtype=bool), np.array([cands[key]["root_node"]]))
        if full.size != r["size"] + r["closure"]:
            dom_bad += 1
    verified["dominator_reach_identity_checked"], verified["dominator_reach_identity_violations"] = dom_checked, dom_bad

    # ---- assemble records
    def namefmt(i):
        return short_name(names[i])

    def mod_of(i):
        return umods[int(mod_id[i])]

    recs = []
    for key, m in cands.items():
        r = results.get(key)
        if r is None or "error" in r:
            continue
        rec = dict(m)
        rec.update({k: r[k] for k in ("size", "n_mods", "n_main", "n_out", "n_out_mods", "n_ext_edges_out") if k in r})
        for k in ("n_in", "n_ext_edges_in"):
            if k in r:
                rec[k] = r[k]
        if "closure" in r:
            rec["closure"], rec["closure_main"], rec["closure_mods"] = r["closure"], r["closure_main"], r["closure_mods"]
            rec["closure_by_top"] = {TOPS[i]: c for i, c in enumerate(r["closure_by_top"]) if c}
            rec["score_closure"] = rec["size"] / (rec["size"] + rec["closure"]) if rec["size"] else 0.0
        rec["score_out"] = rec["size"] / (1 + rec["n_out"])
        rec["bout"] = [{"name": namefmt(v), "module": mod_of(v), "used_by_S_decls": c, "aux": bool(aux[v])} for v, c in r.get("bout", [])]
        rec["bout_complete"] = bool(len(r.get("bout", [])) == r["n_out"])
        if "entries" in r:
            rec["entries_all"] = [(int(v), int(c)) for v, c in r["entries"]]
        recs.append(rec)
    Smap = {t["key"]: t["S"] for t in tasks if "S" in t}
    for rec in recs:
        if rec["family"] in ("depth2", "depth3", "gem"):
            fam = rec.get("vec_fam") or ("d2" if rec["family"] == "depth2" else "d3")
            rec["n_lit"] = int(scans[fam]["n_lit"][rec["vec_pid"]])
            rec["namespace"] = rec["prefix"].split(".")[0]
        elif rec["family"] == "pillar":
            S_p = Smap[rec["id"]]
            rec["n_lit"] = int(lit_node[S_p].sum())
            rec["namespace"] = "(regex-defined)"
            mids, mc = np.unique(mod_id[S_p], return_counts=True)
            comp = collections.Counter()
            for mi, c in zip(mids, mc):
                comp[".".join(umods[int(mi)].split(".")[:4])] += int(c)
            rec["composition_depth4"] = comp.most_common(6)
        elif rec["family"] == "case":
            if rec["id"].startswith("case:dom:"):
                a = int(tin[rec["case_node"]])
                Sc = euler[a:a + int(ds[rec["case_node"]])]
                Sc = Sc[~ghost[Sc]]
            else:
                Sc = Smap[rec["id"]]
            rec["n_lit"] = int(lit_node[Sc].sum())
            rec["namespace"] = "(case study)"
        elif rec["family"] == "dom":
            a = int(tin[rec["root_node"]])
            Sd = euler[a:a + int(ds[rec["root_node"]])]
            Sd = Sd[~ghost[Sd]]
            rec["n_lit"] = int(lit_node[Sd].sum())
            rec["namespace"] = TOPS[int(top_id[rec["root_node"]])]
            rec["root_module"] = mod_of(rec["root_node"])
            rec["root_dom_size_raw"] = int(ds[rec["root_node"]])
        rec["lit_share"] = rec.get("n_lit", 0) / rec["size"] if rec["size"] else 0.0
    by_id = {r["id"]: r for r in recs}

    # ---- entry statistics for pillars, depth-2 (size>=1000), and the best gems
    def gem_pool():
        return [r for r in recs if r["family"] in ("gem", "depth2", "depth3") and r["size"] >= GEM_MIN_DECLS
                and r["n_out"] <= GEM_RELAXED and "closure" in r]
    gems_ranked = sorted(gem_pool(), key=lambda r: (-r["score_closure"], -r["size"]))
    ENT_K = ENT_ALL                                      # non-auxiliary entries examined per target (all of them, up to the cap)
    es_targets = []
    for r in recs:
        if r["family"] == "pillar":
            es_targets.append((r["id"], ENT_K))
        elif r["family"] == "depth2" and r["size"] >= 1000:
            es_targets.append((r["id"], ENT_K))
    for r in gems_ranked[:80]:
        es_targets.append((r["id"], ENT_K))
    dom_gems = [r for r in recs if r["family"] == "dom" and "closure" in r and r["n_out"] <= GEM_RELAXED and r["size"] >= DOM_MIN]
    # dominator-tree cluster structure among the gems: nearest gem ancestor (cone nested inside a bigger gem cone)
    gem_node_set = {r["root_node"]: r for r in dom_gems}
    idom_a = ctx["idom"]
    for r in dom_gems:
        p, parent = int(idom_a[r["root_node"]]), None
        while p != int(idom_a[p]):
            if p in gem_node_set:
                parent = p
                break
            p = int(idom_a[p])
        r["dom_parent_gem"] = namefmt(parent) if parent is not None else None
        r["dom_parent_id"] = f"dom:{parent}" if parent is not None else None
        r["_parent_node"] = parent
        r["dom_nested_gems"] = 0
    for r in dom_gems:
        p = r["_parent_node"]
        while p is not None:
            gem_node_set[p]["dom_nested_gems"] += 1
            p = gem_node_set[p]["_parent_node"]
    for r in dom_gems:
        r.pop("_parent_node", None)
    log(f"entry-statistics targets: {len(es_targets)}; dominator gems (<= {GEM_RELAXED} ext deps, >= {DOM_MIN} decls): {len(dom_gems)}")
    es_tasks, seen_es = [], set()
    for key, K in es_targets:
        if key in seen_es:
            continue
        seen_es.add(key)
        ents = [(v, c) for v, c in by_id[key].get("entries_all", []) if not aux[v]][:K]
        if ents and key in Smap:
            es_tasks.append({"kind": "entry_stats", "key": key, "S": Smap[key], "entries": [v for v, _ in ents], "full_first": 8})
    es_res = {}
    t2 = time.time()
    if es_tasks:
        if nw == 1:
            for t in es_tasks:
                r = run_task(t)
                es_res[r["key"]] = r
        else:
            ctxp = mp.get_context("spawn")
            with ctxp.Pool(processes=nw, initializer=init_state, initargs=(str(work_npz),)) as pool:
                for r in pool.imap_unordered(run_task, es_tasks, chunksize=1):
                    es_res[r["key"]] = r
    log(f"entry statistics done in {time.time()-t2:.0f}s ({len(es_res)} candidates)")
    es_ids = {k for k, _ in es_targets}
    dom_for_kind = {r["id"] for r in sorted(dom_gems, key=lambda r: -r["size"])[:300]}
    do_kind = not args.no_kind and mode == "refined"
    n_kind = 0
    for rec in recs:
        fan = dict(rec.get("entries_all", []))
        stat_by_node = {e["node"]: e for e in es_res.get(rec["id"], {}).get("entries", [])}
        nonaux = [v for v, _ in rec.get("entries_all", []) if not aux[v]]

        def mk_entry(v, with_kind):
            e = {"name": namefmt(v), "module": mod_of(v), "fanin_from_outside": int(fan[v]), "global_dom_size_raw": int(ctx["dom_size"][v])}
            if v in stat_by_node:
                e.update({k: stat_by_node[v][k] for k in ("desc_in_S", "reach_total", "reach_in_S", "reach_main") if k in stat_by_node[v]})
            if with_kind:
                nonlocal_counter[0] += 1
                e["kind"] = source_kind(str(src_root), e["module"], names[v])
            return e
        nonlocal_counter = [0]
        is_es = rec["id"] in es_ids
        # (a) the entries used by the most outside declarations
        rec["entries_top"] = [mk_entry(v, do_kind and is_es) for v in nonaux[:8 if rec["family"] == "pillar" else 5]]
        # (b) root/entry THEOREMS: among the 40 non-auxiliary entries with the largest cone inside S, those whose source keyword is theorem/lemma
        thm = []
        if is_es and stat_by_node and do_kind:
            by_cone = sorted([v for v in nonaux if v in stat_by_node], key=lambda v: (-stat_by_node[v]["desc_in_S"], -fan[v]))[:40]
            for v in by_cone:
                e = mk_entry(v, True)
                if e.get("kind") in ("theorem", "lemma"):
                    thm.append(e)
        rec["entry_theorems"] = thm[:8]
        n_kind += nonlocal_counter[0]
        rec.pop("entries_all", None)
        if rec["family"] == "dom":
            v = rec["root_node"]
            rec["entry"] = {"name": namefmt(v), "module": mod_of(v),
                            "kind": source_kind(str(src_root), mod_of(v), names[v]) if (do_kind and rec["id"] in dom_for_kind) else None,
                            "reach_total": rec["size"] + rec.get("closure", 0)}
            n_kind += int(do_kind and rec["id"] in dom_for_kind)
    log(f"source-kind lookups: {n_kind}")

    # ---- source audit (sorry / axiom / native_decide / unsafe ...) of the files behind the best candidates [PROVED/EXACT SOURCE, regex level]
    if do_kind:
        t4 = time.time()
        aud_targets = list(gems_ranked[:80]) + [r for r in recs if r["family"] == "pillar"] + \
            [r for r in dom_gems if r["n_out"] <= GEM_STRICT and r["size"] <= 200_000]
        n_aud = 0
        for r in aud_targets:
            if r["n_mods"] > 2500 or "source_audit" in r:
                continue
            if r["family"] == "dom":
                a = int(tin[r["root_node"]])
                S_a = euler[a:a + int(ds[r["root_node"]])]
                S_a = S_a[~ghost[S_a]]
            else:
                S_a = Smap[r["id"]]
            r["source_audit"] = source_audit(str(src_root), [umods[int(i)] for i in np.unique(mod_id[S_a])])
            n_aud += 1
        log(f"source audits: {n_aud} candidates in {time.time()-t4:.0f}s")

    # ---- module-import level cross-check
    ii = ImportIndex(src_root, out / "c2_scratch_imports.pkl")
    xcheck = []
    if crosscheck_ids is not None:
        pick = [k for k in crosscheck_ids if k in by_id]
    else:
        pick = [r["id"] for r in gems_ranked[:10]]
        pick += [r["id"] for r in sorted([r for r in dom_gems if r["n_out"] <= GEM_STRICT], key=lambda r: -r["size"])[:4]]
        pick += [r["id"] for r in recs if r["family"] == "pillar" and r["variant"] == "module-path" and
                 r["pillar"] in ("hironaka", "poitou_tate", "galois_cohomology", "etale", "zarhin")]
        pick = list(dict.fromkeys(pick))
    mod_decl_count = np.bincount(mod_id[~ghost], minlength=nmods)
    if args.no_crosscheck:
        pick = []
    log(f"module-import cross-check for {len(pick)} candidates (import closure capped at {IMPORT_CAP} outside modules)")
    for key in pick:
        rec = by_id[key]
        if rec["family"] == "dom":
            a = int(tin[rec["root_node"]])
            S = euler[a:a + int(ds[rec["root_node"]])]
            S = S[~ghost[S]]
        else:
            S = Smap[key]
        Smods = sorted({umods[int(i)] for i in np.unique(mod_id[S])})
        t3 = time.time()
        c = ii.closure(Smods)
        inS = np.zeros(N, dtype=bool)
        inS[S] = True
        d_ = _gather_dst(S)
        bo_ = np.unique(d_[~inS[d_]])
        cl = _bfs(inS, bo_) if bo_.size else np.empty(0, dtype=np.int32)
        decl_mods = {umods[int(i)] for i in np.unique(mod_id[cl])} if cl.size else set()
        in_dag_import = {m for m in c["out_mods"] if m in ctx["mod_to_id"]}
        not_covered = sorted(decl_mods - c["out_mods"] - set(Smods)) if not c["capped"] else None
        imp_decls = int(sum(int(mod_decl_count[ctx["mod_to_id"][m]]) for m in in_dag_import))
        xcheck.append({
            "id": key, "label": rec["label"], "family": rec["family"], "S_modules": len(Smods), "S_decls": rec["size"],
            "files_missing_in_S": len(c["missing"]),
            "direct_archive_import_modules_outside_S": len(c["direct_out"]),
            "decl_level_direct_out_modules": rec["n_out_mods"],
            "decl_level_closure_decls": rec["closure"], "decl_level_closure_modules": len(decl_mods),
            "import_closure_modules_total": len(c["out_mods"]), "import_closure_modules_in_dag": len(in_dag_import),
            "import_closure_decls_in_dag": imp_decls, "import_closure_capped": bool(c["capped"]),
            "decl_closure_modules_not_covered_by_imports": (len(not_covered) if not_covered is not None else None),
            "not_covered_examples": (not_covered[:5] if not_covered else []),
            "external_library_imports": len(c["ext_imports"]), "imports_all_of_Mathlib": bool("Mathlib" in c["ext_imports"]),
            "external_import_roots": sorted({x.split(".")[0] for x in c["ext_imports"]}),
            "direct_out_module_examples": sorted(c["direct_out"])[:8], "seconds": round(time.time() - t3, 1)})
        log(f"   {key[:80]}: S_mods={len(Smods)} import_direct_out={len(c['direct_out'])} import_closure={len(c['out_mods'])}{'+' if c['capped'] else ''} "
            f"vs decl_closure_mods={len(decl_mods)} not_covered={None if not_covered is None else len(not_covered)} ({time.time()-t3:.0f}s)")
    ii.save()

    # ---- assemble report
    meta = {
        "graph_variant": mode,
        "generated": datetime.datetime.now().isoformat(timespec="seconds"),
        "script": "mathlib_extraction_scanner.py", "inputs": {"xray_dir": str(xray), "archive_src": str(src_root)},
        "thresholds": {"gem_min_decls": GEM_MIN_DECLS, "strict": GEM_STRICT, "mid": GEM_MID, "relaxed": GEM_RELAXED,
                       "dominator_min": DOM_MIN, "import_cap": IMPORT_CAP, "quick": bool(args.quick)},
        "graph": {"N": N, "M": int(W["indices"].size), "root": names[ctx["root"]], "modules": nmods, "ghost_nodes_removed": nghost,
                  "aux_decls_heuristic": int(aux.sum()), "literature_statement_modules_heuristic": int(lit_mod.sum()),
                  "literature_statement_decls_heuristic": int(lit_node.sum())},
        "verified_semantics": verified, "refinement": refinement,
        "dominator_candidates": {"nodes_with_dom_size_ge_min": ndom_all, "analysed": int(dom_c.size)},
        "pillar_regexes": [{k: p[k] for k in ("id", "title", "primary", "label", "note", "mod_re", "name_re")} for p in PILLARS],
        "seconds_total": round(time.time() - T0, 1),
        "errors": [{"key": e["key"], "error": e["error"]} for e in errs],
    }
    allpref = {}
    for fam, k in fams:
        sc = scans[fam]
        sel = np.flatnonzero(sc["top_ok"] & (sc["size"] >= (1 if fam in ("d2", "d3") else GEM_MIN_DECLS)))
        allpref[fam] = [{"prefix": sc["names"][i], "size": int(sc["size"][i]), "n_mods": int(sc["n_mods"][i]), "n_main": int(sc["n_main"][i]),
                         "n_out": int(sc["n_out"][i]), "n_out_mods": int(sc["n_out_mods"][i]), "n_in": int(sc["n_in"][i]),
                         "ext_edges_out": int(sc["ext_out_edges"][i]), "ext_edges_in": int(sc["ext_in_edges"][i]), "n_lit": int(sc["n_lit"][i])}
                        for i in sel]
    report = {"meta": meta, "candidates": recs, "direct_scan_all_prefixes": allpref, "import_crosscheck": xcheck}
    log(f"===== pipeline {mode} done in {time.time()-T0:.0f}s =====")
    return report


# ----------------------------------------------------------------------------------------------------------
# rendering
# ----------------------------------------------------------------------------------------------------------
def f(n):
    return f"{n:,}"


def pct(x):
    return f"{100*x:.1f}%"


def trunc(s, n=70):
    return s if len(s) <= n else s[: n - 1] + "\u2026"


def md_table(header, rows):
    out = ["| " + " | ".join(header) + " |", "|" + "|".join("---:" if i else "---" for i in range(len(header))) + "|"]
    for r in rows:
        out.append("| " + " | ".join(str(x) for x in r) + " |")
    return "\n".join(out)


def raw_cols(r, raw_by_id):
    x = raw_by_id.get(r["id"]) if raw_by_id else None
    if not x:
        return ["\u2014", "\u2014"]
    return [f(x["n_out"]), f(x["closure"]) if "closure" in x else "\u2014"]


def row_basic(r, raw_by_id=None):
    row = [f"`{trunc(r['label'], 96)}`", f(r["size"]), f(r["n_mods"]), f(r["n_out"]), f(r["n_in"]) if "n_in" in r else "-",
           f(r["closure"]) if "closure" in r else "-", f"{r['score_out']:.1f}",
           f"{r['score_closure']:.3f}" if "score_closure" in r else "-", pct(r["lit_share"])]
    if raw_by_id is not None:
        row += raw_cols(r, raw_by_id)
    return row


HDR_BASIC = ["subgraph S", "\\|S\\|", "modules", "\\|\u2202out\\|", "\\|\u2202in\\|", "\\|Cl(S)\\|", "\\|S\\|/(1+\\|\u2202out\\|)", "\\|S\\|/(\\|S\\|+\\|Cl\\|)", "lit%"]
HDR_RAW = ["raw \\|\u2202out\\|", "raw \\|Cl\\|"]


def audit_str(r):
    a = r.get("source_audit")
    if not a:
        return "\u2014"
    s = f"{a['sorry']}/{a['axiom']}"
    other = a["native_decide"] + a["unsafe"] + a["implemented_by"] + a["opaque"] + a["partial"]
    if other:
        s += f" (+{other} other)"
    if a["files_missing"]:
        s += f" ({a['files_missing']} files missing)"
    return s


def render(rep, raw, out, narrative_path):
    meta, recs = rep["meta"], rep["candidates"]
    raw_by_id = {r["id"]: r for r in raw["candidates"]} if raw else None
    v = meta["verified_semantics"]
    rf = meta.get("refinement") or {}
    th = meta["thresholds"]
    DOM_CAP = 200_000
    L = []
    A = L.append
    A("# MATHLIB EXTRACTION SCAN \u2014 Mission C2 (Wave 3, `LeanXRay` Vylep\u0161en\u00ed 3)\n")
    A(f"*Generated {meta['generated']} by `mathlib_extraction_scanner.py` (compute {meta['seconds_total']} s refined"
      + (f" + {raw['meta']['seconds_total']} s raw" if raw else "") + "). Every count is an exact computation on the 1,264,848-declaration DAG unless labelled otherwise.*\n")
    A("Label legend: **[EXACT GRAPH COMPUTATION]** exact count on the DAG; **[PROVED/EXACT SOURCE]** read directly from archive source text; "
      "**[HEURISTIC]** regex/name-based classification; **[CONJECTURE/OPEN]** not established.\n")
    A("**Two graph variants.** `raw` = the DAG exactly as stored (literal reading of the specification). `refined` = the same DAG after correcting one artifact class (lazily generated equation lemmas, \u00a70b). "
      "**All tables show `refined` numbers; where a `raw` column pair is shown it gives the raw \u2202out and |Cl| for comparison.**\n")
    # ---------------------------------------------------------------- 0 verified semantics
    A("## 0. Verified semantics of the inputs (checked before any count was trusted)\n")
    A(f"- **[EXACT GRAPH COMPUTATION]** `dag_cache.npz` holds `indptr` (int64, N+1), `indices` (int32, M), `type_deg`, `val_deg` (int32, N) and `root_id`; "
      f"`dominators_cache.npz` holds `idom`, `dom_size` (int32, N). N = **{f(v['N'])}**, M = **{f(v['M'])}**, root = `{v['root']}`.")
    A(f"- Node *i* is line *i* of `dag_names.tsv` (`name<TAB>module`). Edge **u \u2192 v means \"u's type or value mentions v\" (u *uses* v)**. Checked against archive SOURCE: "
      + "; ".join(f"{k}: **{val}**" for k, val in v["direction_checks"].items()) + ".")
    A(f"- Edges are de-duplicated per source and loop-free: self-loops = {v['self_loops']}, duplicate (u,v) pairs = {v['duplicate_edges']}; "
      f"`out_degree \u2264 type_deg + val_deg` for every node = {v['out_degree_le_type_plus_val_deg']} (`type_deg`/`val_deg` count raw occurrences, `indices` is the de-duplicated union).")
    A(f"- All nodes are reachable from the root: BFS reaches **{f(v['reachable_from_root'])}** of {f(v['N'])} in {v['bfs_levels_from_root']} levels.")
    A(f"- **Mathlib / Init / Std / Lean declarations are NOT nodes**: modules in external libraries = {v['external_library_module_names']}, "
      f"nodes with an external-library module = {v['nodes_with_external_library_module']}, nodes with a `Nat./List./Real./Mathlib./Std./Lean./Init.` name root = {v['decl_name_roots_in_external_libs']}. "
      f"Hence every \u2202out count below is an *archive* count; **dependencies on Mathlib are invisible in this DAG** (visible only in `import` lines, \u00a78).")
    A(f"- Module \u2192 source path: module `A.B.C` is `src/A/B/C.lean`; {v['module_file_mapping_sample']['found_on_disk']}/{v['module_file_mapping_sample']['sampled']} randomly sampled modules exist on disk; "
      f"`ArcPropositionAlternative` and `ThmEFull` are in the DAG and on disk.")
    A(f"- Dominator data: `idom[root]=root` {v['idom_root_is_root']}; `dom_size[root]=N` {v['dom_size_root_equals_N']}; "
      f"`dom_size[v] = 1 + \u03a3 dom_size(children)` for **all** nodes = {v['dom_size_equals_1_plus_children_sum_all_nodes']}; Euler-tour consistency = {v.get('dominator_euler_consistent')}. "
      f"Semantic spot-checks (`N \u2212 |reach from root avoiding v| = dom_size[v]`): "
      + "; ".join(f"`{trunc(s['node'], 44)}` {s['N_minus_reach_avoiding_node']}=={s['dom_size']} **{s['match']}**" for s in v["dominator_spot_checks"]) + ".")
    A(f"- Two independent implementations agree: the vectorised direct-boundary scan and the per-candidate analysis give identical (size, #modules, #non-aux, \u2202out, \u2202in, \u2202out-modules) on "
      f"**{f(v['vector_vs_per_candidate_compared'])}** candidates with **{v['vector_vs_per_candidate_mismatches']}** mismatches "
      + (f"(raw variant: {f(raw['meta']['verified_semantics']['vector_vs_per_candidate_compared'])} compared, {raw['meta']['verified_semantics']['vector_vs_per_candidate_mismatches']} mismatches)" if raw else "")
      + f". Dominator cones: |reach(v)| = |D(v)| + |Cl(D(v))| verified on {v['dominator_reach_identity_checked']} of them with {v['dominator_reach_identity_violations']} violations.\n")
    # ---------------------------------------------------------------- 0b artifact class
    A("## 0b. The artifact class that the `refined` variant corrects\n")
    if rf:
        pc = rf["lazy_pattern_counts"]
        A(f"**[EXACT GRAPH COMPUTATION]** Lean generates equation/congruence lemmas *on demand*, in whichever module first needs them. The DAG therefore contains {f(rf['lazy_named_nodes'])} nodes named "
          f"`f.eq_N` ({f(pc.get('eq_N', 0))}), `f.congr_simp` ({f(pc.get('congr_simp', 0))}), `f.splitter` ({f(pc.get('splitter', 0))}), `f.eq_def` ({f(pc.get('eq_def', 0))}), `f.induct` ({f(pc.get('induct', 0))}), \u2026 "
          f"whose recorded *module* is simply the first module that needed them.")
        A(f"- **R1 (re-attribution)**: {f(rf['R1_nodes_reattributed_to_base_module'])} non-private such nodes have a base `f` that is a DAG node living in a *different* module; they are re-attributed to the module of `f` "
          f"({f(rf['R1_raw_edges_into_reattributed_nodes'])} raw edges point at them). Private names embed the generating module and are left alone "
          f"(embedded module = recorded module for {rf['private_lazy_nodes_embedded_module_equals_recorded'][0]}/{rf['private_lazy_nodes_embedded_module_equals_recorded'][1]} of them).")
        A(f"- **R2 (foreign artifacts)**: {rf['R2_foreign_sink_artifacts_removed']} nodes are equation lemmas of non-archive functions (base is not a DAG node, e.g. `ValuationSubring.decompositionSubgroup.eq_1`, "
          f"`AlgebraicGeometry.Scheme.IdealSheafData.mkOfMemSupportIff.congr_simp`) and only point at other such nodes; they are Mathlib-side artifacts, **not archive declarations**, so by the specification (\"excluding Mathlib/Std/Init/Lean\") they are removed "
          f"({rf['R2_raw_edges_into_removed_nodes']} raw edges). {rf['base_not_in_dag_but_depends_on_archive_nodes_kept']} further nodes with a foreign base depend on archive nodes and are kept. "
          f"After R2, {f(rf['reachable_from_root_after_refinement'])} nodes are still reachable from the root (expected {f(rf['expected_reachable'])}).")
        A(f"- **Evidence that this is the right correction** (module-import cross-check, \u00a78): on the raw graph some declaration-level closure modules are *not* in the import closure of S (`not covered`, impossible for a real dependency); "
          f"on the refined graph there are none. Edges: raw {f(rf['edges_raw'])} \u2192 refined {f(rf['edges_refined'])}.\n")
    # ---------------------------------------------------------------- 1 method
    A("## 1. Definitions and method\n")
    A("A *subgraph* S is a set of declarations. **[EXACT GRAPH COMPUTATION]** for each S:\n")
    A("| quantity | definition |\n|---|---|\n"
      "| `\\|S\\|`, modules | number of declarations of S (including compiler-generated `_proof_N`, `match_N`, `.rec`, ... nodes), number of distinct modules containing them |\n"
      "| `\\|\u2202out(S)\\|` | distinct v \u2209 S with u \u2192 v for some u \u2208 S (direct external archive dependencies; Mathlib is not a node) |\n"
      "| `\\|\u2202in(S)\\|` | distinct v \u2208 S with u \u2192 v for some u \u2209 S (entry / interface declarations) |\n"
      "| `\\|Cl(S)\\|` | \\|reach(S) \\ S\\|: all declarations outside S that S needs, transitively (= the forward closure of \u2202out(S) inside G\u2212S) |\n"
      "| scores | `\\|S\\|/(1+\\|\u2202out\\|)` and `\\|S\\|/(\\|S\\|+\\|Cl\\|)` exactly as requested |\n"
      "| `lit%` | share of S's declarations living in modules whose path contains `Published*`, `PublishedTheorems`, `PublishedInputs`, `LiteratureResults`, `Literature*` **[HEURISTIC]** \u2014 these modules encode published theorems as `Prop`-valued *statements* (e.g. `GlobalTheory.Published.BhattScholzeIntegral : Prop`, **[PROVED/EXACT SOURCE]** `BhattScholzeIntegral.lean`), so a high `lit%` means \"statements, not proofs\" |\n"
      "| `sorry/axiom` | counts of the tokens `sorry` and top-level `axiom` in the `.lean` files of S's modules after stripping comments **[PROVED/EXACT SOURCE at regex level]**; files may contain more than S (declaration-level S) |\n")
    A("Candidate families: depth-2 and depth-3 *module-path* prefixes under the six namespaces; regex-defined textbook pillars (\u00a74b); depth-2..6 prefixes and single modules screened for hidden gems (\u00a76); "
      "and **dominator-rooted cones** D(v) = {x : every path from `PrincipalSupply.hSup` to x passes through v} (\u00a77), which by construction have exactly one entry declaration (\u2202in = {v}).\n")
    # ---------------------------------------------------------------- collections
    gem_rows = [r for r in recs if r["family"] in ("gem", "depth2", "depth3") and r["size"] >= th["gem_min_decls"]
                and "closure" in r and r["n_out"] <= th["relaxed"]]
    gem_by_prefix = {r["prefix"]: r for r in gem_rows}

    def nearest_parent(prefix):
        parts = prefix.split(".")
        for k in range(len(parts) - 1, 1, -1):
            c = ".".join(parts[:k])
            if c in gem_by_prefix:
                return c
        return None
    for r in gem_rows:
        r["_parent"] = nearest_parent(r["prefix"])
    strict = [r for r in gem_rows if r["n_out"] <= th["strict"]]
    midr = [r for r in gem_rows if th["strict"] < r["n_out"] <= th["mid"]]
    relr = [r for r in gem_rows if th["mid"] < r["n_out"] <= th["relaxed"]]
    zero = [r for r in gem_rows if r["n_out"] == 0]
    dom_gems = [r for r in recs if r["family"] == "dom" and "closure" in r and r["n_out"] <= th["relaxed"] and r["size"] >= th["dominator_min"]]
    dom_small = [r for r in dom_gems if r["size"] <= DOM_CAP]
    dom_strict = [r for r in dom_small if r["n_out"] <= th["strict"]]
    dom_all_by_id = {r["id"]: r for r in dom_gems}

    def small_parent(r):                       # nearest gem ancestor that is itself a size-capped cone
        p = r.get("dom_parent_id")
        while p is not None and dom_all_by_id[p]["size"] > DOM_CAP:
            p = dom_all_by_id[p].get("dom_parent_id")
        return p
    dom_roots = [r for r in dom_small if small_parent(r) is None]
    raw_gem = []
    if raw:
        raw_gem = [r for r in raw["candidates"] if r["family"] in ("gem", "depth2", "depth3") and r["size"] >= th["gem_min_decls"] and "closure" in r and r["n_out"] <= th["relaxed"]]
    # ---------------------------------------------------------------- 2 headline
    A("## 2. Headline numbers\n")
    A(f"- **[EXACT GRAPH COMPUTATION]** prefix/module hidden gems (\u2265{th['gem_min_decls']} decls, de-duplicated by node set), refined graph: "
      f"**{len(strict)}** with \u2264{th['strict']} direct external archive deps, **{len(strict) + len(midr)}** with \u2264{th['mid']}, **{len(gem_rows)}** with \u2264{th['relaxed']}; "
      f"**{len(zero)}** with ZERO external archive dependencies (Mathlib-only at declaration level)."
      + (f" Raw graph: {len([r for r in raw_gem if r['n_out'] <= th['strict']])} / {len([r for r in raw_gem if r['n_out'] <= th['mid']])} / {len(raw_gem)} / {len([r for r in raw_gem if r['n_out'] == 0])}." if raw else ""))
    A(f"- **[EXACT GRAPH COMPUTATION]** dominator-rooted single-entry cones with |D(v)| \u2265 {th['dominator_min']}: "
      f"{f(meta['dominator_candidates']['analysed'])} analysed (every non-root node with dom_size \u2265 {th['dominator_min']}); **{len([r for r in dom_gems if r['n_out'] <= th['strict']])}** have \u2264{th['strict']} external deps, "
      f"**{len(dom_gems)}** have \u2264{th['relaxed']}; excluding cones larger than {f(DOM_CAP)} declarations and counting only cluster roots (cones not nested in a bigger gem cone): "
      f"{len([r for r in dom_roots if r['n_out'] <= th['strict']])} / {len(dom_roots)}.")
    A("")
    # ---------------------------------------------------------------- 3 shortlist
    def pick_prefix_shortlist():
        cand = [r for r in strict if r["size"] >= 500 and r["lit_share"] <= 0.10 and r["score_closure"] >= 0.90]
        cand = [r for r in cand if (not r.get("source_audit")) or (r["source_audit"]["sorry"] == 0 and r["source_audit"]["axiom"] == 0)]
        cand.sort(key=lambda r: -r["size"])
        picked = []
        for r in cand:
            if any(r["prefix"].startswith(p["prefix"] + ".") for p in picked):
                continue
            picked.append(r)
        return picked

    def pick_dom_shortlist():
        cand = [r for r in dom_strict if r["size"] >= 300 and r["lit_share"] <= 0.10 and r["score_closure"] >= 0.90
                and r["entry"].get("kind") in ("theorem", "lemma")]
        cand = [r for r in cand if (not r.get("source_audit")) or (r["source_audit"]["sorry"] == 0 and r["source_audit"]["axiom"] == 0)]
        cand.sort(key=lambda r: -r["size"])
        by_id = {r["id"]: r for r in dom_gems}
        picked_ids, picked = set(), []
        for r in cand:
            p, nested = r.get("dom_parent_id"), False
            while p is not None:
                if p in picked_ids:
                    nested = True
                    break
                p = by_id[p].get("dom_parent_id") if p in by_id else None
            if nested:
                continue
            picked_ids.add(r["id"])
            picked.append(r)
        return picked
    sl_pref, sl_dom = pick_prefix_shortlist(), pick_dom_shortlist()
    A("## 3. Shortlist: recommended first extraction targets (explicit rule, refined graph)\n")
    A(f"**Rule A (directory/module gems)**: |S| \u2265 500, \u2202out \u2264 {th['strict']}, |S|/(|S|+|Cl|) \u2265 0.90, `lit%` \u2264 10%, no `sorry`/`axiom` in the files, and not nested in a larger member. "
      f"**Rule B (single-entry theorem cones)**: |D(v)| between 300 and {f(DOM_CAP)}, \u2202out \u2264 {th['strict']}, |D|/(|D|+|Cl|) \u2265 0.90, `lit%` \u2264 10%, v is a `theorem`/`lemma` by source lookup **[HEURISTIC]**, no `sorry`/`axiom` in the files, "
      f"and not nested in a larger member. These are *graph-level* readiness filters, not a compile guarantee (\u00a79).\n")
    A(f"**3A. Directory / module gems ({len(sl_pref)} selected)**\n")
    A(md_table(["subgraph S", "\\|S\\|", "modules", "\\|\u2202out\\|", "\\|Cl\\|", "\\|S\\|/(\\|S\\|+\\|Cl\\|)", "non-aux decls", "sorry/axiom", "namespace"],
               [[f"`{trunc(r['label'], 90)}`", f(r["size"]), f(r["n_mods"]), f(r["n_out"]), f(r["closure"]), f"{r['score_closure']:.3f}", f(r["n_main"]), audit_str(r), r["namespace"]] for r in sl_pref]) if sl_pref else "_none_")
    A("")
    A("Root / entry **theorems** of the shortlisted gems (declarations of S with outside consumers whose source keyword is `theorem`/`lemma` **[HEURISTIC]**, ranked by the size of their cone inside S):\n")
    for r in sl_pref[:14]:
        et = r.get("entry_theorems") or []
        A(f"- `{trunc(r['label'], 80)}`: " + ("; ".join(f"`{trunc(e['name'], 70)}` (cone {f(e['desc_in_S'])}, {f(e['fanin_from_outside'])} outside users)" for e in et[:4]) if et else "_no entry declaration with a theorem/lemma keyword among the 30 most used_"))
    A("")
    A(f"**3B. Single-entry theorem cones ({len(sl_dom)} selected)**\n")
    A(md_table(["root theorem v", "\\|D(v)\\|", "modules", "\\|\u2202out\\|", "\\|Cl\\|", "\\|D\\|/(\\|D\\|+\\|Cl\\|)", "nested gem cones", "sorry/axiom", "v's module (tail)"],
               [[f"`{trunc(r['entry']['name'], 74)}`", f(r["size"]), f(r["n_mods"]), f(r["n_out"]), f(r["closure"]), f"{r['score_closure']:.3f}", f(r.get("dom_nested_gems", 0)), audit_str(r),
                 f"`{trunc('.'.join(r['root_module'].split('.')[-3:]), 46)}`"] for r in sl_dom[:40]]) if sl_dom else "_none_")
    A("")
    # ---------------------------------------------------------------- 4a depth-2
    d2 = sorted([r for r in recs if r["family"] == "depth2"], key=lambda r: -r["size"])
    A("## 4a. Depth-2 module-path prefixes (six namespaces) \u2014 all with \u2265 500 declarations\n")
    A("**[EXACT GRAPH COMPUTATION]**; `lit%` is **[HEURISTIC]**.\n")
    A(md_table(HDR_BASIC + (HDR_RAW if raw else []), [row_basic(r, raw_by_id) for r in d2 if r["size"] >= 500]))
    A("")
    # ---------------------------------------------------------------- 4b pillars
    A("## 4b. Textbook pillars (explicit regexes; see per-pillar notes)\n")
    A("S = declarations whose **module path** matches `mod_re` and/or whose **declaration name** (with `_private.<mod>.0.` stripped) matches `name_re`. "
      "`HEURISTIC` rows have no clean namespace in the archive. All regexes are case-sensitive and listed in the JSON (`meta.pillar_regexes`). "
      "For every pillar the *primary* variant (marked \u2605) is the one whose S is the real extraction unit: the module directory when the directory is clean, the union otherwise.\n")
    pil = sorted([r for r in recs if r["family"] == "pillar"], key=lambda r: (r["pillar"], r["variant"]))
    hdr = ["pillar [variant]", "matched \\|S\\|", "modules", "\\|\u2202out\\|", "\\|\u2202in\\|", "\\|Cl(S)\\|", "\\|S\\|/(1+\\|\u2202out\\|)", "\\|S\\|/(\\|S\\|+\\|Cl\\|)", "lit%"] + (HDR_RAW if raw else []) + ["sorry/axiom"]
    rows = []
    for r in pil:
        star = "\u2605 " if r["variant"] == r.get("primary") else ""
        rr = row_basic(r, raw_by_id)
        rr[0] = f"{star}`{r['title']} [{r['variant']}]`"
        rows.append(rr + [audit_str(r)])
    A(md_table(hdr, rows))
    A("")
    seen_note = set()
    for r in pil:
        if r["pillar"] in seen_note:
            continue
        seen_note.add(r["pillar"])
        A(f"- **{r['title']}** \u2014 *{r['classification']}*. {r.get('note') or ''}")
    A("")
    prim = {}
    for r in pil:
        if r["pillar"] not in prim or r["variant"] == r.get("primary"):
            prim[r["pillar"]] = r
    for r in prim.values():
        A(f"**Entry declarations of \u2605 `{r['title']} [{r['variant']}]`** (top by fan-in from outside S; compiler-generated names excluded; \"kind\" is a **[HEURISTIC]** source-text lookup):\n")
        erows = []
        for e in r["entries_top"]:
            erows.append([f"`{trunc(e['name'], 80)}`", f"`{trunc('.'.join(e['module'].split('.')[-3:]), 44)}`", f(e["fanin_from_outside"]),
                          f(e["desc_in_S"]) if "desc_in_S" in e else "-", f(e["reach_total"]) if "reach_total" in e else "-", f(e["global_dom_size_raw"]), e.get("kind") or "?"])
        A(md_table(["entry", "module (tail)", "fan-in", "S-descendants", "\\|reach(e)\\| (all archive)", "dom_size (raw DAG)", "kind"], erows) if erows else "_(no non-auxiliary entry declarations)_")
        et = r.get("entry_theorems") or []
        if et:
            A("\nTop entry *theorems* by cone size inside S: " + "; ".join(f"`{trunc(e['name'], 64)}` (cone {f(e['desc_in_S'])}, \u2265{f(e['fanin_from_outside'])} users)" for e in et[:5]))
        A("")
    # ---------------------------------------------------------------- 5 depth 3
    d3 = [r for r in recs if r["family"] == "depth3" and "closure" in r]
    A("## 5. Depth-3 module-path prefixes\n")
    A(f"{len(d3)} depth-3 prefixes with \u2265 20 declarations were analysed in full (the rest appear in the JSON `direct_scan_all_prefixes.d3` with direct boundary counts only).\n")
    A("**5a. Largest depth-3 prefixes (|S| \u2265 3,000)** **[EXACT GRAPH COMPUTATION]**\n")
    A(md_table(HDR_BASIC + (HDR_RAW if raw else []), [row_basic(r, raw_by_id) for r in sorted([r for r in d3 if r["size"] >= 3000], key=lambda r: -r["size"])]))
    A("")
    A("**5b. Highest closure-modularity score `|S|/(|S|+|Cl|)` among |S| \u2265 500**\n")
    A(md_table(HDR_BASIC + (HDR_RAW if raw else []), [row_basic(r, raw_by_id) for r in sorted([r for r in d3 if r["size"] >= 500], key=lambda r: -r["score_closure"])[:30]]))
    A("")
    A("**5c. Smallest direct external boundary among |S| \u2265 500**\n")
    A(md_table(HDR_BASIC + (HDR_RAW if raw else []), [row_basic(r, raw_by_id) for r in sorted([r for r in d3 if r["size"] >= 500], key=lambda r: (r["n_out"], -r["size"]))[:25]]))
    A("")
    # ---------------------------------------------------------------- 6 gems
    A("## 6. Hidden gems (prefix / module level)\n")
    A(f"Screen: \u2265 {th['gem_min_decls']} declarations AND direct external archive dependencies \u2264 threshold, on every depth-2..6 prefix of the six namespaces and on every single module; "
      f"identical node sets reached at several depths are listed once (shallowest depth). **[EXACT GRAPH COMPUTATION]**. "
      f"*A small \u2202out is necessary, not sufficient: see the closure column and the caveats in \u00a79.* The column `nested in` names the nearest enclosing gem prefix (blank = maximal).\n")

    def gem_tbl(rows_):
        rr = []
        for r in rows_:
            rr.append(row_basic(r, raw_by_id) + [f(r["n_out_mods"]), f(r["closure_mods"]) if "closure_mods" in r else "-", f(r["n_main"]), audit_str(r),
                                                f"`{trunc('.'.join(r['_parent'].split('.')[-2:]), 34)}`" if r["_parent"] else ""])
        return md_table(HDR_BASIC + (HDR_RAW if raw else []) + ["\u2202out modules", "Cl modules", "non-aux decls", "sorry/axiom", "nested in"], rr)
    maxs = [r for r in strict if r["_parent"] is None]
    A(f"**6a. STRICT: \u2264 {th['strict']} external deps** ({len(strict)} found, of which {len(maxs)} maximal; top 60 by |S|)\n")
    A(gem_tbl(sorted(strict, key=lambda r: -r["size"])[:60]))
    A("")
    for r in sorted(maxs, key=lambda r: -r["size"])[:15]:
        deps = ", ".join(f"`{trunc(b['name'], 56)}`\u00d7{b['used_by_S_decls']}" for b in r["bout"][:6])
        A(f"- `{trunc(r['label'], 100)}` ({f(r['size'])} decls, {f(r['n_mods'])} modules): external deps \u2192 {deps if deps else '**none** (depends only on Mathlib)'}"
          + (f"; same node set also as {', '.join('`'+trunc(x, 60)+'`' for x in r.get('also_as', [])[:2])}" if r.get("also_as") else ""))
    A("")
    A(f"**6b. RELAXED-50: {th['strict']} < external deps \u2264 {th['mid']}** ({len(midr)} found; top 30 by |S|)\n")
    A(gem_tbl(sorted(midr, key=lambda r: -r["size"])[:30]))
    A("")
    A(f"**6c. RELAXED-100: {th['mid']} < external deps \u2264 {th['relaxed']}** ({len(relr)} found; top 30 by |S|)\n")
    A(gem_tbl(sorted(relr, key=lambda r: -r["size"])[:30]))
    A("")
    A(f"**6d. Best closure-modularity among all gems (\u2264{th['relaxed']} deps)** \u2014 ties (score 1.000 = empty closure) broken by size\n")
    A(gem_tbl(sorted(gem_rows, key=lambda r: (-r["score_closure"], -r["size"]))[:30]))
    A("")
    A(f"**6e. ZERO external archive dependencies** ({len(zero)} found, top 40 by |S|) \u2014 depend only on Mathlib at declaration level\n")
    A(gem_tbl(sorted(zero, key=lambda r: -r["size"])[:40]) if zero else "_none_")
    A("")
    # ---------------------------------------------------------------- 7 dominator cones
    A("## 7. Dominator-rooted cones (single entry theorem) \u2014 `D(v)` with few external dependencies\n")
    A("**[EXACT GRAPH COMPUTATION]** D(v) is the set of declarations reachable from `PrincipalSupply.hSup` *only through* v. Every edge entering D(v) from outside points at v itself, "
      "so D(v) is \"one theorem v plus the private development that exists only to support it\". Columns: |D(v)|, modules, direct external deps, closure outside D(v) (so `|reach(v)| = |D(v)| + |Cl|`), `lit%`, kind of `v` **[HEURISTIC]** (source lookup), "
      f"nested gem cones inside D(v), and the nearest enclosing gem cone. Cones larger than {f(DOM_CAP)} declarations are excluded from the tables (they are the project's top-level theorems, e.g. `AlpogePrincipalDirect.oneSidedWindows` with \u2248 1.26M).\n")

    def dom_tbl(rows_):
        return md_table(["entry v", "kind", "\\|D(v)\\|", "modules", "\\|\u2202out\\|", "\\|Cl\\|", "\\|D\\|/(\\|D\\|+\\|Cl\\|)", "lit%", "nested gems", "sorry/axiom", "v's module (tail)"],
                        [[f"`{trunc(r['entry']['name'], 66)}`", r["entry"].get("kind") or "?", f(r["size"]), f(r["n_mods"]), f(r["n_out"]), f(r["closure"]),
                          f"{r['score_closure']:.3f}", pct(r["lit_share"]), f(r.get("dom_nested_gems", 0)), audit_str(r),
                          f"`{trunc('.'.join(r['root_module'].split('.')[-3:]), 40)}`"] for r in rows_]) if rows_ else "_none_"
    roots_strict = [r for r in dom_roots if r["n_out"] <= th["strict"]]
    A(f"**7a. Cluster roots with \u2264 {th['strict']} external deps** ({len(roots_strict)} of {len([r for r in dom_small if r['n_out'] <= th['strict']])} strict cones are roots; top 40 by |D(v)|)\n")
    A(dom_tbl(sorted(roots_strict, key=lambda r: -r["size"])[:40]))
    A("")
    roots_mid = [r for r in dom_roots if r["n_out"] > th["strict"]]
    A(f"**7b. Cluster roots with {th['strict']} < external deps \u2264 {th['relaxed']}** ({len(roots_mid)} found; top 25 by |D(v)|)\n")
    A(dom_tbl(sorted(roots_mid, key=lambda r: -r["size"])[:25]))
    A("")
    zc = [r for r in dom_small if r["n_out"] == 0]
    A(f"**7c. Zero-external-dependency cones** ({len(zc)} found, any nesting; top 25 by |D(v)|)\n")
    A(dom_tbl(sorted(zc, key=lambda r: -r["size"])[:25]))
    A("")
    # ---------------------------------------------------------------- 8 import cross-check
    A("## 8. Module-import cross-check (reads the actual `import` headers of the archive; read-only)\n")
    A("Declaration-level closure vs **module-level** closure (Lake needs whole modules, so the module-level numbers are what a standalone build must ship \u2014 "
      "the declaration-level closure is the minimum after pruning unused imports). "
      f"The import closure is followed for at most {th['import_cap']} outside modules (`+` = capped; capped rows skip the coverage test). "
      "`not covered` = modules that hold declarations of Cl(S) but are *not* in the import closure of S; it must be 0 (a declaration cannot depend on a module that is not imported, directly or transitively). "
      "`imports Mathlib` = the bare `import Mathlib` (whole library) occurs in the closure.\n")
    xr = rep["import_crosscheck"]
    xr_raw = {x["id"]: x for x in raw["import_crosscheck"]} if raw else {}

    def nc(x):
        return "skipped (capped)" if x is None else f(x)
    A(md_table(["candidate", "S decls", "S modules", "decl \u2202out modules", "import \u2202out modules", "decl Cl decls", "decl Cl modules", "import closure modules", "decls in those modules",
                "not covered (refined)", "not covered (raw)", "imports Mathlib"],
               [[f"`{trunc(x['label'], 64)}`", f(x["S_decls"]), f(x["S_modules"]), f(x["decl_level_direct_out_modules"]), f(x["direct_archive_import_modules_outside_S"]),
                 f(x["decl_level_closure_decls"]), f(x["decl_level_closure_modules"]), f(x["import_closure_modules_total"]) + ("+" if x["import_closure_capped"] else ""),
                 f(x["import_closure_decls_in_dag"]), nc(x["decl_closure_modules_not_covered_by_imports"]),
                 (nc(xr_raw[x["id"]]["decl_closure_modules_not_covered_by_imports"]) if x["id"] in xr_raw else "\u2014"),
                 "yes" if x["imports_all_of_Mathlib"] else "no"] for x in xr]))
    tot_r = sum((x["decl_closure_modules_not_covered_by_imports"] or 0) for x in xr)
    tot_w = sum((x["decl_closure_modules_not_covered_by_imports"] or 0) for x in xr_raw.values())
    unc = sum(1 for x in xr if x["decl_closure_modules_not_covered_by_imports"] is not None)
    A(f"\n**Total \u201cnot covered\u201d modules over the {unc} uncapped rows: refined {tot_r}, raw {tot_w}.**\n")
    # ---------------------------------------------------------------- 9 caveats
    A("## 9. What this scan cannot tell you (read before extracting anything)\n")
    A("1. **Declaration DAG \u2260 compilable source.** The DAG records constants that occur in kernel terms. It is blind to notations, macros, `syntax`, attributes (`@[simp]`, `@[instance]` priorities, `scoped`), `open ... in`, `universe`/`variable` blocks, `set_option`, tactic frameworks and `local` instances that a *source file* needs. A small \u2202out is a necessary condition for extraction, never a proof that S compiles standalone. **[CONJECTURE/OPEN]** until a build is attempted.")
    A("2. **Mathlib is invisible.** All Mathlib/Std/Init/Lean constants were dropped from the DAG, so \"Mathlib-only\" subgraphs (\u2202out = 0) may still need *specific Mathlib versions/imports*; every checked gem imports the bare `import Mathlib`. Upstream Mathlib PRs additionally need Mathlib-style API, naming, docstrings, and must not duplicate existing lemmas. None of that is measured here.")
    A("3. **Statements vs proofs.** `Published*`/`LiteratureResults` modules are `Prop`-valued hypothesis bundles (literature assumptions), not proofs; extracting them would extract *statements*. Use the `lit%` column. Many named pillars (Prismatic, Deligne\u2013Ribet, Kawamata\u2013Viehweg, Nadel, part of Poitou\u2013Tate/Zarhin) are almost entirely such statements here.")
    A("4. **Size counts compiler artefacts.** |S| includes `_proof_N`, `match_N`, `.rec`, `.casesOn`, `.mk`, projections, `_private` copies; the `non-aux decls` column excludes names matching a documented regex **[HEURISTIC]**. The 200-declaration gem threshold is applied to raw |S|.")
    A("5. **Directory names are not textbook topics.** E.g. `Development.AbelianVarietyTheory` (525k decls) and `...DivisorProofs` are catch-alls; `Development.WeilBound` is not only the Weil bound. Pillar regexes are explicit, but only rows classified `CLEAN module directory` are real namespaces.")
    A("6. **Dominator cones are relative to `PrincipalSupply.hSup`.** D(v) has a single entry *within this DAG*; code outside the DAG (unreachable archive modules) may use D(v) internals.")
    A("7. **One artifact class is corrected, others may remain.** Only lazily generated equation lemmas were examined (\u00a70b); the zero-`not covered` result of \u00a78 is evidence for the checked candidates, not a proof for all.")
    A("8. **`sorry/axiom` is a regex-level audit** of whole files (comments stripped); it does not see `sorry` produced by macros, `Classical.choice`-style axiom use (that is normal), or `#print axioms` output. A zero count is necessary, not sufficient, for a sorry-free build.")
    A("")
    # ---------------------------------------------------------------- 10 case study: footprint of the A2 chains
    cs = [r for r in recs if r["family"] == "case"]
    if cs:
        A("## 10. Case study: dependency footprint of the A2 Chain I / Chain II code (cross-reference to Mission C1)\n")
        A("**[EXACT GRAPH COMPUTATION]**, refined graph. `module-prefix` rows are whole directories; `dependency cone` rows take S = {v} so that |Cl| = |reach(v)| \u2212 1 is the number of archive declarations the single declaration v transitively needs "
          "(everything outside the cone is irrelevant to v); `dominated cone D(v)` rows are the declarations that exist in the DAG only because of v.\n")

        def case_row(r):
            kind = r.get("case_kind", "")
            return [f"`{trunc(r['label'], 100)}`", kind, f(r["size"]), f(r["n_mods"]), f(r["n_out"]), f(r["n_in"]) if "n_in" in r else "-",
                    f(r["closure"]), f(r["closure_mods"]), f"{r['score_closure']:.3f}", pct(r["lit_share"])]
        order = {"module-prefix": 0, "node-cone": 1, "dominator-cone": 2}
        A(md_table(["subgraph", "kind", "\\|S\\|", "modules", "\\|\u2202out\\|", "\\|\u2202in\\|", "\\|Cl\\|", "Cl modules", "\\|S\\|/(\\|S\\|+\\|Cl\\|)", "lit%"],
                   [case_row(r) for r in sorted(cs, key=lambda r: (order.get(r.get("case_kind"), 9), r["label"]))]))
        A("")
    if narrative_path and Path(narrative_path).exists():
        A(Path(narrative_path).read_text(encoding="utf-8"))
    A("\n## 12. Reproduce\n")
    A("```\npython -I mathlib_extraction_scanner.py --xray <...>\\phase1_dag_xray --src <...>\\leanprover-community-rh\\src --out <...>\\claude_klevel_and_extraction --workers 4\n"
      "python -I mathlib_extraction_scanner.py ... --render-only      # re-render this file from the two JSON reports\n```\n"
      "`-I` hides the user site-packages, so the script appends the trusted path `<EXTRA_SITE_PACKAGES>` to `sys.path` itself. "
      "Inputs (`phase1_dag_xray/*`, the archive `src/`) are opened read-only; outputs are `mathlib_extraction_report.json` (refined), `mathlib_extraction_report_raw.json`, this file, "
      "and scratch files `c2_scratch_*` in the same directory.\n")
    (Path(out) / "MATHLIB_EXTRACTION_SCAN.md").write_text("\n".join(L) + "\n", encoding="utf-8")
    log("wrote MATHLIB_EXTRACTION_SCAN.md")


def main():
    ap = argparse.ArgumentParser(
        description=(
            "Refined-DAG Mathlib extraction scanner for Alpoge's psi=1 proof cone. "
            "Requires --xray directory containing dag_cache.npz (indptr, indices, root_id, type_deg, val_deg), "
            "dag_names.tsv (name\\tmodule per node), and dominators_cache.npz (int32 arrays idom, dom_size)."
        )
    )
    ap.add_argument("--xray", required=True)
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--render-only", action="store_true")
    ap.add_argument("--no-kind", action="store_true")
    ap.add_argument("--no-crosscheck", action="store_true")
    ap.add_argument("--only", choices=["refined", "raw"], default=None)
    ap.add_argument("--narrative", default=None)
    args = ap.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    p_ref, p_raw = out / "mathlib_extraction_report.json", out / "mathlib_extraction_report_raw.json"
    if not args.render_only:
        ctx = load_inputs(Path(args.xray))
        classify_names(ctx)
        ref = raw = None
        if args.only in (None, "refined"):
            ref = run_pipeline(args, ctx, "refined")
            p_ref.write_text(json.dumps(ref, ensure_ascii=False, indent=1), encoding="utf-8")
            log(f"wrote {p_ref.name} ({p_ref.stat().st_size/1e6:.1f} MB)")
        if args.only in (None, "raw"):
            if ref:
                ids = [x["id"] for x in ref["import_crosscheck"]]
            elif p_ref.exists():                       # --only raw: reuse the cross-check list of the stored refined report
                ids = [x["id"] for x in json.loads(p_ref.read_text(encoding="utf-8"))["import_crosscheck"]]
            else:
                ids = None
            raw = run_pipeline(args, ctx, "raw", crosscheck_ids=ids)
            p_raw.write_text(json.dumps(raw, ensure_ascii=False, indent=1), encoding="utf-8")
            log(f"wrote {p_raw.name} ({p_raw.stat().st_size/1e6:.1f} MB)")
        if args.only == "raw" and not p_ref.exists():
            log("skipping MATHLIB_EXTRACTION_SCAN.md render (--only raw completed without an existing refined mathlib_extraction_report.json)")
            return
    if not p_ref.exists():
        raise SystemExit(f"ERROR: refined report not found at {p_ref}; run without --render-only or without --only raw first.")
    rep = json.loads(p_ref.read_text(encoding="utf-8"))
    raw = json.loads(p_raw.read_text(encoding="utf-8")) if p_raw.exists() else None
    narrative = args.narrative or str(out / "c2_narrative.md")
    render(rep, raw, out, narrative)


if __name__ == "__main__":
    main()
