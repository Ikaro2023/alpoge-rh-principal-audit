#!/usr/bin/env python3
"""Relocatable joint multi-cut BFS reachability simulator on the pinned 1,264,848-node DAG.

Requires the external local DAG cache (`dag_cache.npz`, SHA-256 prefix `f2930365b5baede1`,
and `dag_names.tsv`, SHA-256 prefix `69fef22fcc549c02`) together with `fat_bundles_audit.json`
(shipped under `receipts/structural/`) and optionally the 1,887-name surface catalogue.
All paths are passed via CLI flags or environment variables; no host paths are hard-coded.
"""
import argparse
import hashlib
import json
import os
import sys
import time
from pathlib import Path
import numpy as np
from numba import njit


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


@njit(cache=False)
def walk(ptr, ix, root, blocked_positions, blocked_nodes):
    n = len(ptr) - 1
    seen = np.zeros(n, dtype=np.uint8)
    b_edge = np.zeros(len(ix), dtype=np.uint8)
    for k in blocked_positions:
        b_edge[k] = 1
    b_node = np.zeros(n, dtype=np.uint8)
    for u in blocked_nodes:
        b_node[u] = 1
    q = np.empty(n, dtype=np.int32)
    if b_node[root]:
        return seen
    q[0] = root
    seen[root] = 1
    front = 0
    end = 1
    while front < end:
        u = q[front]
        front += 1
        for p in range(ptr[u], ptr[u + 1]):
            if b_edge[p]:
                continue
            v = ix[p]
            if not b_node[v] and not seen[v]:
                seen[v] = 1
                q[end] = v
                end += 1
    return seen


def main():
    repo_root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Joint multi-cut BFS simulator on dag_cache.npz")
    ap.add_argument("--xray-dir", default=os.environ.get("ALPOGE_XRAY_DIR"), required=not os.environ.get("ALPOGE_XRAY_DIR"),
                    help="Directory containing dag_cache.npz and dag_names.tsv")
    ap.add_argument("--fat-bundles", default=str(repo_root / "receipts/structural/fat_bundles_audit.json"),
                    help="Path to fat_bundles_audit.json")
    ap.add_argument("--surface-json", default=os.environ.get("ALPOGE_SURFACE_JSON", ""),
                    help="Optional path to decompiled_1887_full.json (1,887-name PrincipalSurface catalogue)")
    ap.add_argument("--out", default="joint_multicut_bfs_repro.json", help="Output JSON path")
    args = ap.parse_args()

    xray = Path(args.xray_dir).resolve()
    fat_path = Path(args.fat_bundles).resolve()
    out_path = Path(args.out).resolve()

    t0 = time.time()
    dag_file = xray / "dag_cache.npz"
    names_file = xray / "dag_names.tsv"
    if not (dag_file.is_file() and names_file.is_file()):
        raise SystemExit(f"ERROR: Missing dag_cache.npz or dag_names.tsv in {xray}")

    z = np.load(dag_file)
    ptr = z["indptr"]
    ix = z["indices"]
    root = int(z["root_id"])
    names, mods, ids = [], [], {}
    with names_file.open(encoding="utf-8") as f:
        for i, line in enumerate(f):
            n, m = line.rstrip("\n").split("\t")
            names.append(n)
            mods.append(m)
            ids[n] = i
    fat = json.loads(fat_path.read_text(encoding="utf-8"))["fat_structures"]

    surface = set()
    surface_sha = None
    if args.surface_json:
        sp = Path(args.surface_json).resolve()
        if not sp.is_file():
            print(f"ERROR: --surface-json specified but not found: {sp}", file=sys.stderr)
            sys.exit(2)
        surface = set(json.loads(sp.read_text(encoding="utf-8")))
        surface_sha = sha256_file(sp)
    else:
        print("WARNING: --surface-json omitted; surface_vanished_count will be reported as null.", file=sys.stderr)

    edge_groups, node_groups = {}, {}
    for label, struct, pd in [
        ("P", "GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses", "published_results_eigen"),
        ("F", "GlobalTheory.FunPr.ThetaLocalInputs", "published_results_first"),
        ("aut", "GlobalTheory.Mem.LiteralAutomorphy.GlobalAutomorphicGaloisHypotheses'", "literature_automorphy"),
    ]:
        u = ids["_private.PrincipalDirect.0.AlpogePrincipalDirect." + pd]
        rows = []
        for f in fat[struct]["fields"]:
            d = f["pd_arg_decl"]
            if not f["proj_in_1265m_dag"] and f["src_dot_hits_count"] == 0 and d in ids:
                rows.append((u, ids[d]))
        edge_groups[label] = rows
        node_groups[label] = []

    edge_groups["cm"] = [
        (ids["_private.PrincipalDirect.0.AlpogePrincipalDirect.principal_host_bound"],
         ids["UpperTheory.One.Join.cm_abelian_inputs_from_literature"])
    ]
    node_groups["cm"] = []

    for label, caller, targets in [
        ("litloc", "UpperTheory.One.Join.local_inputs_from_literature", [
            "moy_prasad_jacquet_iso_of_open", "tempered_product_of_square_integrable_of_open",
            "ess_square_integrable_segments_of_open", "local_converse_gl_of_open",
            "depth_zero_induction_of_open", "brauer_degree_zero_of_open", "green_regular_characters_of_open",
        ]),
        ("litaut", "UpperTheory.One.Join.automorphic_inputs_from_literature", [
            "cusp_rapid_decay_of_open", "harish_chandra_finite_of_open",
            "cuspidal_spectrum_gl_of_open", "clozel_purity_of_open", "ray_class_field_st_of_open",
        ]),
    ]:
        edge_groups[label] = [
            (ids[caller], ids["UpperTheory.LiteratureTheorems." + s])
            for s in targets if "UpperTheory.LiteratureTheorems." + s in ids
        ]
        node_groups[label] = []

    tc = "SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt"
    edge_groups["fsch_fan_charts"] = [
        (ids[tc], ids[s])
        for s in [
            "FubiniStudyChowHeightFormula₂.fubiniStudy_chowHeight_formula",
            "PositivityTheory.Prw.toroidalChartsForFan_of",
            "GlobalTheory.Published.toroidalCharts_of_siegel_of_forFan",
        ] if s in ids
    ]
    node_groups["fsch_fan_charts"] = []

    pc = ids["_private.PrincipalDirect.0.AlpogePrincipalDirect.principal_connected"]
    deep_slim = [n for n in ids if "deep_slim_use" in n]
    resk_of = [n for n in ids if "resK_of_resolution_principalisation" in n]
    h12_edges_exact = []
    for tname in [
        "PositivityTheory.Resplug.ResolutionBlowup.resolutionCharZero",
        "PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_closed",
    ]:
        if tname in ids:
            h12_edges_exact.append((pc, ids[tname]))
            for ds in deep_slim:
                h12_edges_exact.append((ids[ds], ids[tname]))
    for rk in resk_of:
        for ds in deep_slim:
            h12_edges_exact.append((ids[ds], ids[rk]))
    edge_groups["hironaka12"] = h12_edges_exact
    node_groups["hironaka12"] = []

    edge_groups["stickelberger"] = []
    node_groups["stickelberger"] = [ids[n] for n in ids if "stickBound" in n]

    edge_groups["unused33_56"] = []
    node_groups["unused33_56"] = [
        ids[n] for n in ids
        if "no_three_consecutive_thick_places" in n or "dropping_proposition_holds" in n
    ]

    baseline = walk(ptr, ix, root, np.empty(0, dtype=np.int64), np.empty(0, dtype=np.int64))
    base_count = int(baseline.sum())

    cases = [
        ("P",),
        ("F",),
        ("cm",),
        ("aut",),
        ("hironaka12",),
        ("stickelberger",),
        ("unused33_56",),
        ("P", "F"),
        ("P", "F", "hironaka12"),
        ("P", "F", "cm"),
        ("P", "F", "cm", "hironaka12"),
        ("P", "F", "aut", "cm"),
        ("P", "F", "aut", "cm", "hironaka12"),
        ("P", "F", "aut", "cm", "litloc", "litaut", "fsch_fan_charts"),
        ("P", "F", "cm", "litloc", "litaut", "fsch_fan_charts", "hironaka12"),
        ("P", "F", "aut", "cm", "hironaka12", "stickelberger", "unused33_56"),
        ("P", "F", "aut", "cm", "litloc", "litaut", "fsch_fan_charts", "hironaka12", "stickelberger", "unused33_56"),
    ]

    results = {
        "dag_cache_sha256": sha256_file(dag_file),
        "dag_names_sha256": sha256_file(names_file),
        "surface_catalogue_sha256": surface_sha,
        "surface_catalogue_count": len(surface) if surface else None,
        "baseline_reachable": base_count,
        "cases": {},
    }
    for combo in cases:
        label = "+".join(combo)
        positions, bnodes = [], []
        for g in combo:
            for u, v in edge_groups[g]:
                p = np.flatnonzero(ix[ptr[u]:ptr[u + 1]] == v) + ptr[u]
                positions.extend(p.tolist())
            bnodes.extend(node_groups[g])
        seen = walk(
            ptr, ix, root,
            np.array(sorted(set(positions)), dtype=np.int64),
            np.array(sorted(set(bnodes)), dtype=np.int64),
        )
        vanished = [names[i] for i in range(len(names)) if baseline[i] and not seen[i]]
        surv = int(seen.sum())
        surf_v = sorted(surface.intersection(vanished)) if surface else None
        results["cases"][label] = {
            "vanished": len(vanished),
            "surviving": surv,
            "blocked_edges": len(set(positions)),
            "blocked_nodes": len(set(bnodes)),
            "surface_vanished_count": len(surf_v) if surf_v is not None else None,
        }
        print(f"  {label:72s} | vanished = {len(vanished):>5,d} | surviving = {surv:,d}")

    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {out_path} in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
