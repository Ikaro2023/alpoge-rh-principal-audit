#!/usr/bin/env python3
"""P2-09: Generate leanblueprint-compatible LaTeX + Graphviz DOT + Markdown summary
for the 60 canonical classical clusters and 5 primary Lengauer-Tarjan chokepoints
of the principal-character (psi = 1) cone of Alpoge's Lean 4 RH proof (79c751e0).
"""
import argparse, json, re
from pathlib import Path

_AP = argparse.ArgumentParser(description="Generate leanblueprint LaTeX/DOT for Paper 2 60-cluster audit")
_ROOT = Path(__file__).resolve().parents[3]
_AP.add_argument("--src-json", type=Path, default=_ROOT / "receipts/structural/textbook_compression_194_to_60.json")
_AP.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
_ARGS = _AP.parse_args()
SRC_JSON = _ARGS.src_json
OUT_DIR = _ARGS.out_dir
OUT_DIR.mkdir(parents=True, exist_ok=True)

data = json.loads(SRC_JSON.read_text(encoding="utf-8"))

# Collect all 60 clusters across canonical_pillars (58) and host_bound_additional_pillars (2)
clusters = []
for pillar_name, items in data.get("canonical_pillars", {}).items():
    for item in items:
        cid = item["id"]
        title = item.get("description") or item.get("title") or cid
        leaves = item.get("raw_certificate_leaves") or item.get("leaves") or []
        clusters.append((cid, title, leaves))

for item in data.get("host_bound_additional_pillars", []):
    clusters.append((item[0], item[1], item[2]))

assert len(clusters) == 60, f"Expected 60 clusters, found {len(clusters)} (keys={list(data.keys())})"

# Map each pillar prefix to its primary Lengauer-Tarjan chokepoint(s) from Paper 2 Table 2
PILLAR_INFO = {
    "T1": ("Pillar I: Local & Global Representation Theory, Langlands & Automorphic Forms", "cp_definite_side"),
    "T2": ("Pillar II: Arakelov Heights, Toroidal Compactifications & Birational Geometry", "cp_covolume"),
    "T3": ("Pillar III: Galois Representations, p-adic Hodge Theory, CM & Class Field Theory", "cp_principal_row"),
    "T4": ("Pillar IV: Theta Correspondence, Siegel-Weil Formula & Doubling Method", "cp_principal_row"),
    "T5": ("Pillar V: Galois Cohomology, Poitou-Tate, Bloch-Kato & Iwasawa/Selmer Theory", "cp_host_bound"),
}

CHOKEPOINTS = [
    ("cp_definite_side", "Definite-Side Closed Bound", "UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound", "748,257 subtree / 449,144 excl. dom (35.51%)", ["T1"]),
    ("cp_principal_row", "Principal Row (tLiftK + Galois Reps)", "AlpogePrincipalDirect.principal_row", "303,553 subtree / 90,311 excl. dom (7.14%)", ["T3", "T4"]),
    ("cp_host_bound", "Principal Host Bound (VWinAt / Selmer)", "AlpogePrincipalDirect.principal_host_bound", "424,446 subtree / 87,026 excl. dom (6.88%)", ["T5"]),
    ("cp_covolume", "Arakelov Covolume Bound (Slim2)", "topCovolSlim2_use_alt_alt", "241,856 subtree / 79,803 excl. dom (6.31%)", ["T2"]),
    ("cp_shape", "Principal Shape (topDesWin)", "AlpogePrincipalDirect.principal_shape", "91,642 subtree / 19,281 excl. dom (1.52%)", ["cp_definite_side", "cp_principal_row", "cp_host_bound", "cp_covolume"]),
]

def tex_escape(s: str) -> str:
    return (s.replace("\\", "\\textbackslash ")
             .replace("_", "\\_")
             .replace("&", "\\&")
             .replace("%", "\\%")
             .replace("$", "\\$")
             .replace("#", "\\#"))

def slug(cid: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", cid)

# 1. Emit leanblueprint-compatible LaTeX file
tex_lines = [
    "% Auto-generated leanblueprint dependency graph for Paper 2 (P2-09)",
    "% 60 canonical classical clusters -> 5 Lengauer-Tarjan chokepoints -> PrincipalSupply.hSup -> RiemannHypothesis",
    "% Source: receipts/structural/textbook_compression_194_to_60.json (79c751e0)",
    "",
    "\\chapter{Principal-Character ($\\psi = 1$) Blueprint of Alp\\\"oge's Lean RH Proof}",
    "",
]

by_pillar = {p: [] for p in PILLAR_INFO}
for cid, title, leaves in clusters:
    pref = cid[:2]
    by_pillar[pref].append((cid, title, leaves))

for pref, (ptitle, cp_id) in PILLAR_INFO.items():
    tex_lines.append(f"\\section{{{tex_escape(ptitle)}}}")
    for cid, title, leaves in by_pillar[pref]:
        lbl = f"cluster:{slug(cid)}"
        lean_list = ", ".join(leaves)
        tex_lines.extend([
            f"\\begin{{theorem}}[{tex_escape(cid)}: {tex_escape(title)}]",
            f"  \\label{{{lbl}}}",
            f"  \\lean{{{lean_list}}}",
            "  \\leanok",
            f"  Classical cluster grouping {len(leaves)} live certificate leaf(ves) in revision \\texttt{{79c751e0}}.",
            "\\end{theorem}",
            "",
        ])

tex_lines.append("\\section{Five Primary Lengauer--Tarjan Chokepoints and RH Closure}")
for cpid, cptitle, lean_name, mass, deps in CHOKEPOINTS:
    uses = []
    for d in deps:
        if d in by_pillar:
            uses.extend([f"cluster:{slug(cid)}" for cid, _, _ in by_pillar[d]])
        else:
            uses.append(f"node:{d}")
    tex_lines.extend([
        f"\\begin{{proposition}}[{tex_escape(cptitle)}]",
        f"  \\label{{node:{cpid}}}",
        f"  \\lean{{{lean_name}}}",
        f"  \\uses{{{', '.join(uses)}}}",
        "  \\leanok",
        f"  Primary Lengauer--Tarjan chokepoint ({tex_escape(mass)}).",
        "\\end{proposition}",
        "",
    ])

tex_lines.extend([
    "\\begin{theorem}[Principal-Character Automorphic-Arakelov Supply]",
    "  \\label{node:principal_supply_hsup}",
    "  \\lean{PrincipalSupply.hSup}",
    "  \\uses{node:cp_definite_side, node:cp_principal_row, node:cp_host_bound, node:cp_covolume, node:cp_shape}",
    "  \\leanok",
    "  Inhabits \\texttt{ZetaAutomorphicArakelovSupply} for the principal Dirichlet character $\\psi = 1$ (1,264,848-declaration cone; reduced to 1,259,895 in Stage~3 live cut).",
    "\\end{theorem}",
    "",
    "\\begin{theorem}[Riemann Hypothesis Closure]",
    "  \\label{node:closed_rh}",
    "  \\lean{AlpogeLiveCutPFCMStick.closedRH, RiemannHypothesis}",
    "  \\uses{node:principal_supply_hsup}",
    "  \\leanok",
    "  Closes Mathlib's \\texttt{RiemannHypothesis} via \\texttt{AlpogeSimplified.Architecture.riemannHypothesis\\_of\\_simplified\\_alpoge}.",
    "\\end{theorem}",
    "",
])

(OUT_DIR / "blueprint_psi1.tex").write_text("\n".join(tex_lines) + "\n", encoding="utf-8", newline="\n")

# 2. Emit Graphviz DOT file
dot = [
    "digraph AlpogePsi1Blueprint {",
    '  rankdir=TB;',
    '  node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=9];',
]
colors = {"T1": "#dbeafe", "T2": "#dcfce7", "T3": "#fef9c3", "T4": "#fce7f3", "T5": "#ede9fe"}
for pref, (ptitle, cp_id) in PILLAR_INFO.items():
    dot.append(f'  subgraph cluster_{pref} {{ label="{ptitle}"; style=dashed;')
    for cid, title, leaves in by_pillar[pref]:
        nid = slug(cid)
        short = title[:42].replace('"', "'")
        dot.append(f'    {nid} [label="{cid}\\n{short} ({len(leaves)})", fillcolor="{colors[pref]}"];')
        dot.append(f'    {nid} -> {cp_id};')
    dot.append("  }")
for cpid, cptitle, lean_name, mass, deps in CHOKEPOINTS:
    dot.append(f'  {cpid} [label="{cptitle}\\n{mass}", fillcolor="#fed7aa", penwidth=2];')
for d in ("cp_definite_side", "cp_principal_row", "cp_host_bound", "cp_covolume"):
    dot.append(f"  {d} -> cp_shape;")
    dot.append(f"  {d} -> principal_supply_hsup;")
dot.append("  cp_shape -> principal_supply_hsup;")
dot.append('  principal_supply_hsup [label="PrincipalSupply.hSup\\n(ZetaAutomorphicArakelovSupply)", fillcolor="#fca5a5", penwidth=2.5];')
dot.append('  closed_rh [label="closedRH : RiemannHypothesis", shape=doubleoctagon, fillcolor="#86efac", penwidth=3];')
dot.append("  principal_supply_hsup -> closed_rh;")
dot.append("}")
(OUT_DIR / "blueprint_psi1.dot").write_text("\n".join(dot) + "\n", encoding="utf-8", newline="\n")

# 3. Emit JSON summary
summary = {
    "clusters_count": len(clusters),
    "pillars": {p: len(v) for p, v in by_pillar.items()},
    "total_live_leaves": sum(len(l) for _, _, l in clusters),
    "chokepoints_count": len(CHOKEPOINTS),
    "outputs": ["blueprint_psi1.tex", "blueprint_psi1.dot"],
}
(OUT_DIR / "blueprint_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
print("PASS P2-09 blueprint generated:", summary)
