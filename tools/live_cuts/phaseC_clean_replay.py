#!/usr/bin/env python3
"""Relocatable, hardened Phase C Stage 1-3 live replay reference driver (v2.1.0).

Provenance note:
  This script is a relocated, hardened portable reference driver derived from the
  workstation execution script that produced the archived 2026-11-27 Phase C
  receipts in `receipts/v2_1_replay_20261127/` (the workstation execution script
  additionally queued behind Phase A2 and generated per-object TSVs in a
  companion post-comparison pass). This portable driver itself is verified via
  automated synthetic positive/negative tests (see `PHASE_C_DRIVER_SELF_TEST.json`)
  rather than re-executed across a second 20-hour full build.

What this driver enforces:
  1. Step C2: checks disk presence of all 892 verbatim upstream `.olean` objects.
  2. Step B:  materializes and SHA-verifies Stage 1/2/3 patched archive sources via
              `tools/live_cuts/run_live_cuts_repro.py --stage {1,2,3}`.
  3. Clean-directory enforcement (default): refuses to run if any target Stage 1/2/3
     `.olean` output already exists, preventing silent reuse of pre-existing objects.
     Pass `--resume` explicitly to continue from pre-existing `.olean` objects;
     resumed runs hash and count all reused objects and report distinct status
     `PHASE_C_ALL_STAGES_PASS_RESUMED` (never clean `PHASE_C_ALL_STAGES_PASS`).
  4. Step C4a: compiles Stage 1 (7+3), Stage 2 (495 PF + 402 CM + 3 project), and
     Stage 3 (0 archive + 4 project) modules in RAM-safe chunks via `SliceFrontendV2`,
     executes live kernel BFS audits, and copies `phaseC_stage{1,2,3}_CutClosedRH.audit.json`.
  5. Per-object `.olean` comparison TSVs: writes `phaseC_stage2_900_olean_compare.tsv`
     (900 rows) and `phaseC_stage3_4_olean_compare.tsv` (4 rows) against the bundled
     provenance manifests `stage2_900_oleans_sha256.tsv` and `stage3_4_oleans_sha256.tsv`,
     and records `olean_sha_mismatches_sample` / `olean_sha_mismatches` in the summary JSON.
  6. Strict invariant validation before PASS: verifies `addDeclCore` acceptance,
     standard 3-axiom whitelist (`propext`, `Classical.choice`, `Quot.sound`),
     exact baseline BFS constant/module/landmark counts, and complete `.olean`
     presence across all three stages. Any violation emits
     `status = "PHASE_C_VALIDATION_FAILED"` and exits non-zero.

All paths are supplied via CLI flags; no workstation paths are hard-coded.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import deque
from graphlib import TopologicalSorter
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*(?:private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.\u2080-\u2089']+)", re.M)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def mod_rel(mod: str, ext: str) -> Path:
    return Path(*mod.split(".")).with_suffix(ext)


def load_tsv_rows(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def read_imports_from(p: Path) -> list[str]:
    if not p.is_file():
        return []
    return IMPORT_RE.findall(p.read_text(encoding="utf-8", errors="ignore"))


def topo_sort_mods(mods: list[str], src_map: dict[str, Path], src_orig: Path) -> list[str]:
    tset = set(mods)
    deps = {
        m: {x for x in read_imports_from(src_map.get(m) or (src_orig / mod_rel(m, ".lean"))) if x in tset}
        for m in mods
    }
    return list(TopologicalSorter(deps).static_order())


def compute_tight_imports(mods: list[str], src_map: dict[str, Path], arch_arts: dict, src_orig: Path) -> set[str]:
    cache: dict[str, list[str]] = {}

    def get_imps(m: str) -> list[str]:
        if m not in cache:
            p = src_map.get(m) or (src_orig / mod_rel(m, ".lean"))
            cache[m] = [x for x in read_imports_from(p) if x in arch_arts]
        return cache[m]

    needed: set[str] = set()
    q = deque(mods)
    while q:
        cur = q.popleft()
        for nxt in get_imps(cur):
            if nxt not in needed:
                needed.add(nxt)
                q.append(nxt)
    return needed


def validate_stage_audit(
    stage_label: str,
    audit: dict,
    baseline: dict,
    expected_targets: list[str],
) -> list[str]:
    """Validate kernel acceptance, standard axiom whitelist, and exact baseline BFS invariants."""
    errors: list[str] = []
    if not isinstance(audit, dict):
        return [f"{stage_label}: audit payload is not a JSON object"]

    if audit.get("main_module") != baseline.get("main_module", "CutClosedRH"):
        errors.append(
            f"{stage_label}: main_module mismatch (got {audit.get('main_module')!r}, "
            f"expected {baseline.get('main_module', 'CutClosedRH')!r})"
        )

    # 1. Validate kernel_addDeclCore acceptance for every expected target
    add_decl_entries = audit.get("kernel_addDeclCore")
    if not isinstance(add_decl_entries, list):
        errors.append(f"{stage_label}: missing or non-list kernel_addDeclCore")
    else:
        add_map = {e.get("theorem"): e.get("accepted") for e in add_decl_entries if isinstance(e, dict)}
        for tgt in expected_targets:
            if add_map.get(tgt) is not True:
                errors.append(f"{stage_label}: kernel_addDeclCore not accepted for {tgt!r} (got {add_map.get(tgt)!r})")

    # 2. Validate axioms strictly within STANDARD_AXIOMS and matching baseline
    ax_entries = audit.get("axioms")
    base_ax_map = {
        e["theorem"]: set(e["axioms"])
        for e in baseline.get("axioms", [])
        if isinstance(e, dict) and "theorem" in e and isinstance(e.get("axioms"), list)
    }
    if not isinstance(ax_entries, list):
        errors.append(f"{stage_label}: missing or non-list axioms")
    else:
        ax_map = {
            e.get("theorem"): e.get("axioms")
            for e in ax_entries
            if isinstance(e, dict) and "theorem" in e
        }
        for tgt in expected_targets:
            got_ax = ax_map.get(tgt)
            if not isinstance(got_ax, list) or not all(isinstance(x, str) for x in got_ax):
                errors.append(f"{stage_label}: missing/invalid axioms list for {tgt!r}")
                continue
            extra = set(got_ax) - STANDARD_AXIOMS
            if extra:
                errors.append(f"{stage_label}: unpermitted axioms for {tgt!r}: {sorted(extra)}")
            if tgt in base_ax_map and set(got_ax) != base_ax_map[tgt]:
                errors.append(
                    f"{stage_label}: axiom set mismatch for {tgt!r} "
                    f"(got {sorted(set(got_ax))}, expected {sorted(base_ax_map[tgt])})"
                )

    # 3. Validate live_bfs counts & landmark presence against bundled baseline
    bfs_entries = audit.get("live_bfs")
    base_bfs_map = {
        e["root"]: e
        for e in baseline.get("live_bfs", [])
        if isinstance(e, dict) and "root" in e
    }
    if not isinstance(bfs_entries, list):
        errors.append(f"{stage_label}: missing or non-list live_bfs")
    else:
        bfs_map = {e.get("root"): e for e in bfs_entries if isinstance(e, dict) and "root" in e}
        exact_fields = (
            "total_reachable_modules",
            "total_reachable_constants",
            "non_std_mathlib_constants",
            "archive_and_project_modules",
            "archive_and_project_constants",
            "checked_landmarks_count",
            "absent_landmarks_count",
            "landmark_present",
        )
        for tgt in expected_targets:
            got_b = bfs_map.get(tgt)
            exp_b = base_bfs_map.get(tgt)
            if not isinstance(got_b, dict):
                errors.append(f"{stage_label}: missing live_bfs entry for {tgt!r}")
                continue
            if exp_b is None:
                errors.append(f"{stage_label}: baseline missing live_bfs entry for {tgt!r}")
                continue
            for field in exact_fields:
                if got_b.get(field) != exp_b.get(field):
                    errors.append(
                        f"{stage_label}: live_bfs[{tgt}].{field} mismatch "
                        f"(got {got_b.get(field)!r}, expected {exp_b.get(field)!r})"
                    )

    return errors


def write_olean_compare_tsv(
    ref_rows: list[dict],
    built_map: dict[str, Path],
    out_tsv: Path,
    stage_kind: str,
) -> tuple[int, list[str], list[str]]:
    """Write per-object .olean comparison TSV and return (match_count, mismatched_mods, missing_mods)."""
    matches = 0
    mismatched: list[str] = []
    missing: list[str] = []
    lines = ["index\tgroup\tmodule_name\tref_bytes\treplay_bytes\tdelta_bytes\tref_sha256\treplay_sha256\tsha_match"]
    for idx, r in enumerate(ref_rows):
        mod = r["module_name"]
        ref_bytes = int(r["olean_bytes"])
        ref_sha = r["olean_sha256"]
        if stage_kind == "stage2":
            if idx < 495:
                grp = "PF"
            elif idx < 897:
                grp = "CM"
            else:
                grp = "PROJ"
        else:
            grp = "PROJ"
        p = built_map.get(mod)
        if p is None or not p.is_file():
            missing.append(mod)
            mismatched.append(mod)
            lines.append(f"{idx}\t{grp}\t{mod}\t{ref_bytes}\t-1\t{-1 - ref_bytes}\t{ref_sha}\tMISSING\tFalse")
            continue
        rep_bytes = p.stat().st_size
        rep_sha = sha256_file(p)
        ok = rep_sha == ref_sha
        if ok:
            matches += 1
        else:
            mismatched.append(mod)
        lines.append(f"{idx}\t{grp}\t{mod}\t{ref_bytes}\t{rep_bytes}\t{rep_bytes - ref_bytes}\t{ref_sha}\t{rep_sha}\t{ok}")
    out_tsv.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return matches, mismatched, missing


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Relocatable, hardened Phase C Stage 1-3 live replay reference driver (v2.1.0)")
    ap.add_argument("--release-root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--archive-src", type=Path, required=True, help="Read-only upstream 79c751e0 src/ directory")
    ap.add_argument("--archive-ol", type=Path, required=True, help="Read-only upstream 79c751e0 .olean directory")
    ap.add_argument("--setup-json", type=Path, required=True, help="FullEndpoints.setup.json mapping archive & Mathlib")
    ap.add_argument("--slice-frontend", type=Path, required=True, help="Compiled SliceFrontendV2 executable")
    ap.add_argument("--lean-sysroot", type=Path, required=True, help="Lean 4.33.1 toolchain sysroot")
    ap.add_argument("--packages-dir", type=Path, required=True, help="Pinned Mathlib 0df444a3 .lake/packages directory")
    ap.add_argument("--project-ol", type=Path, required=True, help="Prebuilt project-layer .olean directory")
    ap.add_argument("--gz-ol", type=Path, required=True, help="Prebuilt AlpogeSimplified/WindowToSupply .olean directory")
    ap.add_argument("--out-dir", type=Path, required=True, help="Writable output directory (must have no pre-existing stage .oleans unless --resume)")
    ap.add_argument("--chunk-size", type=int, default=6, help="Modules per SliceFrontendV2 invocation (default: 6)")
    ap.add_argument("--threads", type=int, default=4, help="LEAN_NUM_THREADS for archive chunk builds (default: 4)")
    ap.add_argument(
        "--resume",
        action="store_true",
        help="Explicitly permit resuming from pre-existing stage .olean outputs (hashed and recorded with distinct status PHASE_C_ALL_STAGES_PASS_RESUMED)",
    )
    return ap.parse_args()


def main() -> None:
    args = parse_args()
    t_all = time.time()
    rel_root = args.release_root.resolve()
    out_root = args.out_dir.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    tc_bin = args.lean_sysroot / "bin"
    pkg_libs = [
        d / ".lake" / "build" / "lib" / "lean"
        for d in sorted(args.packages_dir.iterdir())
        if (d / ".lake" / "build" / "lib" / "lean").is_dir()
    ]

    def build_env(ol_dir: Path, audit_dir: Path | None, preload: bool, threads: int, force: bool, extra_lp: list[Path] | None = None) -> dict:
        lp = [str(ol_dir)] + [str(p) for p in (extra_lp or [])] + [str(args.project_ol), str(args.gz_ol), str(args.archive_ol)] + [str(p) for p in pkg_libs]
        env = dict(os.environ)
        env["LEAN_SYSROOT"] = str(args.lean_sysroot)
        env["PATH"] = str(tc_bin) + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = os.pathsep.join(lp)
        env["ALPOGE_READONLY_ARCHIVE"] = str(args.archive_ol)
        env["ALPOGE_OVERLAY_DIR"] = str(ol_dir)
        env["ALPOGE_PRELOAD"] = "1" if preload else "0"
        env["ALPOGE_PRELOAD_THREADS"] = str(threads)
        env["ALPOGE_FORCE_REBUILD"] = "1" if force else "0"
        env["LEAN_NUM_THREADS"] = str(threads)
        if audit_dir is not None:
            env["ALPOGE_LIVE_AUDIT_DIR"] = str(audit_dir)
        else:
            env.pop("ALPOGE_LIVE_AUDIT_DIR", None)
        return env

    # C2: verify disk existence of 892 verbatim upstream .oleans
    tsv_rows = load_tsv_rows(rel_root / "patches/live_cuts/stage2_897_modules.tsv")
    verbatim_mods = [r["module_name"] for r in tsv_rows if r["status"] == "verbatim"]
    missing_ol = [m for m in verbatim_mods if not (args.archive_ol / mod_rel(m, ".olean")).is_file()]
    if missing_ol:
        raise RuntimeError(f"Missing {len(missing_ol)} verbatim .oleans in {args.archive_ol}")

    # B: reconstruct and SHA-verify Stage 1-3 sources
    src_work = out_root / "reconstructed_src"
    for st in ("1", "2", "3"):
        res = subprocess.run(
            [sys.executable, "-B", str(rel_root / "tools/live_cuts/run_live_cuts_repro.py"),
             "--stage", st, "--archive-src", str(args.archive_src), "--work-dir", str(src_work)],
            cwd=str(rel_root),
        )
        if res.returncode != 0:
            raise RuntimeError(f"run_live_cuts_repro --stage {st} failed rc={res.returncode}")

    base_setup = json.loads(args.setup_json.read_bytes())
    all_arts = dict(base_setup["importArts"])
    for f in args.gz_ol.rglob("*.olean"):
        all_arts[".".join(f.relative_to(args.gz_ol).with_suffix("").parts)] = [[str(f)]]
    for f in args.project_ol.glob("*.olean"):
        all_arts[f.stem] = [[str(f)]]

    arch_str = str(args.archive_ol).lower()
    arch_arts = {k: v for k, v in all_arts.items() if v and v[0] and arch_str in str(v[0][0]).lower()}
    non_arch_arts = {k: v for k, v in all_arts.items() if k not in arch_arts}

    def parse_stage_manifest(stage_dir: Path, ol_dir: Path):
        mods, src_map, ol_map = [], {}, {}
        for idx, line in enumerate((stage_dir / "archive_manifest.tsv").read_text(encoding="utf-8").splitlines()):
            if not line.strip():
                continue
            m, s, _ = line.split("\t", 2)
            mods.append(m)
            src_map[m] = Path(s)
            ol_map[m] = ol_dir / f"s_{idx:04d}.olean"
        return mods, src_map, ol_map

    lc_src = rel_root / "lean/archive_linked/live_cuts"

    # Prepare all stage paths upfront so we enforce clean-dir / --resume strictly before compiling anything
    s1_dir = out_root / "stage1"
    s1_ol = s1_dir / "ol"
    s2_dir = out_root / "stage2"
    s2_ol = s2_dir / "ol"
    s3_dir = out_root / "stage3"
    s3_ol = s3_dir / "ol"
    for d in (s1_ol, s2_ol, s3_ol):
        d.mkdir(parents=True, exist_ok=True)

    s1_raw, s1_src, s1_ol_map = parse_stage_manifest(src_work / "stage1", s1_ol)
    s1_proj = [
        ("PrincipalDirect", lc_src / "PrincipalDirect_P.lean", s1_ol / "PrincipalDirect.olean"),
        ("PrincipalSupply", lc_src / "PrincipalSupply_live.lean", s1_ol / "PrincipalSupply.olean"),
        ("CutClosedRH", lc_src / "CutClosedRH_P.lean", s1_ol / "CutClosedRH.olean"),
    ]
    s2_mods, s2_src, s2_ol_map = parse_stage_manifest(src_work / "stage2", s2_ol)
    s2_proj = [
        ("PrincipalDirect", lc_src / "PrincipalDirect_PFCM.lean", s2_ol / "PrincipalDirect.olean"),
        ("PrincipalSupply", lc_src / "PrincipalSupply_live.lean", s2_ol / "PrincipalSupply.olean"),
        ("CutClosedRH", lc_src / "CutClosedRH_PFCM.lean", s2_ol / "CutClosedRH.olean"),
    ]
    s3_proj = [
        ("PrincipalThmBcOne", lc_src / "PrincipalThmBcOne.lean", s3_ol / "PrincipalThmBcOne.olean"),
        ("PrincipalDirect", lc_src / "PrincipalDirect_PFCM_Stick.lean", s3_ol / "PrincipalDirect.olean"),
        ("PrincipalSupply", lc_src / "PrincipalSupply_live.lean", s3_ol / "PrincipalSupply.olean"),
        ("CutClosedRH", lc_src / "CutClosedRH_PFCM_Stick.lean", s3_ol / "CutClosedRH.olean"),
    ]

    # Enforce clean-from-scratch vs explicit --resume
    preexisting: dict[str, dict[str, dict]] = {
        "stage1_arch": {},
        "stage2_arch": {},
        "project_detected_and_force_rebuilt": {},
        "stale_audits_detected_and_removed": {},
    }
    for m, p in s1_ol_map.items():
        if p.exists():
            preexisting["stage1_arch"][m] = {"path": p.name, "bytes": p.stat().st_size, "sha256": sha256_file(p)}
    for m, p in s2_ol_map.items():
        if p.exists():
            preexisting["stage2_arch"][m] = {"path": p.name, "bytes": p.stat().st_size, "sha256": sha256_file(p)}
    for stage_tag, plist in (("stage1", s1_proj), ("stage2", s2_proj), ("stage3", s3_proj)):
        for m, _, p in plist:
            if p.exists():
                preexisting["project_detected_and_force_rebuilt"][f"{stage_tag}:{m}"] = {
                    "path": p.name,
                    "bytes": p.stat().st_size,
                    "sha256": sha256_file(p),
                }
    for stage_tag, sdir in (("stage1", s1_dir), ("stage2", s2_dir), ("stage3", s3_dir)):
        aud_p = sdir / "CutClosedRH.audit.json"
        if aud_p.exists():
            preexisting["stale_audits_detected_and_removed"][stage_tag] = {
                "path": aud_p.name,
                "bytes": aud_p.stat().st_size,
                "sha256": sha256_file(aud_p),
            }

    total_preexisting_oleans = (
        len(preexisting["stage1_arch"])
        + len(preexisting["stage2_arch"])
        + len(preexisting["project_detected_and_force_rebuilt"])
    )
    total_stale_audits = len(preexisting["stale_audits_detected_and_removed"])
    if (total_preexisting_oleans > 0 or total_stale_audits > 0) and not args.resume:
        raise RuntimeError(
            f"Refusing clean/from-scratch run: found {total_preexisting_oleans} pre-existing target .olean file(s) "
            f"and {total_stale_audits} stale audit file(s) under {out_root} "
            f"(stage1_arch={len(preexisting['stage1_arch'])}, "
            f"stage2_arch={len(preexisting['stage2_arch'])}, "
            f"project={len(preexisting['project_detected_and_force_rebuilt'])}, "
            f"stale_audits={total_stale_audits}). "
            f"Use an empty --out-dir for a clean replay, or pass --resume explicitly."
        )

    execution_mode = "resume" if (args.resume and (total_preexisting_oleans > 0 or total_stale_audits > 0)) else "clean_from_scratch"

    def run_chunked(
        label: str,
        out_dir: Path,
        ol_dir: Path,
        setup_p: Path,
        mods: list[str],
        src_map: dict[str, Path],
        ol_map: dict[str, Path],
        chunk_size: int,
        preexisting_mods: set[str],
    ) -> tuple[float, dict]:
        log_dir = out_dir / "logs"
        log_dir.mkdir(parents=True, exist_ok=True)
        t0 = time.time()
        reused = [m for m in mods if m in preexisting_mods and ol_map[m].exists()] if args.resume else []
        reused_set = set(reused)
        completed_in_run: set[str] = set()
        remaining = [m for m in mods if m not in reused_set]
        pos = chunk_idx = 0
        cur_chunk = chunk_size
        while pos < len(remaining):
            batch = [m for m in remaining[pos : pos + cur_chunk] if m not in completed_in_run]
            if not batch:
                pos += cur_chunk
                continue
            man = out_dir / f"manifest_{label}_{chunk_idx:03d}.tsv"
            man.write_text("\n".join(f"{m}\t{src_map[m]}\t{ol_map[m]}" for m in batch) + "\n", encoding="utf-8")
            log_p = log_dir / f"{label}_{chunk_idx:03d}.log"
            env = build_env(ol_dir, audit_dir=None, preload=False, threads=args.threads, force=not args.resume)
            with log_p.open("w", encoding="utf-8") as lf:
                res = subprocess.run([str(args.slice_frontend), str(setup_p), str(man)], cwd=str(out_dir), env=env, stdout=lf, stderr=subprocess.STDOUT)
            newly_built = [m for m in batch if ol_map[m].is_file()]
            completed_in_run.update(newly_built)
            chunk_idx += 1
            if res.returncode == 0 and len(newly_built) == len(batch):
                pos += cur_chunk
                cur_chunk = chunk_size
            elif len(newly_built) > 0:
                remaining = [m for m in mods if m not in reused_set and m not in completed_in_run]
                pos = 0
                cur_chunk = max(2, len(newly_built))
            else:
                raise RuntimeError(f"[{label}] 0 progress (rc={res.returncode}); inspect {log_p}")
        stats = {
            "total_modules": len(mods),
            "compiled_count": len(completed_in_run),
            "reused_existing_count": len(reused_set),
            "chunk_invocations": chunk_idx,
        }
        return round(time.time() - t0, 2), stats

    # Stage 1
    s1_mods = topo_sort_mods(s1_raw, s1_src, args.archive_src)
    s1_arts = dict(non_arch_arts)
    for m in compute_tight_imports(s1_mods, s1_src, arch_arts, args.archive_src):
        s1_arts[m] = arch_arts[m]
    for m in s1_mods:
        s1_arts[m] = [[str(s1_ol_map[m])]]
    s1_setup = s1_dir / "stage1_arch.setup.json"
    s1_setup.write_text(json.dumps({**{k: v for k, v in base_setup.items() if k not in ("importArts", "name")}, "name": s1_mods[-1], "importArts": s1_arts}), encoding="utf-8")
    dt_s1_arch, s1_arch_stats = run_chunked(
        "stage1_arch", s1_dir, s1_ol, s1_setup, s1_mods, s1_src, s1_ol_map,
        chunk_size=min(7, args.chunk_size), preexisting_mods=set(preexisting["stage1_arch"]),
    )

    s1_fin_arts = {**all_arts, **{m: [[str(s1_ol_map[m])]] for m in s1_mods}, **{m: [[str(o)]] for m, _, o in s1_proj}}
    s1_fin_setup = s1_dir / "stage1_final.setup.json"
    s1_fin_setup.write_text(json.dumps({**{k: v for k, v in base_setup.items() if k not in ("importArts", "name")}, "name": "CutClosedRH", "importArts": s1_fin_arts}), encoding="utf-8")
    s1_fin_man = s1_dir / "stage1_final.tsv"
    s1_fin_man.write_text("\n".join(f"{m}\t{s}\t{o}" for m, s, o in s1_proj) + "\n", encoding="utf-8")
    (s1_dir / "CutClosedRH.targets.txt").write_text("PrincipalSupply.hSup\nAlpogeLiveCutP.closedRH\n", encoding="utf-8")
    shutil.copy2(src_work / "stage1/landmarks.txt", s1_dir / "landmarks.txt")
    if (s1_dir / "CutClosedRH.audit.json").exists():
        (s1_dir / "CutClosedRH.audit.json").unlink()
    t_s1f = time.time()
    if subprocess.run([str(args.slice_frontend), str(s1_fin_setup), str(s1_fin_man)], cwd=str(s1_dir), env=build_env(s1_ol, s1_dir, True, 8, True)).returncode != 0:
        raise RuntimeError("Stage 1 final failed")
    dt_s1_fin = round(time.time() - t_s1f, 2)
    s1_audit = json.loads((s1_dir / "CutClosedRH.audit.json").read_text(encoding="utf-8"))
    shutil.copy2(s1_dir / "CutClosedRH.audit.json", out_root / "phaseC_stage1_CutClosedRH.audit.json")

    # Stage 2
    pf_mods = topo_sort_mods(s2_mods[:495], s2_src, args.archive_src)
    cm_mods = topo_sort_mods(s2_mods[495:], s2_src, args.archive_src)

    def make_setup(target_mods: list[str], out_p: Path):
        needed = compute_tight_imports(target_mods, s2_src, arch_arts, args.archive_src)
        m_arts = {**non_arch_arts, **{m: arch_arts[m] for m in needed}, **{m: [[str(s2_ol_map[m])]] for m in target_mods}}
        out_p.write_text(json.dumps({**{k: v for k, v in base_setup.items() if k not in ("importArts", "name")}, "name": target_mods[-1], "importArts": m_arts}), encoding="utf-8")

    pf_setup, cm_setup = s2_dir / "pf.setup.json", s2_dir / "cm.setup.json"
    make_setup(pf_mods, pf_setup)
    make_setup(cm_mods, cm_setup)
    dt_s2_pf, s2_pf_stats = run_chunked(
        "stage2_PF", s2_dir, s2_ol, pf_setup, pf_mods, s2_src, s2_ol_map,
        chunk_size=args.chunk_size, preexisting_mods=set(preexisting["stage2_arch"]),
    )
    dt_s2_cm, s2_cm_stats = run_chunked(
        "stage2_CM", s2_dir, s2_ol, cm_setup, cm_mods, s2_src, s2_ol_map,
        chunk_size=args.chunk_size, preexisting_mods=set(preexisting["stage2_arch"]),
    )

    s2_fin_arts = {**all_arts, **{m: [[str(s2_ol_map[m])]] for m in s2_mods}, **{m: [[str(o)]] for m, _, o in s2_proj}}
    s2_fin_setup = s2_dir / "stage2_final.setup.json"
    s2_fin_setup.write_text(json.dumps({**{k: v for k, v in base_setup.items() if k not in ("importArts", "name")}, "name": "CutClosedRH", "importArts": s2_fin_arts}), encoding="utf-8")
    s2_fin_man = s2_dir / "stage2_final.tsv"
    s2_fin_man.write_text("\n".join(f"{m}\t{s}\t{o}" for m, s, o in s2_proj) + "\n", encoding="utf-8")
    (s2_dir / "CutClosedRH.targets.txt").write_text("PrincipalSupply.hSup\nAlpogeLiveCutPFCM.closedRH\n", encoding="utf-8")
    shutil.copy2(src_work / "stage2/landmarks.txt", s2_dir / "landmarks.txt")
    if (s2_dir / "CutClosedRH.audit.json").exists():
        (s2_dir / "CutClosedRH.audit.json").unlink()
    t_s2f = time.time()
    if subprocess.run([str(args.slice_frontend), str(s2_fin_setup), str(s2_fin_man)], cwd=str(s2_dir), env=build_env(s2_ol, s2_dir, True, 8, True)).returncode != 0:
        raise RuntimeError("Stage 2 final failed")
    dt_s2_fin = round(time.time() - t_s2f, 2)
    s2_audit = json.loads((s2_dir / "CutClosedRH.audit.json").read_text(encoding="utf-8"))
    shutil.copy2(s2_dir / "CutClosedRH.audit.json", out_root / "phaseC_stage2_CutClosedRH.audit.json")

    # Stage 3
    s3_fin_arts = {**all_arts, **{m: [[str(s2_ol_map[m])]] for m in s2_mods}, **{m: [[str(o)]] for m, _, o in s3_proj}}
    s3_fin_setup = s3_dir / "stage3_final.setup.json"
    s3_fin_setup.write_text(json.dumps({**{k: v for k, v in base_setup.items() if k not in ("importArts", "name")}, "name": "CutClosedRH", "importArts": s3_fin_arts}), encoding="utf-8")
    s3_fin_man = s3_dir / "stage3_final.tsv"
    s3_fin_man.write_text("\n".join(f"{m}\t{s}\t{o}" for m, s, o in s3_proj) + "\n", encoding="utf-8")
    (s3_dir / "CutClosedRH.targets.txt").write_text("PrincipalSupply.hSup\nAlpogeLiveCutPFCMStick.closedRH\n", encoding="utf-8")
    shutil.copy2(src_work / "stage3/landmarks.txt", s3_dir / "landmarks.txt")
    if (s3_dir / "CutClosedRH.audit.json").exists():
        (s3_dir / "CutClosedRH.audit.json").unlink()
    t_s3f = time.time()
    if subprocess.run([str(args.slice_frontend), str(s3_fin_setup), str(s3_fin_man)], cwd=str(s3_dir), env=build_env(s3_ol, s3_dir, True, 8, True, extra_lp=[s2_ol])).returncode != 0:
        raise RuntimeError("Stage 3 final failed")
    dt_s3_fin = round(time.time() - t_s3f, 2)
    s3_audit = json.loads((s3_dir / "CutClosedRH.audit.json").read_text(encoding="utf-8"))
    shutil.copy2(s3_dir / "CutClosedRH.audit.json", out_root / "phaseC_stage3_CutClosedRH.audit.json")

    # Write 900-row Stage 2 & 4-row Stage 3 per-object comparison TSVs
    s2_ref = load_tsv_rows(rel_root / "receipts/archive_linked/stage2_900_oleans_sha256.tsv")
    s2_built = {**{m: s2_ol_map[m] for m in s2_mods}, **{m: o for m, _, o in s2_proj}}
    s2_tsv = out_root / "phaseC_stage2_900_olean_compare.tsv"
    s2_match, s2_mismatches, s2_missing = write_olean_compare_tsv(s2_ref, s2_built, s2_tsv, "stage2")

    s3_ref = load_tsv_rows(rel_root / "receipts/archive_linked/stage3_4_oleans_sha256.tsv")
    s3_built = {m: o for m, _, o in s3_proj}
    s3_tsv = out_root / "phaseC_stage3_4_olean_compare.tsv"
    s3_match, s3_mismatches, s3_missing = write_olean_compare_tsv(s3_ref, s3_built, s3_tsv, "stage3")

    # Strict scientific invariant validation against bundled baseline audits
    b1 = json.loads((rel_root / "receipts/archive_linked/CutClosedRH.audit.json").read_text(encoding="utf-8"))
    b2 = json.loads((rel_root / "receipts/archive_linked/CutClosedRH_PFCM_hironaka.audit.json").read_text(encoding="utf-8"))
    b3 = json.loads((rel_root / "receipts/archive_linked/CutClosedRH_PFCM_hironaka_stick.audit.json").read_text(encoding="utf-8"))

    validation_errors: list[str] = []
    validation_errors.extend(validate_stage_audit("stage1", s1_audit, b1, ["PrincipalSupply.hSup", "AlpogeLiveCutP.closedRH"]))
    validation_errors.extend(validate_stage_audit("stage2", s2_audit, b2, ["PrincipalSupply.hSup", "AlpogeLiveCutPFCM.closedRH"]))
    validation_errors.extend(validate_stage_audit("stage3", s3_audit, b3, ["PrincipalSupply.hSup", "AlpogeLiveCutPFCMStick.closedRH"]))

    for m, _, p in s1_proj:
        if not p.is_file():
            validation_errors.append(f"stage1: missing project .olean {m}")
    for m in s1_mods:
        if not s1_ol_map[m].is_file():
            validation_errors.append(f"stage1: missing archive .olean {m}")
    if s2_missing:
        validation_errors.append(f"stage2: missing {len(s2_missing)} .olean output(s), e.g. {s2_missing[:5]}")
    if s3_missing:
        validation_errors.append(f"stage3: missing {len(s3_missing)} .olean output(s): {s3_missing}")

    validation_passed = len(validation_errors) == 0
    if not validation_passed:
        status = "PHASE_C_VALIDATION_FAILED"
    elif execution_mode == "resume":
        status = "PHASE_C_ALL_STAGES_PASS_RESUMED"
    else:
        status = "PHASE_C_ALL_STAGES_PASS"

    actually_reused_archive_total = (
        s1_arch_stats["reused_existing_count"]
        + s2_pf_stats["reused_existing_count"]
        + s2_cm_stats["reused_existing_count"]
    )
    summary = {
        "status": status,
        "execution_mode": execution_mode,
        "resume_flag": bool(args.resume),
        "preexisting_oleans_reused_total": actually_reused_archive_total,
        "preexisting_oleans_detected_total": total_preexisting_oleans,
        "preexisting_project_oleans_rebuilt_total": len(preexisting["project_detected_and_force_rebuilt"]),
        "stale_audits_removed_total": total_stale_audits,
        "validation_passed": validation_passed,
        "validation_errors": validation_errors,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_wall_sec": round(time.time() - t_all, 2),
        "c2_verbatim_archive_oleans": {"total": len(verbatim_mods), "missing": 0},
        "comparison_tsvs": {
            "stage2": s2_tsv.name,
            "stage3": s3_tsv.name,
        },
        "stage1": {
            "arch_sec": dt_s1_arch,
            "final_sec": dt_s1_fin,
            "arch_stats": s1_arch_stats,
            "audit": s1_audit,
        },
        "stage2": {
            "pf_sec": dt_s2_pf,
            "cm_sec": dt_s2_cm,
            "final_sec": dt_s2_fin,
            "pf_stats": s2_pf_stats,
            "cm_stats": s2_cm_stats,
            "olean_sha_match": f"{s2_match}/{len(s2_ref)}",
            "olean_sha_mismatches_count": len(s2_mismatches),
            "olean_sha_mismatches_sample": s2_mismatches[:20],
            "audit": s2_audit,
        },
        "stage3": {
            "final_sec": dt_s3_fin,
            "olean_sha_match": f"{s3_match}/{len(s3_ref)}",
            "olean_sha_mismatches": s3_mismatches,
            "audit": s3_audit,
        },
    }
    if execution_mode == "resume":
        summary["preexisting_objects_recorded"] = preexisting

    (out_root / "PHASE_C_REPLAY_SUMMARY.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    if not validation_passed:
        print(f"PHASE_C_COMPLETE=FAIL ({len(validation_errors)} validation error(s))", flush=True)
        for err in validation_errors:
            print(f"  VALIDATION_ERROR: {err}", flush=True)
        sys.exit(1)
    if execution_mode == "resume":
        print("PHASE_C_COMPLETE=PASS_RESUMED", flush=True)
    else:
        print("PHASE_C_COMPLETE=PASS", flush=True)


if __name__ == "__main__":
    main()
