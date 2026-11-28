#!/usr/bin/env python3
"""Dependency-ordered reproduction runner for all 21 archive-free primary Lean 4.33.1 modules
(14 baseline v2.0.0 + 7 v2.2.0 upgrades; 248 primary targets), 7 pure-Mathlib support
modules, and 3 checker-diagnostic modules (31 standalone modules, 252 receipt targets total).

Usage (after `lake exe cache get && lake build Mathlib` with leanprover/lean4:v4.33.1):
  python -B tools/reproduce_lean4.py --packages-dir .lake/packages
  python -B tools/reproduce_lean4.py --packages-dir .lake/packages --external-check \
      --lean4export /path/to/lean4export --checker-bin /path/to/checkers/bin
  python -B tools/reproduce_lean4.py --packages-dir .lake/packages --baseline-only
"""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

SUPPORT_LEAN_FLAGS = [
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-DmaxSynthPendingDepth=3",
]

SUPPORT_ORDER = [
    "AlpogeSimplified.CoreGeometricLemmas",
    "AlpogeSimplified.Footnote7NoBehrend",
    "AlpogeSimplified.ZetaAnalyticEngine",
    "AlpogeSimplified.ZetaCharacterCollapse",
    "AlpogeSimplified.ArchitectureSimplified",
    "RHPrimeCounting",
    "AlpogePrimeCountingBridge",
]

CORE_ORDER = [
    ("SphereFreeBehrend", "SphereFreeBehrend_VERIFICATION.json"),
    ("KLevelPAdicInterpolation", "KLevelPAdicInterpolation_VERIFICATION.json"),
    ("KLevelChainIIArcs", "KLevelChainIIArcs_VERIFICATION.json"),
    ("SelbergPositiveWindowRH", "SelbergPositiveWindowRH_VERIFICATION.json"),
    ("DedekindAndDirichletWindows", "DedekindAndDirichletWindows_VERIFICATION.json"),
    ("AbelianDedekindWindows", "AbelianDedekindWindows_VERIFICATION.json"),
    ("SubPolynomialWindowRH", "SubPolynomialWindowRH_VERIFICATION.json"),
    ("SubPolyZetaDensityBarriers", "SubPolyZetaDensityBarriers_VERIFICATION.json"),
]

COMPANION_ORDER = [
    ("AlpogeHumanCore.TextbookCatalogue", None),
    ("AlpogeHumanCore.FormalismDecompressed", None),
    ("AlpogeHumanCore.PrincipalReductionEngine", None),
    ("AlpogeHumanCore.RHAndSharpPrimes", "GOAL_B_DUAL_LAYER_VERIFICATION.json"),
    ("CertificateGroundingFamP", "CertificateGroundingFamP_VERIFICATION.json"),
    ("GeneralizedWindowRH", "GOAL_C2_VERIFICATION.json"),
]

UPGRADES_ORDER = [
    ("SubPolySuperoscSeries", "SubPolySuperoscSeries_VERIFICATION.json"),
    ("PostRHAbelianClosure", "PostRHAbelianClosure_VERIFICATION.json"),
    ("T6Growth", "T6_T6Growth_WAVE2.json"),
    ("T6Coefficients", "T6_T6Coefficients_WAVE2.json"),
    ("T6LocalEuler", "T6_T6LocalEuler_WAVE2.json"),
    ("T6Rankin", "T6_T6Rankin_WAVE2.json"),
    ("PostRHNonAbelianFrontier", "T6_PostRHNonAbelianFrontier_WAVE2.json"),
]

DIAGNOSTICS_ORDER = [
    ("ConLecheNestedRepro", "ConLecheNestedRepro_VERIFICATION.json", True),
    ("ConLecheMutualRepro", "ConLecheMutualRepro_VERIFICATION.json", True),
    ("PrincipalizationCertRepro", "PrincipalizationCertRepro_VERIFICATION.json", False),
]


def fail(msg: str) -> None:
    print(f"ERROR: {msg}", file=sys.stderr, flush=True)
    sys.exit(1)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_bin(name: str, bin_dir: str | None) -> str:
    if bin_dir:
        bdir = Path(bin_dir).resolve()
        for cand in [bdir / name, bdir / f"{name}.exe"]:
            if cand.is_file():
                return str(cand.resolve())
    found = shutil.which(name) or shutil.which(f"{name}.exe")
    if found:
        return str(Path(found).resolve())
    raise FileNotFoundError(f"Executable '{name}' not found (checked dir={bin_dir!r} and PATH)")


def extract_targets(receipt_path: Path, repo_root: Path) -> list[str]:
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    if isinstance(data.get("exported_targets"), list):
        return data["exported_targets"]
    if isinstance(data.get("targets"), list):
        return data["targets"]
    if "lean" in data and "stdout" in data["lean"]:
        return re.findall(r"'([^']+)' depends on axioms:", data["lean"]["stdout"])
    if "clean_layer" in data:
        manifest = repo_root / "receipts/five_kernel/GOAL_B_21_TARGETS.json"
        if not manifest.is_file():
            fail(f"Missing target manifest: {manifest}")
        return json.loads(manifest.read_text(encoding="utf-8"))["targets"]
    raise ValueError(f"Cannot extract target list from {receipt_path}")


def run_cmd(cmd: list[str], cwd: Path, env: dict, stdout_file: Path | None = None) -> int:
    if stdout_file is not None:
        with stdout_file.open("wb") as fh:
            res = subprocess.run(cmd, cwd=str(cwd), env=env, stdout=fh, stderr=subprocess.PIPE)
        if res.returncode != 0:
            sys.stderr.write(res.stderr.decode("utf-8", errors="replace"))
        return res.returncode
    res = subprocess.run(cmd, cwd=str(cwd), env=env)
    return res.returncode


def main():
    repo_root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Dependency-ordered Lean 4.33.1 reproduction runner (v2.2.0)")
    ap.add_argument("--packages-dir", default=os.environ.get("LAKE_PACKAGES_DIR", str(repo_root / ".lake/packages")),
                    help="Path to Lake .lake/packages directory containing built Mathlib .olean files")
    ap.add_argument("--lean-bin", default=os.environ.get("LEAN_BIN"), help="Directory containing lean and leanchecker")
    ap.add_argument("--external-check", action="store_true", help="Also run lean4export, con-leche, con-ron, nanoda_bin")
    ap.add_argument("--allow-export-drift", action="store_true", help="Warn instead of failing if rebuilt .export bytes/SHA-256 differ from archived receipt")
    ap.add_argument("--baseline-only", action="store_true", help="Run only the 24 baseline v2.0.0 modules (151 targets) instead of all 31 v2.2.0 modules (252 targets)")
    ap.add_argument("--lean4export", default=os.environ.get("LEAN4EXPORT_BIN"), help="Path to lean4export binary or directory")
    ap.add_argument("--checker-bin", default=os.environ.get("CHECKER_BIN"), help="Directory containing con-leche, con-ron, nanoda_bin")
    ap.add_argument("--json-out", default=None, help="Optional path to write a structured JSON verification receipt")
    ap.add_argument("--dry-run", action="store_true", help="Print the exact build and check plan without executing")
    args = ap.parse_args()
    t_start = time.time()
    rec_modules = []
    rec_external = []

    lean_dir = repo_root / "lean"
    support_root = (lean_dir / "support").resolve()
    core_root = (lean_dir / "core").resolve()
    companion_root = (lean_dir / "companion").resolve()
    upgrades_root = (lean_dir / "upgrades").resolve()
    diag_root = (lean_dir / "checker_diagnostics").resolve()

    pkg_dir = Path(args.packages_dir).resolve()
    pkg_libs = [
        d / ".lake" / "build" / "lib" / "lean"
        for d in sorted(pkg_dir.iterdir())
        if d.is_dir() and (d / ".lake" / "build" / "lib" / "lean").exists()
    ] if pkg_dir.is_dir() else []

    env = dict(os.environ)
    if args.lean_bin:
        env["LEAN_SYSROOT"] = str(Path(args.lean_bin).resolve().parent)
        env["PATH"] = str(Path(args.lean_bin).resolve()) + os.pathsep + env.get("PATH", "")

    existing_lp = [p for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    base_lp = [str(support_root), str(core_root), str(companion_root), str(upgrades_root), str(diag_root)] + [str(p) for p in pkg_libs] + existing_lp
    env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(base_lp))

    lean_exe = "lean" if args.dry_run else resolve_bin("lean", args.lean_bin)
    lc_exe = "leanchecker" if args.dry_run else resolve_bin("leanchecker", args.lean_bin)

    def compile_and_check(root: Path, mod: str, extra_flags: list[str] | None = None):
        rel = Path(*mod.split("."))
        src = root / f"{rel}.lean"
        out = root / f"{rel}.olean"
        cmd1 = [lean_exe, f"--root={root}"] + (extra_flags or []) + ["-o", str(out), str(src)]
        cmd2 = [lc_exe, mod]
        if args.dry_run:
            print(" ", " ".join(cmd1))
            print(" ", " ".join(cmd2))
            return
        tm0 = time.time()
        if run_cmd(cmd1, root, env) != 0:
            fail(f"lean failed on {mod}")
        t_lean = round(time.time() - tm0, 3)
        tm1 = time.time()
        if run_cmd(cmd2, root, env) != 0:
            fail(f"leanchecker failed on {mod}")
        t_lc = round(time.time() - tm1, 3)
        rec_modules.append({
            "module": mod,
            "source_sha256": sha256_file(src),
            "olean_sha256": sha256_file(out),
            "lean_exit": 0,
            "lean_sec": t_lean,
            "leanchecker_exit": 0,
            "leanchecker_sec": t_lc,
        })

    def replay_external(root: Path, mod: str, receipt_path: Path, expect_con_pass: bool = True):
        rdata = json.loads(receipt_path.read_text(encoding="utf-8"))
        targets = extract_targets(receipt_path, repo_root)
        exp_file = root / f"{mod.replace('.', '_')}.export"
        if args.dry_run:
            print(f"  [external] {mod}: {len(targets)} targets -> {exp_file.name}")
            return
        l4e = str(Path(args.lean4export).resolve()) if (args.lean4export and Path(args.lean4export).is_file()) else resolve_bin("lean4export", args.lean4export or args.lean_bin)
        if run_cmd([l4e, mod, "--"] + targets, root, env, stdout_file=exp_file) != 0:
            fail(f"lean4export failed on {mod}")
        exp_meta = rdata.get("export") or rdata.get("external_kernels", {}).get("export", {})
        actual_bytes = exp_file.stat().st_size
        actual_sha = sha256_file(exp_file)
        if exp_meta.get("bytes") is not None:
            match_b = (actual_bytes == exp_meta["bytes"])
            match_s = (actual_sha == exp_meta.get("sha256"))
            print(f"  [export-compare] {mod}: bytes={actual_bytes} (receipt={exp_meta['bytes']}, match={match_b}), sha_match={match_s}", flush=True)
            if (not match_b or not match_s) and not args.allow_export_drift:
                fail(f"Rebuilt export mismatch on {mod} (pass --allow-export-drift to warn only)")

        cfg = root / f"nanoda_{mod.replace('.', '_')}.json"
        cfg.write_text(json.dumps({
            "export_file_path": str(exp_file),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
            "pp_to_stdout": False,
        }, indent=2), encoding="utf-8")
        try:
            env_chk = dict(os.environ)
            if args.checker_bin:
                env_chk["PATH"] = str(Path(args.checker_bin).resolve()) + os.pathsep + env_chk.get("PATH", "")
            con_exits = {}
            for cname in ["con-leche", "con-ron"]:
                rc = run_cmd([resolve_bin(cname, args.checker_bin), "--verified", str(exp_file)], root, env_chk)
                con_exits[cname] = rc
                if expect_con_pass and rc != 0:
                    fail(f"{cname} failed on {mod} (exit {rc})")
                if not expect_con_pass:
                    if rc not in (0, 2):
                        fail(f"Unexpected {cname} exit code {rc} on diagnostic {mod} (expected 2 on v4.36.0 bundled build, or 0 on newer source builds)")
                    print(f"  [diagnostic] {cname} on {mod}: exit={rc} ({'declined as in v4.36.0 bundled build' if rc == 2 else 'accepted by newer build'})", flush=True)
            if run_cmd([resolve_bin("nanoda_bin", args.checker_bin), str(cfg)], root, env_chk) != 0:
                fail(f"nanoda_bin failed on {mod}")
            rec_external.append({
                "module": mod,
                "targets_count": len(targets),
                "export_bytes": actual_bytes,
                "export_sha256": actual_sha,
                "receipt_export_bytes": exp_meta.get("bytes"),
                "receipt_export_sha256": exp_meta.get("sha256"),
                "export_bytes_match": (actual_bytes == exp_meta.get("bytes")) if exp_meta.get("bytes") is not None else None,
                "export_sha256_match": (actual_sha == exp_meta.get("sha256")) if exp_meta.get("sha256") is not None else None,
                "con_leche_exit": con_exits["con-leche"],
                "con_ron_exit": con_exits["con-ron"],
                "nanoda_bin_exit": 0,
            })
        finally:
            if cfg.exists():
                cfg.unlink()

    print("=== 1. Support modules (7 files, lean + leanchecker) ===", flush=True)
    for mod in SUPPORT_ORDER:
        flags = SUPPORT_LEAN_FLAGS if mod.startswith("AlpogeSimplified.") else []
        compile_and_check(support_root, mod, extra_flags=flags)

    print("=== 2. Pure-Mathlib core modules (8 files, 103 targets) ===", flush=True)
    for mod, rname in CORE_ORDER:
        compile_and_check(core_root, mod)
        if args.external_check:
            replay_external(core_root, mod, repo_root / "receipts/five_kernel" / rname, True)

    print("=== 3. Archive-free companion modules (6 files, 44 targets) ===", flush=True)
    for mod, rname in COMPANION_ORDER:
        compile_and_check(companion_root, mod)
        if args.external_check and rname:
            replay_external(companion_root, mod, repo_root / "receipts/five_kernel" / rname, True)

    if not args.baseline_only:
        print("=== 3b. Upgrade modules v2.2.0 (7 files, 101 targets) ===", flush=True)
        for mod, rname in UPGRADES_ORDER:
            compile_and_check(upgrades_root, mod)
            if args.external_check:
                replay_external(upgrades_root, mod, repo_root / "receipts/five_kernel" / rname, True)

    print("=== 4. Checker diagnostics (3 files, 4 targets) ===", flush=True)
    for mod, rname, expect_con in DIAGNOSTICS_ORDER:
        compile_and_check(diag_root, mod)
        if args.external_check:
            replay_external(diag_root, mod, repo_root / "receipts/checker_diagnostics" / rname, expect_con)

    # 5. Exhaustive independent axiom audit across all receipt targets (with pp.fullNames true)
    expected_total_targets = 151 if args.baseline_only else 252
    axiom_audit = {"status": "SKIPPED_DRY_RUN"}
    if not args.dry_run:
        print(f"=== 5. Exhaustive axiom audit ({expected_total_targets} receipt targets, pp.fullNames=true) ===", flush=True)
        allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
        all_target_groups = [
            ("core", core_root, [m for m, _ in CORE_ORDER],
             [t for _, rn in CORE_ORDER for t in extract_targets(repo_root / "receipts/five_kernel" / rn, repo_root)]),
            ("companion", companion_root, [m for m, _ in COMPANION_ORDER],
             [t for _, rn in COMPANION_ORDER if rn for t in extract_targets(repo_root / "receipts/five_kernel" / rn, repo_root)]),
        ]
        if not args.baseline_only:
            all_target_groups.append(
                ("upgrades", upgrades_root, [m for m, _ in UPGRADES_ORDER],
                 [t for _, rn in UPGRADES_ORDER for t in extract_targets(repo_root / "receipts/five_kernel" / rn, repo_root)])
            )
        all_target_groups.append(
            ("diag", diag_root, [m for m, _, _ in DIAGNOSTICS_ORDER],
             [t for _, rn, _ in DIAGNOSTICS_ORDER for t in extract_targets(repo_root / "receipts/checker_diagnostics" / rn, repo_root)])
        )
        checked_targets = 0
        axiom_free_count = 0
        axiom_union = set()
        for grp_name, grp_root, grp_mods, grp_targets in all_target_groups:
            probe_lean = grp_root / f"_axiom_audit_{grp_name}.lean"
            try:
                lines = [f"import {m}" for m in grp_mods] + ["set_option pp.fullNames true"] + [f"#print axioms {t}" for t in grp_targets]
                probe_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")
                res_ax = subprocess.run([lean_exe, str(probe_lean)], cwd=str(grp_root), env=env, capture_output=True, text=True)
                if res_ax.returncode != 0:
                    fail(f"Exhaustive axiom audit failed on group {grp_name}: {(res_ax.stdout + res_ax.stderr).strip()}")
                out_ax = res_ax.stdout
                for t in grp_targets:
                    if f"'{t}' does not depend on any axioms" in out_ax:
                        checked_targets += 1
                        axiom_free_count += 1
                        continue
                    m_ax = re.search(rf"'{re.escape(t)}' depends on axioms:\s*\[([^\]]*)\]", out_ax, flags=re.S)
                    if not m_ax:
                        fail(f"Missing #print axioms output for target {t}")
                    axs = {a.strip() for a in m_ax.group(1).split(",") if a.strip()}
                    bad = axs - allowed_axioms
                    if bad:
                        fail(f"Disallowed axioms {bad} on target {t}")
                    axiom_union |= axs
                    checked_targets += 1
            finally:
                if probe_lean.exists():
                    probe_lean.unlink()
        if checked_targets != expected_total_targets:
            fail(f"Expected {expected_total_targets} audited receipt targets, got {checked_targets}")
        axiom_audit = {
            "status": "PASS",
            "targets_checked": checked_targets,
            "axiom_free_count": axiom_free_count,
            "axiom_union": sorted(axiom_union),
            "pp_full_names": True,
        }
        print(f"  [axiom-audit] PASS: {checked_targets} targets checked ({axiom_free_count} axiom-free); union={sorted(axiom_union)}", flush=True)

    if args.json_out and not args.dry_run:
        lean_ver = subprocess.run([lean_exe, "--version"], capture_output=True, text=True).stdout.strip()
        exp_summary = None
        if args.external_check:
            with_rcpt = [e for e in rec_external if e["receipt_export_sha256"] is not None]
            exp_summary = {
                "total_exports_checked": len(rec_external),
                "compared_against_receipt": len(with_rcpt),
                "exact_bytes_matches": sum(1 for e in with_rcpt if e["export_bytes_match"]),
                "exact_sha256_matches": sum(1 for e in with_rcpt if e["export_sha256_match"]),
                "drifted_modules": [e["module"] for e in with_rcpt if not e["export_sha256_match"]],
            }
        receipt = {
            "status": "ALL_CHECKS_PASSED",
            "runner_sha256": sha256_file(Path(__file__).resolve()),
            "baseline_only": bool(args.baseline_only),
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python": sys.version.split()[0],
            "lean_version": lean_ver,
            "external_check": bool(args.external_check),
            "wall_sec": round(time.time() - t_start, 3),
            "modules_checked": len(rec_modules),
            "modules": rec_modules,
            "axiom_audit": axiom_audit,
            "export_compare_summary": exp_summary,
            "external_exports": rec_external,
        }
        Path(args.json_out).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote JSON replay receipt to {args.json_out}", flush=True)
    print("REPRODUCTION_PLAN_COMPLETE" if args.dry_run else "ALL_CHECKS_PASSED", flush=True)


if __name__ == "__main__":
    main()
