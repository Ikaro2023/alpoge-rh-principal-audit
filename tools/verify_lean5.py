#!/usr/bin/env python3
"""Relocatable five-checker verification harness for standalone Lean 4.33.1 modules.

Executes five verification runs spanning three independent checking lineages:
  1. lean        (Lean 4.33.1 official C++ kernel / Lean elaborator)
  2. leanchecker (Lean 4.33.1 standalone environment replay, same C++ kernel family)
  [step 3: lean4export 3.1.0 kernel term export]
  4. con-leche --verified (Lean 4 external export checker)
  5. con-ron --verified   (Rust port of the con-leche lineage)
  6. nanoda_bin           (independent Rust kernel with strict 3-axiom permit list)

All binary and package paths are configurable via CLI flags or environment variables
(LEAN_BIN, CHECKER_BIN, LEAN4EXPORT_BIN, LAKE_PACKAGES_DIR); no host-specific paths
are hard-coded.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path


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


def collect_pkg_libs(packages_dir: str | None) -> list[Path]:
    if not packages_dir:
        return []
    pdir = Path(packages_dir).resolve()
    if not pdir.is_dir():
        return []
    return [
        (d / ".lake" / "build" / "lib" / "lean").resolve()
        for d in sorted(pdir.iterdir())
        if d.is_dir() and (d / ".lake" / "build" / "lib" / "lean").exists()
    ]


def run_step(cmd, cwd: Path, env: dict, stdout_file: Path | None = None):
    t0 = time.time()
    if stdout_file is not None:
        with stdout_file.open("wb") as fout:
            res = subprocess.run(
                [str(c) for c in cmd], cwd=str(cwd), env=env, stdout=fout, stderr=subprocess.PIPE
            )
        out_s = f"<written to {stdout_file.name}>"
    else:
        res = subprocess.run(
            [str(c) for c in cmd],
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        out_s = res.stdout
    err_s = res.stderr.decode("utf-8", errors="replace") if isinstance(res.stderr, bytes) else res.stderr
    return {"exit": res.returncode, "sec": round(time.time() - t0, 3), "stdout": out_s, "stderr": err_s}


def main():
    ap = argparse.ArgumentParser(description="Relocatable 5-checker Lean 4.33.1 verification harness")
    ap.add_argument("work_dir", help="Module root directory containing <ModuleName>.lean")
    ap.add_argument("module", help="Lean module name (dotted form for nested modules, e.g. AlpogeHumanCore.RHAndSharpPrimes)")
    ap.add_argument("targets", nargs="+", help="Fully-qualified declaration names to export and verify")
    ap.add_argument("--extra-path", default="", help="Extra LEAN_PATH entries separated by os.pathsep (or ';')")
    ap.add_argument("--lean-bin", default=os.environ.get("LEAN_BIN"), help="Directory containing lean & leanchecker")
    ap.add_argument("--checker-bin", default=os.environ.get("CHECKER_BIN"), help="Directory containing con-leche, con-ron, nanoda_bin")
    ap.add_argument("--lean4export", default=os.environ.get("LEAN4EXPORT_BIN"), help="Path to lean4export binary (or directory)")
    ap.add_argument("--packages-dir", default=os.environ.get("LAKE_PACKAGES_DIR"), help="Lake .lake/packages directory (for Mathlib .olean libs)")
    ap.add_argument("--skip-external", action="store_true", help="Run lean + leanchecker only")
    args = ap.parse_args()

    work_dir = Path(args.work_dir).resolve()
    mod = args.module
    targets = args.targets

    raw_extra = [p for chunk in args.extra_path.split(";") for p in chunk.split(os.pathsep) if p]
    extra_roots = [Path(p).resolve() for p in raw_extra]
    pkg_libs = collect_pkg_libs(args.packages_dir)

    lean_exe = resolve_bin("lean", args.lean_bin)
    leanchecker_exe = resolve_bin("leanchecker", args.lean_bin)

    env = dict(os.environ)
    if args.lean_bin:
        env["LEAN_SYSROOT"] = str(Path(args.lean_bin).resolve().parent)
        env["PATH"] = str(Path(args.lean_bin).resolve()) + os.pathsep + env.get("PATH", "")

    existing_lp = [p for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    lp_entries = [str(work_dir)] + [str(p) for p in extra_roots] + [str(p) for p in pkg_libs] + existing_lp
    env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(lp_entries))

    rel_mod_path = Path(*mod.split("."))
    src = work_dir / f"{rel_mod_path}.lean"
    out = work_dir / f"{rel_mod_path}.olean"
    out.parent.mkdir(parents=True, exist_ok=True)
    receipt = {"module": mod, "targets": targets}

    r1 = run_step([lean_exe, f"--root={work_dir}", "-o", out, src], work_dir, env)
    print(f"[{mod}] lean: exit={r1['exit']} ({r1['sec']}s)", flush=True)
    receipt["lean"] = r1
    if r1["exit"] != 0:
        (work_dir / f"{mod}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        sys.exit(1)

    r2 = run_step([leanchecker_exe, mod], work_dir, env)
    print(f"[{mod}] leanchecker: exit={r2['exit']} ({r2['sec']}s)", flush=True)
    receipt["leanchecker"] = r2
    if r2["exit"] != 0:
        (work_dir / f"{mod}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        sys.exit(1)

    all_ok = False
    if not args.skip_external:
        all_ok = True
        if args.lean4export and Path(args.lean4export).is_file():
            l4e_exe = str(Path(args.lean4export).resolve())
        else:
            l4e_exe = resolve_bin("lean4export", args.lean4export or args.lean_bin)
        exp_file = work_dir / f"{mod}.export"
        r3 = run_step([l4e_exe, mod, "--"] + targets, work_dir, env, stdout_file=exp_file)
        print(f"[{mod}] lean4export: exit={r3['exit']} ({r3['sec']}s) size={exp_file.stat().st_size:,} B", flush=True)
        receipt["export"] = {**r3, "bytes": exp_file.stat().st_size, "sha256": sha256_file(exp_file)}
        if r3["exit"] != 0:
            (work_dir / f"{mod}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
            sys.exit(1)

        env_chk = dict(os.environ)
        if args.checker_bin:
            env_chk["PATH"] = str(Path(args.checker_bin).resolve()) + os.pathsep + env_chk.get("PATH", "")

        nanoda_cfg = work_dir / f"nanoda_{mod}.json"
        nanoda_cfg.write_text(
            json.dumps(
                {
                    "export_file_path": str(exp_file),
                    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                    "pp_to_stdout": False,
                },
                indent=2,
            ),
            encoding="utf-8",
        )

        con_leche = resolve_bin("con-leche", args.checker_bin)
        con_ron = resolve_bin("con-ron", args.checker_bin)
        nanoda = resolve_bin("nanoda_bin", args.checker_bin)

        for name, cmd in [
            ("con_leche_verified", [con_leche, "--verified", exp_file]),
            ("con_ron_verified", [con_ron, "--verified", exp_file]),
            ("nanoda_bin", [nanoda, nanoda_cfg]),
        ]:
            rk = run_step(cmd, work_dir, env_chk)
            print(f"[{mod}] {name}: exit={rk['exit']} ({rk['sec']}s)", flush=True)
            receipt[name] = rk
            if rk["exit"] != 0:
                all_ok = False

    receipt["source_lines"] = len(src.read_text(encoding="utf-8").splitlines())
    receipt["source_sha256"] = sha256_file(src)
    receipt["olean_sha256"] = sha256_file(out)
    if args.skip_external:
        receipt["all_five_passed"] = False
        receipt["local_two_passed"] = (r1["exit"] == 0 and r2["exit"] == 0)
    else:
        receipt["all_five_passed"] = (
            r1["exit"] == 0
            and r2["exit"] == 0
            and receipt.get("export", {}).get("exit") == 0
            and receipt.get("con_leche_verified", {}).get("exit") == 0
            and receipt.get("con_ron_verified", {}).get("exit") == 0
            and receipt.get("nanoda_bin", {}).get("exit") == 0
        )
    out_json = work_dir / f"{mod}_VERIFICATION.json"
    out_json.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[{mod}] Wrote {out_json.name} (ALL_5_PASSED={receipt['all_five_passed']})", flush=True)
    if not args.skip_external and not receipt["all_five_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
