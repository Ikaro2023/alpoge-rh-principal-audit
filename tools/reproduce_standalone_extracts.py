#!/usr/bin/env python3
"""Relocatable reproduction runner for the 89 verbatim extracted upstream archive modules
(4 flagship libraries from leanprover-community/riemann-hypothesis@79c751e0) compiled
standalone against pure pinned Mathlib 0df444a3 with zero external archive imports.

No upstream 79c751e0 source files are redistributed in this release (respecting upstream's
verification-only notice). Supply `--upstream-src /path/to/riemann-hypothesis/src` at commit
`79c751e0b0a5ea3bbfc20198c852fa85f28661e6` to verify all 89 source SHA-256 digests and zero
external archive imports, compile all 89 modules in topological order, and run `leanchecker`
on all 23 recorded leaf/flagship modules (or `--dry-run` / `--verify-manifest` to validate
the archived receipt schema without external downloads).
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

LEAN_FLAGS = [
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-DmaxSynthPendingDepth=3",
    "-Dpp.unicode.fun=true",
    "-DmaxHeartbeats=4000000",
    "--tstack=400000",
]


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def resolve_bin(name: str, bin_dir: str | None) -> str:
    if bin_dir:
        bd = Path(bin_dir).resolve()
        for c in (bd / name, bd / f"{name}.exe"):
            if c.is_file():
                return str(c.resolve())
    found = shutil.which(name) or shutil.which(f"{name}.exe")
    if found:
        return str(Path(found).resolve())
    raise FileNotFoundError(f"Executable '{name}' not found (dir={bin_dir!r})")


def check_imports(mod_map: dict[str, Path]) -> dict[str, list[str]]:
    ext = {}
    for m, p in sorted(mod_map.items()):
        for line in p.read_text(encoding="utf-8", errors="ignore").splitlines():
            mt = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
            if mt:
                imp = mt.group(1)
                if imp not in mod_map and imp != "Mathlib" and not imp.startswith(("Mathlib.", "Init", "Std")):
                    ext.setdefault(m, []).append(imp)
    return ext


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Reproduce standalone pure-Mathlib builds of 89 verbatim 79c751e0 modules")
    ap.add_argument("--receipt", type=Path, default=repo_root / "receipts/v2_2_upgrades/STANDALONE_EXTRACT_BUILD_RECEIPT.json")
    ap.add_argument("--upstream-src", type=Path, default=None, help="Path to leanprover-community/riemann-hypothesis@79c751e0 src/ directory")
    ap.add_argument("--packages-dir", type=Path, default=repo_root / ".lake/packages")
    ap.add_argument("--lean-bin", default=os.environ.get("LEAN_BIN"))
    ap.add_argument("--work-dir", type=Path, default=None, help="Scratch directory for compiled .oleans")
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--dry-run", "--verify-manifest", dest="dry_run", action="store_true", help="Print build plan and verify receipt manifest without compiling")
    args = ap.parse_args()

    receipt_path = args.receipt.resolve()
    rcpt = json.loads(receipt_path.read_text(encoding="utf-8"))
    pkgs = rcpt["packages"]
    total_mods = sum(len(pkgs[k]["modules"]) for k in pkgs)
    total_lc = sum(len(pkgs[k]["leanchecker_modules"]) for k in pkgs)
    assert total_mods == 89, f"Expected 89 modules in receipt, got {total_mods}"
    assert total_lc == 23, f"Expected 23 leanchecker modules in receipt, got {total_lc}"

    if args.dry_run:
        print(f"DRY_RUN_MANIFEST_OK: {len(pkgs)} packages, {total_mods} verbatim 79c751e0 modules, {total_lc} leanchecker leaves")
        for pname, pdata in pkgs.items():
            print(f"  [{pname}] modules={len(pdata['modules'])}, leanchecker={len(pdata['leanchecker_modules'])}")
        return

    if args.upstream_src is None or not args.upstream_src.is_dir():
        raise SystemExit("ERROR: --upstream-src <path/to/riemann-hypothesis@79c751e0/src> is required outside --dry-run")
    if args.work_dir is None:
        raise SystemExit("ERROR: --work-dir <scratch_dir> is required outside --dry-run")

    upstream_src = args.upstream_src.resolve()
    packages_dir = args.packages_dir.resolve()
    work_dir = args.work_dir.resolve()
    json_out = args.json_out.resolve() if args.json_out is not None else None

    src_out = work_dir / "src"
    ol_out = work_dir / "ol"
    src_out.mkdir(parents=True, exist_ok=True)
    ol_out.mkdir(parents=True, exist_ok=True)

    lean_exe = resolve_bin("lean", args.lean_bin)
    lc_exe = resolve_bin("leanchecker", args.lean_bin)
    pkg_libs = [
        (d / ".lake/build/lib/lean").resolve()
        for d in sorted(packages_dir.iterdir())
        if (d / ".lake/build/lib/lean").is_dir()
    ]
    env = dict(os.environ)
    if args.lean_bin:
        env["LEAN_SYSROOT"] = str(Path(args.lean_bin).resolve().parent)
        env["PATH"] = str(Path(args.lean_bin).resolve()) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join([str(ol_out)] + [str(p) for p in pkg_libs])

    out_summary = {}
    for pname, pdata in pkgs.items():
        mod_map = {}
        t0 = time.time()
        for mrec in pdata["modules"]:
            mod = mrec["module"]
            rel = Path(*mod.split(".")).with_suffix(".lean")
            up_file = upstream_src / rel
            if not up_file.is_file():
                raise SystemExit(f"ERROR: Missing upstream file {up_file}")
            raw = up_file.read_bytes()
            lf_sha = sha256_bytes(raw.replace(b"\r\n", b"\n"))
            if lf_sha != mrec["source_lf_sha256"]:
                raise SystemExit(f"ERROR: Source SHA-256 mismatch for {mod}: got {lf_sha}, expected {mrec['source_lf_sha256']}")
            dst = src_out / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(raw)
            mod_map[mod] = dst
        ext_imps = check_imports(mod_map)
        if ext_imps:
            raise SystemExit(f"ERROR: Unexpected external non-Mathlib imports in {pname}: {ext_imps}")

        built = []
        for mrec in pdata["modules"]:
            mod = mrec["module"]
            ol_p = ol_out / Path(*mod.split(".")).with_suffix(".olean")
            ol_p.parent.mkdir(parents=True, exist_ok=True)
            r = subprocess.run([lean_exe, *LEAN_FLAGS, f"--root={src_out}", "-o", str(ol_p), str(mod_map[mod])], cwd=str(work_dir), env=env)
            if r.returncode != 0:
                raise SystemExit(f"ERROR: lean failed on {mod} (exit {r.returncode})")
            ol_sha = sha256_bytes(ol_p.read_bytes())
            built.append({
                "module": mod,
                "olean_sha256": ol_sha,
                "olean_sha256_matches_receipt": ol_sha == mrec.get("olean_sha256"),
            })

        for mod in pdata["leanchecker_modules"]:
            r2 = subprocess.run([lc_exe, mod], cwd=str(work_dir), env=env)
            if r2.returncode != 0:
                raise SystemExit(f"ERROR: leanchecker failed on {mod} (exit {r2.returncode})")

        out_summary[pname] = {
            "compiled_ok": len(built),
            "olean_sha256_matches": sum(1 for b in built if b["olean_sha256_matches_receipt"]),
            "leanchecker_ok": len(pdata["leanchecker_modules"]),
            "external_non_mathlib_imports": {},
            "elapsed_sec": round(time.time() - t0, 2),
        }
        print(f"[{pname}] PASS: {len(built)} compiled, {len(pdata['leanchecker_modules'])} leanchecker", flush=True)

    if json_out:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(json.dumps({"status": "ALL_89_PASS", "packages": out_summary}, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("ALL_89_STANDALONE_EXTRACTS_PASS")


if __name__ == "__main__":
    main()
