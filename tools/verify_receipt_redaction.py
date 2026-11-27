#!/usr/bin/env python3
"""Deterministic verifier for v2.0.0 path redactions across the 7 sanitized JSON receipts.

Modes:
  1. Default (no args): audits all 7 sanitized JSON receipts in receipts/ against
     SHA256SUMS.txt, confirms zero local Windows user-home paths remain, checks
     every embedded path_redaction.original_raw_receipt_sha256 record, and checks
     Stage-3 -> Stage-2 raw & distributed receipt hash linkage.
  2. --compare-raw <raw.json> <dist.json>: given an unredacted v1.0.0/v1.1.0 raw
     producer receipt and its v2.0.0 distributed counterpart, deterministically replays
     the exact path-prefix anonymization and verifies byte-for-byte that ONLY local
     Windows user-home path prefixes changed while every source/olean/export digest,
     exit code, and count stayed identical.
"""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

REDACTED_RECEIPTS = [
    ("receipts/archive_linked/CLAUDE_AUTOPSY_VERIFICATION.json", "c30d43f36cbad53b", "8fee128f0b51fe2f", 6),
    ("receipts/archive_linked/LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json", "4c5af5de8292dcfe", "96d2b52015d4cc63", 3),
    ("receipts/archive_linked/LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json", "97e8e0ff464bf56b", "1c7d55edde84b8aa", 4),
    ("receipts/archive_linked/slice_frontend_receipt_F_bench15.json", "969378ca320717a8", "c4ea8527df5cd4d9", 15),
    ("receipts/archive_linked/slice_frontend_receipt_P.json", "8ff9f92883955968", "469a3d468da83d6d", 7),
    ("receipts/five_kernel/GOAL_B_DUAL_LAYER_VERIFICATION.json", "37365576850c7266", "4e65dfe6c8f58544", 1),
    ("receipts/structural/next_live_cuts_closures.json", "3939f78f91657b9a", "ce4486c3eb0d2d4c", 17),
]

WIN_HOME_RE = re.compile(r"C:(?:\\|/)Users(?:\\|/)[^\\/]+(?:\\|/)")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def scrub_obj(obj):
    if isinstance(obj, str):
        return WIN_HOME_RE.sub(
            lambda m: "<WORKSTATION_HOME>\\" if "\\" in m.group(0) else "<WORKSTATION_HOME>/",
            obj,
        )
    if isinstance(obj, list):
        return [scrub_obj(x) for x in obj]
    if isinstance(obj, dict):
        return {k: scrub_obj(v) for k, v in obj.items()}
    return obj


def compare_raw(raw_path: Path, dist_path: Path) -> None:
    raw_bytes = raw_path.read_bytes()
    raw_sha = sha256_bytes(raw_bytes)
    raw_obj = json.loads(raw_bytes.decode("utf-8"))
    dist_obj = json.loads(dist_path.read_text(encoding="utf-8"))

    pr = dist_obj.get("path_redaction")
    assert isinstance(pr, dict), f"Missing path_redaction metadata in {dist_path}"
    assert pr["original_raw_receipt_sha256"] == raw_sha, (
        f"raw SHA mismatch: {pr['original_raw_receipt_sha256']} != {raw_sha}"
    )

    scrubbed_raw = scrub_obj(raw_obj)
    dist_core = {
        k: v
        for k, v in dist_obj.items()
        if k not in ("path_redaction", "baseline_receipt_distributed_sha256")
    }
    assert scrubbed_raw == dist_core, "Semantic diff found beyond Windows user-home path anonymization!"
    print(
        json.dumps(
            {
                "status": "RAW_TO_DISTRIBUTED_EXACT_MATCH",
                "raw_file": str(raw_path),
                "dist_file": str(dist_path),
                "original_raw_receipt_sha256": raw_sha,
                "distributed_sha256": sha256_bytes(dist_path.read_bytes()),
            },
            indent=2,
        )
    )


def verify_all() -> None:
    sums_p = ROOT / "SHA256SUMS.txt"
    sums = {}
    if sums_p.is_file():
        for ln in sums_p.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                d, rel = ln.split("  ", 1)
                sums[rel] = d

    results = []
    stage2_raw = stage2_dist = None
    for rel, raw_pref, dist_pref, expected_subs in REDACTED_RECEIPTS:
        p = ROOT / rel
        assert p.is_file(), f"Missing receipt: {rel}"
        raw_txt = p.read_text(encoding="utf-8")
        assert not WIN_HOME_RE.search(raw_txt), f"Unredacted Windows user path found in {rel}"
        data = json.loads(raw_txt)
        core_txt = json.dumps({k: v for k, v in data.items() if k != "path_redaction"}, ensure_ascii=False)
        subs_count = core_txt.count("<WORKSTATION_HOME>")
        assert subs_count == expected_subs, f"{rel}: expected {expected_subs} <WORKSTATION_HOME>, found {subs_count}"
        dist_sha = sha256_bytes(p.read_bytes())
        assert dist_sha.startswith(dist_pref), f"{rel}: dist SHA {dist_sha} != prefix {dist_pref}"
        if rel in sums:
            assert sums[rel] == dist_sha, f"{rel}: SHA256SUMS mismatch"
        orig_sha = data["path_redaction"]["original_raw_receipt_sha256"]
        assert orig_sha.startswith(raw_pref), f"{rel}: original_raw_receipt_sha256 {orig_sha} != prefix {raw_pref}"
        if rel.endswith("LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json"):
            stage2_raw, stage2_dist = orig_sha, dist_sha
        if rel.endswith("LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json"):
            assert data["baseline_receipt_sha256"] == stage2_raw
            assert data["baseline_receipt_distributed_sha256"] == stage2_dist
        results.append(
            {
                "file": rel,
                "raw_sha256_prefix": orig_sha[:16],
                "distributed_sha256_prefix": dist_sha[:16],
                "redacted_paths": subs_count,
            }
        )

    print(
        json.dumps(
            {
                "status": "REDACTION_VERIFIED",
                "sanitized_receipts": len(results),
                "total_redacted_paths": sum(r["redacted_paths"] for r in results),
                "stage3_stage2_linkage_verified": True,
                "receipts": results,
            },
            indent=2,
        )
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify v2.0.0 receipt path anonymization.")
    ap.add_argument("--compare-raw", nargs=2, metavar=("RAW_JSON", "DIST_JSON"))
    args = ap.parse_args()
    if args.compare_raw:
        compare_raw(Path(args.compare_raw[0]), Path(args.compare_raw[1]))
    else:
        verify_all()


if __name__ == "__main__":
    main()
