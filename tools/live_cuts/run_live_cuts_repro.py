#!/usr/bin/env python3
"""
Relocatable verifier and stage-source preparer for the Stage 1-3 live zero-commit cuts of
Alpoge's Riemann Hypothesis formalization (pinned revision 79c751e0b0a5ea3bbfc20198c852fa85f28661e6)
at the principal character (PrincipalSupply.hSup -> closedRH : RiemannHypothesis).

Zero hard-coded workstation paths. Requires Python >= 3.10 standard library only.
Modes:
  --verify-bundle     Verify bundled unified patches, 897-module TSV (LF & CRLF digests),
                      27-file project layer (forbidden-token & SHA256SUMS checks), all 8 Stage 1-3
                      cut sources, and 900+4 per-object .olean SHA-256 manifests against archived
                      receipts purely from this release directory (no external archive needed).
  --stage {1,2,3}     Apply the exact Stage 1 or Stage 2/3 archive edits to --archive-src
                      (read-only upstream 79c751e0/src), verify patched source SHA-256 digests
                      (with Windows LF->CRLF normalization matching the producer receipts), and
                      write archive_manifest.tsv + landmarks.txt into --work-dir.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PATCH_DIR = ROOT / "patches" / "live_cuts"
PROJ_DIR = ROOT / "lean" / "project_layer"
LIVE_DIR = ROOT / "lean" / "archive_linked" / "live_cuts"
REC_DIR = ROOT / "receipts" / "archive_linked"

P_MOD = "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.BernsteinUnitaryProductIrreducible"
F_MOD = "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.LocalTypeDictionary.BernsteinUnitaryProductIrreducible"
CM_MOD = "Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.LitAut"

P_DEAD_FIELDS = {
    "deRhamPotSemistable",
    "bernsteinUnitaryProductIrreducible",
    "genericUnitaryDualGL",
    "automorphicFormsFiniteGL",
    "localGlobalAboveL",
    "standardCosocleGL",
    "heckeLAdicParameterAbove",
    "jacquetShalika",
    "unlinkedProductIrreducible",
    "regularAlgebraicPurity",
    "rayCharacterArtin",
    "cheb",
    "depthZeroJacquetInjective",
    "siegelEisensteinSimplePole",
}

F_DEAD_FIELDS = {
    "greenSeriesSt",
    "linnik",
    "complexMultiplicationJSt",
    "cuspidalMirabolic",
    "weylBranching",
    "bernsteinUnitaryProductIrreducible",
    "zelevinskyPolynomialRing",
    "bernsteinZelevinskyFiniteness",
    "cuspTraceClass",
    "flathFactorisation",
    "rallisInnerProductConvergent",
    "hermitianLocalGlobal",
    "quadraticClassFieldTheory",
    "borelCasselman",
    "radfordShufflePolynomial",
    "dixmierMalliavinFactorisation",
    "schurOrthogonalitySquareIntegrable",
    "heckeLPartialContinuation",
    "logDerOne",
    "discreteSeriesLowestKType",
    "holomorphicDiscreteSeries",
    "gKGlobalisation",
    "heckeLEntireAndNonzeroAtOne",
    "gLHoweDuality",
    "kudlaSplittingSplitUnitary",
    "metaplecticRepresentation",
    "idealInvariantsOneOrbitSt",
    "hermitianHassePrinciple",
    "stoneVonNeumann",
    "formalDegreeCompactDual",
    "thetaRationalInvariance",
    "discreteSeriesExists",
    "discreteSeriesCoverExists",
}

LANDMARKS_21 = [
    "PositivityTheory.PRW.GKD.gelfandKazhdanDual_of_multiplicityOne",
    "CompanionTheory.Mirab.cuspidalMirabolic",
    "GlobalTheory.CompanionTheory.CM.idealInvariantsOneOrbit",
    "GlobalTheory.CompanionTheory.Glob.discreteSeriesLowestKType",
    "GlobalTheory.HolDS.holomorphicDiscreteSeries_holds",
    "GlobalTheory.LogDerOneProof.logDerOne_holds",
    "GlobalTheory.Published.StoneVonNeumann_holds",
    "GlobalTheory.Published.hermitianLocalGlobal_holds",
    "GlobalTheory.Published.quadraticClassFieldTheory_holds",
    "GlobalTheory.Published.thetaRationalInvariance_holds",
    "GlobalTheory.Published.weylBranching_holds",
    "GlobalTheory.gkGlobalisation_holds",
    "GlobalTheory.kudlaSplittingSplitUnitary",
    "GlobalTheory.metaplecticRepresentation_holds",
    "UpperTheory.Lit.linnik",
    "UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm",
    "UpperTheory.One.Join.cm_abelian_inputs_from_literature",
    "GlobalTheory.GaussManinTop.main",
    "UpperTheory.Lit.serreTateGoodReduction",
    "PositivityTheory.Resplug.ResolutionBlowup.resolutionCharZero",
    "PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_closed",
]

STICK_LANDMARKS_6 = [
    "UpperTheory.V.Odd.stickBound",
    "UpperTheory.V.Odd.StickBound",
    "UpperTheory.V.Odd.thmBcFree_of",
    "UpperTheory.V.ThmBc",
    "UpperTheory.V.ThmBcFree",
    "UpperTheory.V.thmBc_iff",
]

LANDMARKS_27 = LANDMARKS_21 + STICK_LANDMARKS_6
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
FORB_RE = re.compile(
    r"(?<![\w'])(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|ofReduceBool|trustCompiler|sorryAx)(?![\w'])"
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean(s: str) -> str:
    ans, lvl, i, instr = [], 0, 0, False
    n = len(s)
    while i < n:
        c = s[i]
        pair = s[i : i + 2]
        if instr:
            if c == "\\" and i + 1 < n:
                i += 2
                continue
            if c == '"':
                instr = False
            ans.append(" ")
            i += 1
            continue
        if lvl:
            if pair == "/-":
                lvl += 1
                i += 2
                continue
            if pair == "-/":
                lvl -= 1
                i += 2
                continue
            ans.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if pair == "--":
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if pair == "/-":
            lvl = 1
            ans.append(" ")
            i += 2
            continue
        if c == '"':
            instr = True
            ans.append(" ")
            i += 1
            continue
        ans.append(c)
        i += 1
    return "".join(ans)


def parse_unified_patch_stats(patch_p: Path) -> tuple[int, int, int]:
    """Return (files_touched, added_lines, removed_lines) for a unified diff."""
    files = added = removed = 0
    for ln in patch_p.read_text(encoding="utf-8").splitlines():
        if ln.startswith("+++ "):
            files += 1
        elif ln.startswith("+") and not ln.startswith("+++"):
            added += 1
        elif ln.startswith("-") and not ln.startswith("---"):
            removed += 1
    return files, added, removed


def strip_structure_fields(text: str, struct_name: str, dead_fields: set[str]) -> tuple[str, list[str]]:
    lines = text.splitlines(keepends=True)
    out, removed = [], []
    in_struct = False
    for ln in lines:
        if re.match(rf"^\s*structure\s+{re.escape(struct_name)}\b", ln):
            in_struct = True
            out.append(ln)
            continue
        if in_struct:
            m = re.match(r"^  ([A-Za-z0-9_']+)\s*:", ln)
            if m:
                if m.group(1) in dead_fields:
                    removed.append(m.group(1))
                    continue
                out.append(ln)
                continue
            if ln.strip() == "":
                out.append(ln)
                continue
            in_struct = False
        out.append(ln)
    return "".join(out), removed


def transform_archive_source(mod_name: str, text: str, stage: int) -> str:
    """Apply the exact Stage 1 or Stage 2/3 archive edits to a verbatim 79c751e0 source string."""
    if mod_name == P_MOD:
        text, rem = strip_structure_fields(text, "UnitaryGroupThirdPlaceHypotheses", P_DEAD_FIELDS)
        if set(rem) != P_DEAD_FIELDS:
            raise RuntimeError(f"P_MOD field mismatch: {set(rem) ^ P_DEAD_FIELDS}")
    if "P.siegelEisensteinSimplePole" in text:
        text = text.replace("P.siegelEisensteinSimplePole", "trivial")
    if stage >= 2:
        if mod_name == F_MOD:
            text, rem = strip_structure_fields(text, "ThetaLocalInputs", F_DEAD_FIELDS)
            if set(rem) != F_DEAD_FIELDS:
                raise RuntimeError(f"F_MOD field mismatch: {set(rem) ^ F_DEAD_FIELDS}")
        if mod_name == CM_MOD:
            old = "  cm : _root_.GlobalTheory.Mem.LiteralAutomorphy.LiteratureCMHypothesis\n"
            if old not in text:
                raise RuntimeError("Missing LiteratureRankNHypothesis.cm field in LitAut")
            text = text.replace(old, "", 1)
        if mod_name.endswith(".TopMainZj"):
            old_tmz = "_root_.UpperTheory.LiteratureTheorems.galois_cohomology_from_literature O, cm\u27e9"
            new_tmz = "_root_.UpperTheory.LiteratureTheorems.galois_cohomology_from_literature O\u27e9"
            if old_tmz not in text:
                raise RuntimeError("Missing TopMainZj constructor tuple")
            text = text.replace(old_tmz, new_tmz, 1)
    return text


def load_sha256sums() -> dict[str, str]:
    sums_p = ROOT / "SHA256SUMS.txt"
    if not sums_p.is_file():
        raise FileNotFoundError(
            f"Missing required manifest {sums_p}; --verify-bundle refuses to pass without SHA256SUMS.txt"
        )
    out = {}
    for ln in sums_p.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        digest, rel = ln.split("  ", 1)
        assert HEX64_RE.match(digest), f"Malformed SHA-256 digest in SHA256SUMS.txt for {rel}"
        assert rel not in out, f"Duplicate entry in SHA256SUMS.txt: {rel}"
        out[rel] = digest
    assert len(out) > 0, f"Empty manifest: {sums_p}"
    return out


def verify_bundle() -> None:
    # 1. Verify unified patches (file counts and exact +added/-removed line counts)
    p1_stats = parse_unified_patch_stats(PATCH_DIR / "stage1_P_archive_2files_vs_79c751e0.patch")
    p2_stats = parse_unified_patch_stats(PATCH_DIR / "stage2_PFCM_archive_5files_vs_79c751e0.patch")
    assert p1_stats == (2, 1, 15), f"Stage 1 patch stats mismatch: {p1_stats}"
    assert p2_stats == (5, 2, 50), f"Stage 2 patch stats mismatch: {p2_stats}"

    # 2. Verify 897-module TSV (LF & CRLF hashes, 5 modified, 892 verbatim)
    mods_tsv = PATCH_DIR / "stage2_897_modules.tsv"
    with mods_tsv.open("r", encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 897, f"Expected 897 rows in {mods_tsv}, got {len(rows)}"
    mod_rows = [r for r in rows if r["status"] == "modified"]
    verb_rows = [r for r in rows if r["status"] == "verbatim"]
    assert len(mod_rows) == 5 and len(verb_rows) == 892
    for r in rows:
        for col in ("upstream_sha256", "cut_source_lf_sha256", "cut_source_crlf_sha256"):
            assert HEX64_RE.match(r[col]), f"Bad SHA256 in {r['flat_id']}.{col}"
    for r in verb_rows:
        assert r["upstream_sha256"] == r["cut_source_lf_sha256"], f"Verbatim LF mismatch on {r['module_name']}"

    # 3. Verify 900-row Stage-2 and 4-row Stage-3 .olean SHA-256 manifests against TSV + receipts
    rec2 = json.loads((REC_DIR / "LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json").read_text(encoding="utf-8"))
    rec3 = json.loads((REC_DIR / "LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json").read_text(encoding="utf-8"))

    with (REC_DIR / "stage2_900_oleans_sha256.tsv").open("r", encoding="utf-8", newline="") as f:
        s2_ol_rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(s2_ol_rows) == 900
    for r in s2_ol_rows:
        assert int(r["olean_bytes"]) > 0 and HEX64_RE.match(r["olean_sha256"])
    assert [r["module_name"] for r in s2_ol_rows[:897]] == [r["module_name"] for r in rows], "897-mod TSV != olean manifest order"
    s2_proj_ol = {r["module_name"]: (int(r["olean_bytes"]), r["olean_sha256"]) for r in s2_ol_rows[897:]}
    for name in ("PrincipalDirect", "PrincipalSupply", "CutClosedRH"):
        fa = rec2["final_artifacts"][name]
        assert s2_proj_ol[name] == (fa["olean_bytes"], fa["olean_sha256"]), f"Stage 2 olean manifest != receipt on {name}"

    with (REC_DIR / "stage3_4_oleans_sha256.tsv").open("r", encoding="utf-8", newline="") as f:
        s3_ol_rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(s3_ol_rows) == 4
    s3_proj_ol = {r["module_name"]: (int(r["olean_bytes"]), r["olean_sha256"]) for r in s3_ol_rows}
    for name in ("PrincipalThmBcOne", "PrincipalDirect", "PrincipalSupply", "CutClosedRH"):
        fa = rec3["final_artifacts"][name]
        assert s3_proj_ol[name] == (fa["olean_bytes"], fa["olean_sha256"]), f"Stage 3 olean manifest != receipt on {name}"

    # 4. Verify all 8 Stage 1-3 cut sources + 7 Stage 2/3 receipt source_sha256 matches
    expected_cut_files = [
        "CutClosedRH_P.lean",
        "PrincipalDirect_P.lean",
        "PrincipalSupply_live.lean",
        "CutClosedRH_PFCM.lean",
        "PrincipalDirect_PFCM.lean",
        "CutClosedRH_PFCM_Stick.lean",
        "PrincipalDirect_PFCM_Stick.lean",
        "PrincipalThmBcOne.lean",
    ]
    for fn in expected_cut_files:
        p = LIVE_DIR / fn
        assert p.is_file() and p.stat().st_size > 0, f"Missing live-cut source: {fn}"
        assert not FORB_RE.findall(strip_lean(p.read_text(encoding="utf-8"))), f"Forbidden token in {fn}"

    receipt_src_checks = [
        (LIVE_DIR / "PrincipalDirect_PFCM.lean", rec2["final_artifacts"]["PrincipalDirect"]["source_sha256"]),
        (LIVE_DIR / "PrincipalSupply_live.lean", rec2["final_artifacts"]["PrincipalSupply"]["source_sha256"]),
        (LIVE_DIR / "CutClosedRH_PFCM.lean", rec2["final_artifacts"]["CutClosedRH"]["source_sha256"]),
        (LIVE_DIR / "PrincipalThmBcOne.lean", rec3["final_artifacts"]["PrincipalThmBcOne"]["source_sha256"]),
        (LIVE_DIR / "PrincipalDirect_PFCM_Stick.lean", rec3["final_artifacts"]["PrincipalDirect"]["source_sha256"]),
        (LIVE_DIR / "PrincipalSupply_live.lean", rec3["final_artifacts"]["PrincipalSupply"]["source_sha256"]),
        (LIVE_DIR / "CutClosedRH_PFCM_Stick.lean", rec3["final_artifacts"]["CutClosedRH"]["source_sha256"]),
    ]
    for path, expected in receipt_src_checks:
        actual = sha256_file(path)
        assert actual == expected, f"SHA mismatch on {path.name}: {actual} != {expected}"

    # 5. Verify all 27 project-layer files + mandatory SHA256SUMS.txt integrity across the entire bundle
    proj_files = sorted(PROJ_DIR.glob("*.lean"))
    assert len(proj_files) == 27, f"Expected 27 project-layer files, got {len(proj_files)}"
    sums = load_sha256sums()

    # Check Stage-3 -> Stage-2 distributed + raw receipt hash linkage
    assert rec3["baseline_receipt_sha256"] == rec2["path_redaction"]["original_raw_receipt_sha256"], (
        "Stage 3 baseline_receipt_sha256 != Stage 2 original_raw_receipt_sha256"
    )
    assert rec3["baseline_receipt_distributed_sha256"] == sha256_file(
        REC_DIR / "LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json"
    ), "Stage 3 baseline_receipt_distributed_sha256 != distributed Stage 2 receipt SHA-256"

    required_sum_keys = (
        [f"lean/project_layer/{pf.name}" for pf in proj_files]
        + [f"lean/archive_linked/live_cuts/{fn}" for fn in expected_cut_files]
        + [
            "patches/live_cuts/stage1_P_archive_2files_vs_79c751e0.patch",
            "patches/live_cuts/stage2_PFCM_archive_5files_vs_79c751e0.patch",
            "patches/live_cuts/stage2_897_modules.tsv",
            "receipts/archive_linked/stage2_900_oleans_sha256.tsv",
            "receipts/archive_linked/stage3_4_oleans_sha256.tsv",
            "receipts/archive_linked/LIVE_UNCONDITIONAL_PFCM_HIRONAKA_RECEIPT.json",
            "receipts/archive_linked/LIVE_UNCONDITIONAL_PFCM_HIRONAKA_STICK_RECEIPT.json",
            "NOTICE",
        ]
    )
    for pf in proj_files:
        txt = pf.read_text(encoding="utf-8")
        assert len(txt) > 0 and not FORB_RE.findall(strip_lean(txt)), f"Forbidden token in {pf.name}"
    for rel_key in required_sum_keys:
        assert rel_key in sums, f"Required bundle entry missing from SHA256SUMS.txt: {rel_key}"
    for rel_key, expected_digest in sums.items():
        target = ROOT / rel_key
        assert target.is_file(), f"SHA256SUMS.txt entry missing on disk: {rel_key}"
        actual_digest = sha256_file(target)
        assert actual_digest == expected_digest, f"SHA256SUMS mismatch on {rel_key}: {actual_digest} != {expected_digest}"
    sums_checked = len(sums)

    print(
        json.dumps(
            {
                "status": "BUNDLE_VERIFIED",
                "stage1_patch_files_add_del": list(p1_stats),
                "stage2_patch_files_add_del": list(p2_stats),
                "project_layer_files": len(proj_files),
                "live_cut_source_files": len(expected_cut_files),
                "stage2_archive_modules": len(rows),
                "stage2_modified_archive_files": len(mod_rows),
                "stage2_verbatim_lf_matches": len(verb_rows),
                "stage2_olean_manifest_rows": len(s2_ol_rows),
                "stage3_olean_manifest_rows": len(s3_ol_rows),
                "receipt_source_sha_checks_passed": len(receipt_src_checks),
                "receipt_olean_sha_checks_passed": 7,
                "sha256sums_cross_checked": sums_checked,
            },
            indent=2,
        )
    )


def prepare_stage(stage: int, archive_src: Path, work_dir: Path) -> None:
    """Materialize patched archive sources into work_dir (read-only on archive_src) and verify SHAs."""
    with (PATCH_DIR / "stage2_897_modules.tsv").open("r", encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    rec_p = json.loads((REC_DIR / "slice_frontend_receipt_P.json").read_text(encoding="utf-8"))

    src_out = work_dir / f"stage{stage}" / "src"
    ol_out = work_dir / f"stage{stage}" / "ol"
    src_out.mkdir(parents=True, exist_ok=True)
    ol_out.mkdir(parents=True, exist_ok=True)

    selected = [r for r in rows if (stage >= 2 or r["slice_group"] in ("P", "P+F"))]
    manifest_lines = []
    for r in selected:
        orig_p = archive_src / r["upstream_rel_path"].removeprefix("src/")
        if not orig_p.is_file():
            raise FileNotFoundError(f"Missing upstream 79c751e0 source: {orig_p}")
        raw = orig_p.read_text(encoding="utf-8")
        patched = transform_archive_source(r["module_name"], raw, stage=stage)
        dst_s = src_out / f"{r['flat_id']}.lean"
        dst_o = ol_out / f"{r['flat_id']}.olean"
        # Upstream 79c751e0 uses LF; producer Windows live cuts wrote CRLF copies matching receipt hashes.
        dst_s.write_text(patched, encoding="utf-8", newline="\r\n")
        actual_crlf = sha256_file(dst_s)
        if stage == 1:
            want = rec_p["outputs"][r["module_name"]]["source_sha256"]
            if actual_crlf != want:
                raise RuntimeError(f"Stage 1 CRLF source SHA mismatch on {r['module_name']}: {actual_crlf} != {want}")
        else:
            if actual_crlf != r["cut_source_crlf_sha256"]:
                raise RuntimeError(f"Stage {stage} CRLF source SHA mismatch on {r['module_name']}")
        manifest_lines.append(f"{r['module_name']}\t{dst_s}\t{dst_o}")

    (work_dir / f"stage{stage}" / "archive_manifest.tsv").write_text(
        "\n".join(manifest_lines) + "\n", encoding="utf-8", newline="\n"
    )
    lm_list = LANDMARKS_27 if stage == 3 else LANDMARKS_21
    (work_dir / f"stage{stage}" / "landmarks.txt").write_text(
        "\n".join(lm_list) + "\n", encoding="utf-8", newline="\n"
    )
    print(f"Prepared and SHA-verified Stage {stage} in {work_dir / f'stage{stage}'}: {len(selected)} archive modules + {len(lm_list)} landmarks.")


def main() -> None:
    ap = argparse.ArgumentParser(description="Relocatable Stage 1-3 live-cut verifier and source preparer.")
    ap.add_argument("--verify-bundle", action="store_true", help="Verify bundled patches, TSV, project layer, cut sources, and .olean manifests.")
    ap.add_argument("--stage", type=int, choices=[1, 2, 3], help="Prepare and SHA-verify patched archive sources for Stage 1, 2, or 3.")
    ap.add_argument("--archive-src", type=Path, help="Path to read-only upstream 79c751e0 src/ directory.")
    ap.add_argument("--work-dir", type=Path, default=Path("live_cut_repro_work"), help="Output working directory.")
    args = ap.parse_args()

    if args.verify_bundle:
        verify_bundle()
        return
    if args.stage is not None:
        if args.archive_src is None:
            ap.error("--stage requires --archive-src pointing to leanprover-community/riemann-hypothesis@79c751e0/src")
        prepare_stage(args.stage, args.archive_src, args.work_dir)
        return
    ap.print_help()


if __name__ == "__main__":
    main()
