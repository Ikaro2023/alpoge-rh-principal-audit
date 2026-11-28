#!/usr/bin/env bash
# Clean-machine Linux verification runner for Paper #2 (v2.2.0).
#
# Modes:
#   Default (24 baseline v2.0.0 modules timed at 49m 55s on Ubuntu 26.04.1 LTS with leanchecker
#   ~54-62 s on 19 of 24 modules and ~15-38 s on the other five; full 31-module v2.2.0 default
#   estimated ~55-80 min, not yet timed to completion on Linux):
#     1. Zero-download bundle & receipt-redaction verification
#        (tools/live_cuts/run_live_cuts_repro.py --verify-bundle,
#         tools/verify_receipt_redaction.py)
#     2. Pinned Lean 4.33.1 + Mathlib 0df444a3 cache fetch (`lake exe cache get && lake build Mathlib`)
#     3. Clean compilation & kernel check (`lean` + `leanchecker`) of all 31 archive-free modules
#        (7 support + 8 core + 6 companion + 7 v2.1/v2.2 upgrades + 3 checker diagnostics) +
#        exhaustive 252-target `#print axioms` audit (`pp.fullNames=true`) -> LINUX_CLEAN_REPLAY_RECEIPT.json
#
#   Full three-kernel external replay (`--auto-external`, requires git + cargo + curl; estimated
#   ~90-140 min for all 31 modules, not yet timed to completion on Linux):
#     Also fetches/builds lean4export@15f6055, installs leanprover/lean4:v4.36.0 (for con-leche /
#     con-ron), builds pinned nanoda_bin (ammkrn/nanoda_lib@0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929),
#     and runs `--external-check` across all 21 primary modules (248 targets) + 3 diagnostics!
#
# Usage:
#   bash tools/run_linux_clean_replay.sh
#   bash tools/run_linux_clean_replay.sh --auto-external
#   bash tools/run_linux_clean_replay.sh --external-check --lean4export /path/to/lean4export --checker-bin /path/to/bin
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

RECEIPT_OUT="${RECEIPT_OUT:-$REPO_ROOT/LINUX_CLEAN_REPLAY_RECEIPT.json}"
BUNDLE_LOG="$REPO_ROOT/linux_verify_bundle.json"
REDACT_LOG="$REPO_ROOT/linux_verify_redaction.json"

AUTO_EXT=0
PASSTHRU=()
for arg in "$@"; do
  if [ "$arg" = "--auto-external" ]; then
    AUTO_EXT=1
  else
    PASSTHRU+=("$arg")
  fi
done

echo "=== [1/4] Bundle integrity & receipt redaction checks (Python only) ==="
python3 -B tools/live_cuts/run_live_cuts_repro.py --verify-bundle | tee "$BUNDLE_LOG"
python3 -B tools/verify_receipt_redaction.py | tee "$REDACT_LOG"

echo "=== [2/4] Ensuring Lean 4.33.1 toolchain via elan ==="
if ! command -v lake >/dev/null 2>&1; then
  if [ -d "$HOME/.elan/bin" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  else
    echo "Installing elan (Lean version manager)..."
    curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.1
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi
elan toolchain install leanprover/lean4:v4.33.1
lean --version
lake --version

echo "=== [3/4] Fetching pinned Mathlib 0df444a3 cache ==="
lake exe cache get
lake build Mathlib

if [ "$AUTO_EXT" = "1" ]; then
  echo "=== [3b/4] Preparing external checkers (lean4export@15f6055, con-leche/con-ron v4.36.0, nanoda_bin) ==="
  EXT_DIR="$REPO_ROOT/.ext_checkers"
  CHK_BIN="$EXT_DIR/bin"
  mkdir -p "$CHK_BIN"

  # lean4export @ commit 15f6055 (built with Lean 4.33.1; revision-stamped cache)
  L4E_REV="15f6055"
  if [ ! -x "$CHK_BIN/lean4export" ] || [ "$(cat "$EXT_DIR/.lean4export_rev" 2>/dev/null || true)" != "$L4E_REV" ]; then
    if [ ! -d "$EXT_DIR/lean4export" ]; then
      git clone https://github.com/leanprover/lean4export.git "$EXT_DIR/lean4export"
    fi
    (
      cd "$EXT_DIR/lean4export"
      git fetch --quiet origin || true
      git checkout "$L4E_REV"
      echo "leanprover/lean4:v4.33.1" > lean-toolchain
      lake build lean4export
      cp .lake/build/bin/lean4export "$CHK_BIN/lean4export"
    )
    printf '%s\n' "$L4E_REV" > "$EXT_DIR/.lean4export_rev"
  fi

  # con-leche & con-ron from Lean v4.36.0 toolchain (compatible with elan 3.x and 4.x;
  # NEVER rely on `elan run ... which lean`, which returns the proxy shim ~/.elan/bin/lean
  # on Linux; probe real toolchain directories and require both con-leche and con-ron)
  CON_REV="leanprover/lean4:v4.36.0"
  if [ ! -x "$CHK_BIN/con-leche" ] || [ ! -x "$CHK_BIN/con-ron" ] || [ "$(cat "$EXT_DIR/.con_rev" 2>/dev/null || true)" != "$CON_REV" ]; then
    elan toolchain install "$CON_REV"
    V36_BIN=""
    V36_WHICH="$(ELAN_TOOLCHAIN="$CON_REV" elan which lean 2>/dev/null || true)"
    V36_WHICH_DIR=""
    if [ -n "$V36_WHICH" ]; then
      V36_WHICH_DIR="$(dirname "$V36_WHICH")"
    fi
    V36_PREFIX="$(elan run "$CON_REV" lean --print-prefix 2>/dev/null || true)"
    for cand in \
      "$V36_WHICH_DIR" \
      "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin" \
      "${V36_PREFIX:+$V36_PREFIX/bin}"; do
      if [ -n "$cand" ] && [ -x "$cand/con-leche" ] && [ -x "$cand/con-ron" ]; then
        V36_BIN="$cand"
        break
      fi
    done
    if [ -z "$V36_BIN" ]; then
      echo "ERROR: Could not locate con-leche and con-ron in $CON_REV toolchain" >&2
      exit 1
    fi
    for tool in con-leche con-ron; do
      cp "$V36_BIN/$tool" "$CHK_BIN/$tool"
    done
    printf '%s\n' "$CON_REV" > "$EXT_DIR/.con_rev"
  fi

  # nanoda_bin (independent Rust kernel, pinned & revision-stamped to 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929)
  NANODA_REV="0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929"
  if [ ! -x "$CHK_BIN/nanoda_bin" ] || [ "$(cat "$EXT_DIR/.nanoda_rev" 2>/dev/null || true)" != "$NANODA_REV" ]; then
    if ! command -v cargo >/dev/null 2>&1; then
      echo "ERROR: cargo (Rust) is required for --auto-external to build nanoda_bin" >&2
      exit 1
    fi
    if [ ! -d "$EXT_DIR/nanoda_lib" ]; then
      git clone https://github.com/ammkrn/nanoda_lib.git "$EXT_DIR/nanoda_lib"
    fi
    (
      cd "$EXT_DIR/nanoda_lib"
      git fetch --quiet origin || true
      git checkout "$NANODA_REV"
      cargo build --release --bin nanoda_bin
      cp target/release/nanoda_bin "$CHK_BIN/nanoda_bin"
    )
    printf '%s\n' "$NANODA_REV" > "$EXT_DIR/.nanoda_rev"
  fi

  PASSTHRU+=(--external-check --allow-export-drift --lean4export "$CHK_BIN/lean4export" --checker-bin "$CHK_BIN")
fi

echo "=== [4/4] Compiling & checking archive-free Lean 4.33.1 modules (31 total; or 24 with --baseline-only) ==="
PYTHONUNBUFFERED=1 python3 -u -B tools/reproduce_lean4.py \
  --packages-dir "$REPO_ROOT/.lake/packages" \
  --json-out "$RECEIPT_OUT" \
  "${PASSTHRU[@]}"

echo "=== DONE ==="
echo "Bundle receipt:     $BUNDLE_LOG"
echo "Redaction receipt:  $REDACT_LOG"
echo "Clean replay JSON:  $RECEIPT_OUT"
