#!/usr/bin/env bash
# Clean-machine Linux verification runner for Paper #2 (v2.0.0).
#
# Modes:
#   Default (fast, ~3-5 min):
#     1. Zero-download bundle & receipt-redaction verification
#        (tools/live_cuts/run_live_cuts_repro.py --verify-bundle,
#         tools/verify_receipt_redaction.py)
#     2. Pinned Lean 4.33.1 + Mathlib 0df444a3 cache fetch (`lake exe cache get && lake build Mathlib`)
#     3. Clean compilation & kernel check (`lean` + `leanchecker`) of all 24 archive-free modules
#        (7 support + 8 core + 6 companion + 3 checker diagnostics) -> LINUX_CLEAN_REPLAY_RECEIPT.json
#
#   Full three-kernel external replay (`--auto-external`, requires git + cargo + curl):
#     Also fetches/builds lean4export@15f6055, installs leanprover/lean4:v4.36.0 (for con-leche /
#     con-ron), builds nanoda_bin from ammkrn/nanoda_lib, and runs `--external-check` across all
#     14 primary modules (147 targets) + 3 diagnostics!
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

  # lean4export @ commit 15f6055 (built with Lean 4.33.1)
  if [ ! -x "$CHK_BIN/lean4export" ]; then
    if [ ! -d "$EXT_DIR/lean4export" ]; then
      git clone https://github.com/leanprover/lean4export.git "$EXT_DIR/lean4export"
    fi
    (
      cd "$EXT_DIR/lean4export"
      git checkout 15f6055
      echo "leanprover/lean4:v4.33.1" > lean-toolchain
      lake build lean4export
      cp .lake/build/bin/lean4export "$CHK_BIN/lean4export"
    )
  fi

  # con-leche & con-ron from Lean v4.36.0 toolchain (or source fallback)
  if [ ! -x "$CHK_BIN/con-leche" ] || [ ! -x "$CHK_BIN/con-ron" ]; then
    elan toolchain install leanprover/lean4:v4.36.0
    V36_BIN="$(dirname "$(elan which --toolchain leanprover/lean4:v4.36.0 lean)")"
    for tool in con-leche con-ron; do
      if [ -x "$V36_BIN/$tool" ]; then
        cp "$V36_BIN/$tool" "$CHK_BIN/$tool"
      fi
    done
  fi

  # nanoda_bin (independent Rust kernel)
  if [ ! -x "$CHK_BIN/nanoda_bin" ]; then
    if ! command -v cargo >/dev/null 2>&1; then
      echo "ERROR: cargo (Rust) is required for --auto-external to build nanoda_bin" >&2
      exit 1
    fi
    if [ ! -d "$EXT_DIR/nanoda_lib" ]; then
      git clone --depth 1 https://github.com/ammkrn/nanoda_lib.git "$EXT_DIR/nanoda_lib"
    fi
    (
      cd "$EXT_DIR/nanoda_lib"
      cargo build --release --bin nanoda_bin
      cp target/release/nanoda_bin "$CHK_BIN/nanoda_bin"
    )
  fi

  PASSTHRU+=(--external-check --allow-export-drift --lean4export "$CHK_BIN/lean4export" --checker-bin "$CHK_BIN")
fi

echo "=== [4/4] Compiling & checking all 24 archive-free Lean 4.33.1 modules ==="
python3 -B tools/reproduce_lean4.py \
  --packages-dir "$REPO_ROOT/.lake/packages" \
  --json-out "$RECEIPT_OUT" \
  "${PASSTHRU[@]}"

echo "=== DONE ==="
echo "Bundle receipt:     $BUNDLE_LOG"
echo "Redaction receipt:  $REDACT_LOG"
echo "Clean replay JSON:  $RECEIPT_OUT"
