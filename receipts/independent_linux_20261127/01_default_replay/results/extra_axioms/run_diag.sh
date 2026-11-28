#!/bin/bash
X=$HOME/zen2_20261127/extra_axioms; R=$HOME/zen2_20261127/alpoge-rh-principal-audit-v2.0.0
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
LP=$R/lean/support:$R/lean/core:$R/lean/companion:$R/lean/checker_diagnostics
for d in $R/.lake/packages/*/.lake/build/lib/lean; do LP=$LP:$d; done
export LEAN_PATH=$LP LEAN_NUM_THREADS=4
cd $X; t0=$(date +%s); $LEAN diag.lean > diag.out 2>&1; echo "diag(rerun, +import Lean) rc=$? sec=$(( $(date +%s)-t0 ))"
