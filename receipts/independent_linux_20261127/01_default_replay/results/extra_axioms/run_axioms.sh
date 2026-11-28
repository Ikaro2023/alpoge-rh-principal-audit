#!/bin/bash
X=$HOME/zen2_20261127/extra_axioms; R=$HOME/zen2_20261127/alpoge-rh-principal-audit-v2.0.0
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
LP=$R/lean/support:$R/lean/core:$R/lean/companion:$R/lean/checker_diagnostics
for d in $R/.lake/packages/*/.lake/build/lib/lean; do LP=$LP:$d; done
export LEAN_PATH=$LP LEAN_NUM_THREADS=4
cd $X; $LEAN --version
for g in support core companion diag; do
  t0=$(date +%s); $LEAN $g.lean > $g.out 2>&1; rc=$?
  echo "$g rc=$rc sec=$(( $(date +%s)-t0 ))"
done
CG=/sys/fs/cgroup$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
echo "cgroup_memory_peak=$(cat $CG/memory.peak) oom_kill=$(grep oom_kill $CG/memory.events | awk '{print $2}')"
echo DONE_AXIOMS
