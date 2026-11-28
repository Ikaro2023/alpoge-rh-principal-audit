#!/bin/bash
# wrapper: per-run timing + memory; runs the bundle's default mode unchanged
D=$HOME/zen2_20261127; R=$D/alpoge-rh-principal-audit-v2.0.0
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
cd "$R"
echo "start_utc=$(date -u +%FT%TZ)"
/usr/bin/time -v -o "$D/run.time.txt" bash tools/run_linux_clean_replay.sh
rc=$?
echo "end_utc=$(date -u +%FT%TZ) rc=$rc"
CG=/sys/fs/cgroup$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
echo "cgroup_memory_peak=$(cat $CG/memory.peak) oom_kill=$(grep oom_kill $CG/memory.events | awk '{print $2}')"
exit $rc
