#!/bin/bash
# Collect Paper #2 v2.0.0 Linux replay results into ~/zen2_20261127/results (dev01).
set -e
D=~/zen2_20261127; R=$D/alpoge-rh-principal-audit-v2.0.0; X=$D/extra_axioms; O=$D/results
[ -e $O ] && { echo "exists $O"; exit 1; }
mkdir -p $O/extra_axioms
cp $D/run.sh $D/run.log $D/run.time.txt $O/
cp $R/LINUX_CLEAN_REPLAY_RECEIPT.json $R/linux_verify_bundle.json $R/linux_verify_redaction.json $O/
cp $X/gen.py $X/run_axioms.sh $X/run_diag.sh $X/run_axioms.log $X/*.lean $X/*.out $O/extra_axioms/
cd $R
set +e
sha256sum -c SHA256SUMS.txt > $O/release_SHA256SUMS_check_after_replay.txt 2>&1
echo "exit=$?" >> $O/release_SHA256SUMS_check_after_replay.txt
set -e
export PATH=$HOME/.elan/bin:$PATH
MLREV=$(python3 -I -c 'import json;print([p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"][0])')
{
echo "release_zip_sha256=$(sha256sum $D/zenodo_release_v2.0.0.zip | cut -d' ' -f1)"
echo "os=$(. /etc/os-release; echo $PRETTY_NAME)"
echo "kernel=$(uname -r)"
echo "arch=$(uname -m)"
echo "cpu=$(lscpu | grep -m1 'Model name' | sed 's/.*: *//') nproc=$(nproc)"
echo "ram_total_gib=$(free -g | awk '/Mem:/{print $2}') swap_gib=$(free -g | awk '/Swap:/{print $2}')"
echo "elan=$(elan --version)"
echo "lean=$(lean --version)"
echo "lake=$(lake --version)"
echo "python3=$(python3 --version)"
echo "lean_toolchain_file=$(cat lean-toolchain)"
echo "mathlib_rev=$MLREV"
echo "cargo=$(command -v cargo || echo absent)"
echo "home_fs=$(df -T $HOME | awk 'NR==2{print $2}')"
echo "unit_limits=MemoryHigh=20G MemoryMax=24G MemorySwapMax=0 CPUQuota=800% Nice=10 IOWeight=50 OOMScoreAdjust=1000"
echo "LEAN_NUM_THREADS=4 (exported by wrapper run.sh)"
echo "mathlib_olean_mtime=$(stat -c %y .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean)"
echo "receipt_mtime=$(stat -c %y LINUX_CLEAN_REPLAY_RECEIPT.json)"
echo "lake_dir_size=$(du -sh .lake | cut -f1)"
} > $O/environment.txt
python3 -I "$D/collect.py"
tail -2 $O/release_SHA256SUMS_check_after_replay.txt
cat $O/environment.txt
ls $O $O/extra_axioms
