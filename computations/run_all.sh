#!/usr/bin/env bash
# Run every check of the P2 computations package and record the outputs.
# Usage:  bash run_all.sh            (from any directory)
# Writes out/<script>.txt for each script and out/SUMMARY.txt; exits non-zero on any FAIL.
set -u
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
mkdir -p out
status=0
: > out/SUMMARY.txt
for s in s01_arithmetic s02_honda_law s03_theorem1 s04_keylemma s05_lagrange \
         s06_theorem2_examples s07_theorem3 s08_remark61 s09_hypotheses; do
  start=$(date +%s.%N)
  "$PY" -I -B "$s.py" > "out/$s.txt" 2>&1
  rc=$?
  end=$(date +%s.%N)
  line=$(grep '^SUMMARY' "out/$s.txt" || echo "SUMMARY $s: CRASHED (exit $rc)")
  printf '%s   (wall %.1f s)\n' "$line" "$(awk -v a="$start" -v b="$end" 'BEGIN{print b-a}')" | tee -a out/SUMMARY.txt
  [ $rc -ne 0 ] && status=1
done
"$PY" --version | tee -a out/SUMMARY.txt
sha256sum p2lib.py s0*.py run_all.sh > SHA256SUMS
if [ $status -eq 0 ]; then echo "ALL CHECKS PASSED" | tee -a out/SUMMARY.txt; else echo "SOME CHECKS FAILED" | tee -a out/SUMMARY.txt; fi
exit $status
