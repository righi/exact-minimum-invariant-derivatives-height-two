#!/bin/bash
set -uo pipefail
W=<REBUILD_DIR>; L=$W/logs
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
ts(){ date +%s; }
t0=$(ts); gh repo clone <WORKING_REPO> $W/repo > $L/clone.log 2>&1 || { echo CLONE_FAIL; exit 1; }
git -C $W/repo log -1 --format=%H >> $L/clone.log; echo "clone $(( $(ts)-t0 ))s" >> $L/times.txt
MSW='which is designed for use with the module system; consider adding `module` to the start of this file'
for d in lean-p2 fidelity-bridge; do
  t0=$(ts); (cd $W/repo/lean/$d && $TC/bin/lake exe cache get) > $L/cache-$d.log 2>&1; echo "cache-get $d rc=$? $(( $(ts)-t0 ))s" >> $L/times.txt
done
t0=$(ts); (cd $W/repo/lean/lean-p2 && $TC/bin/lake build P2 2>&1; echo LAKE_EXIT=$?) | LC_ALL=C grep -vF "$MSW" > $L/build-p2.log; echo "build p2 $(( $(ts)-t0 ))s" >> $L/times.txt
t0=$(ts); (cd $W/repo/lean/fidelity-bridge && $TC/bin/lake build P2FidelityA P2FidelityB FidelityBridge FidelityBridge.Corollaries 2>&1; echo LAKE_EXIT=$?) | LC_ALL=C grep -vF "$MSW" > $L/build-fb.log; echo "build fb $(( $(ts)-t0 ))s" >> $L/times.txt
t0=$(ts); (P2DIR=$W/repo/lean/lean-p2 FB=$W/repo/lean/fidelity-bridge OUT=$W/out TC=$TC bash $W/repo/lean/lean-verify/scripts/run-audit.sh) > $L/run-audit.log 2>&1; echo "audit rc=$? $(( $(ts)-t0 ))s" >> $L/times.txt
echo DONE >> $L/times.txt
