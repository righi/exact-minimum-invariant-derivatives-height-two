#!/bin/bash
# Clean-room rebuild of <WORKING_REPO> at 362e271 (v3.4).
# Every lake/lean/elan command runs under `env -i` with HOME, XDG_CACHE_HOME, MATHLIB_CACHE_DIR, ELAN_HOME inside $W.
# lean-p2 root: `lake exe cache get` (official Mathlib cache) + `lake build --no-build Mathlib` trace check.
# fidelity-bridge root: NO cache get: Mathlib (+deps) and TauCeti compiled from source; its Mathlib oleans are
# then compared byte-for-byte with the cached ones of the lean-p2 root.
set -uo pipefail
W=<CLEANROOM_DIR>; R=$W/repo; L=$W/logs; OUT=$W/out
H=$W/home; export ELAN_HOME=$W/elan
TC=$ELAN_HOME/toolchains/leanprover--lean4---v4.37.0-rc1
TOOLCHAIN=leanprover/lean4:v4.37.0-rc1; ELAN_VERSION=v4.4.0
ELAN_URL=https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz
mkdir -p "$H/.cache" "$L" "$OUT"
CLEAN=(env -i HOME="$H" XDG_CACHE_HOME="$H/.cache" MATHLIB_CACHE_DIR="$H/.cache/mathlib" ELAN_HOME="$ELAN_HOME"
       PATH="$TC/bin:$ELAN_HOME/bin:/usr/local/bin:/usr/bin:/bin" LANG=C.UTF-8)
log() { echo "[$(date -u +%FT%TZ)] $*" | tee -a "$L/steps.log"; }
fail() { log "FAIL: $*"; exit 1; }
timed() { local n=$1; shift; local t0=$SECONDS rc=0; "$@" > "$L/$n.log" 2>&1 || rc=$?
  echo -e "$n\t$((SECONDS - t0))\t$rc" >> "$L/timings.tsv"; log "$n: exit $rc, $((SECONDS - t0)) s"; return $rc; }
MSW='which is designed for use with the module system; consider adding `module` to the start of this file'
T0=$SECONDS
log "W=$W repo HEAD $(git -C "$R" rev-parse HEAD) tree $(git -C "$R" rev-parse 'HEAD^{tree}')"
[ "$(git -C "$R" rev-parse HEAD)" = 362e271110de851107773f92b60657951664acf6 ] || fail "repo HEAD"
for d in lean-p2 fidelity-bridge; do [ ! -e "$R/lean/$d/.lake" ] || fail "$d has .lake"; done
[ ! -e "$H/.elan" ] && [ ! -e "$H/.cache/mathlib" ] || fail "HOME not fresh"

log "== a fresh elan $ELAN_VERSION + $TOOLCHAIN"
mkdir -p "$W/elan-dl"
timed a-elan-download curl -fsSL -o "$W/elan-dl/elan.tar.gz" "$ELAN_URL" || fail "elan download"
sha256sum "$W/elan-dl/elan.tar.gz" | tee "$L/elan-tarball.sha256"
tar -C "$W/elan-dl" -xzf "$W/elan-dl/elan.tar.gz"
timed a-elan-init env -i HOME="$H" ELAN_HOME="$ELAN_HOME" PATH=/usr/bin:/bin "$W/elan-dl/elan-init" -y --no-modify-path --default-toolchain none || fail "elan-init"
"${CLEAN[@]}" "$ELAN_HOME/bin/elan" --version | tee -a "$L/steps.log"
timed a-toolchain env -i HOME="$H" ELAN_HOME="$ELAN_HOME" PATH=/usr/bin:/bin "$ELAN_HOME/bin/elan" toolchain install "$TOOLCHAIN" || fail "toolchain"
"${CLEAN[@]}" lean --version | tee -a "$L/steps.log"
for b in nanoda_bin leanexport lean lake; do [ -x "$TC/bin/$b" ] || fail "$b missing"; done
sha256sum "$TC/bin/lean" "$TC/bin/lake" "$TC/bin/leanexport" "$TC/bin/nanoda_bin" "$TC/lib/lean/libleanshared.so" | tee "$L/toolchain.sha256"

log "== b1 lean-p2: lake exe cache get (official Mathlib cache), trace check, build P2"
cd "$R/lean/lean-p2" || fail cd
timed b1-p2-cache-get "${CLEAN[@]}" "$TC/bin/lake" exe cache get || fail "cache get"
tail -n 3 "$L/b1-p2-cache-get.log"
timed b1-p2-nobuild-mathlib "${CLEAN[@]}" "$TC/bin/lake" build --no-build Mathlib || fail "cached Mathlib oleans do not match their Lake traces"
tail -n 2 "$L/b1-p2-nobuild-mathlib.log"
timed b1-p2-build /bin/bash -c "$(printf '%q ' "${CLEAN[@]}") '$TC/bin/lake' build P2 2>&1 | LC_ALL=C grep -vF '$MSW'; exit \${PIPESTATUS[0]}" || { tail -n 30 "$L/b1-p2-build.log"; fail "build P2"; }
log "lean-p2 root: TauCeti modules built: $(grep -cE 'Built TauCeti\.' "$L/b1-p2-build.log"), Mathlib modules built: $(grep -cE 'Built Mathlib\.' "$L/b1-p2-build.log"), P2 modules built: $(grep -cE 'Built P2[. ]' "$L/b1-p2-build.log")"

log "== b2 fidelity-bridge: NO cache get; everything compiled from source"
cd "$R/lean/fidelity-bridge" || fail cd
timed b2-fb-build /bin/bash -c "$(printf '%q ' "${CLEAN[@]}") '$TC/bin/lake' build P2FidelityA P2FidelityB FidelityBridge FidelityBridge.Corollaries 2>&1 | LC_ALL=C grep -vF '$MSW'; exit \${PIPESTATUS[0]}" || { tail -n 30 "$L/b2-fb-build.log"; fail "build fidelity-bridge"; }
log "fidelity-bridge root: Mathlib modules built from source: $(grep -cE 'Built Mathlib\.' "$L/b2-fb-build.log"), TauCeti: $(grep -cE 'Built TauCeti\.' "$L/b2-fb-build.log"), bridge: $(grep -cE 'Built (FidelityBridge|P2FidelityA|P2FidelityB)' "$L/b2-fb-build.log")"
! grep -hE "declaration uses .sorry.|error:" "$L/b1-p2-build.log" "$L/b2-fb-build.log" || fail "sorry/error"

log "== b3 manifest pins: every checked-out package at its manifest revision"
for d in lean-p2 fidelity-bridge; do
  python3 -I -c 'import json,sys; [print(p["name"], p["rev"]) for p in json.load(open(sys.argv[1]))["packages"] if "rev" in p]' "$R/lean/$d/lake-manifest.json" |
  while read -r n rev; do h=$(git -C "$R/lean/$d/.lake/packages/$n" rev-parse HEAD)
    echo "$d $n manifest=$rev checkout=$h $([ "$h" = "$rev" ] && echo OK || echo MISMATCH)"; done
done | tee "$L/b3-pins.txt"
! grep -q MISMATCH "$L/b3-pins.txt" || fail "pin mismatch"

log "== b4 cached Mathlib oleans (lean-p2 root) vs from-source oleans (fidelity-bridge root)"
for pk in mathlib batteries aesop Qq plausible proofwidgets importGraph LeanSearchClient; do
  A=$R/lean/lean-p2/.lake/packages/$pk/.lake/build/lib/lean; B=$R/lean/fidelity-bridge/.lake/packages/$pk/.lake/build/lib/lean
  [ -d "$B" ] || { echo "$pk: no from-source build dir"; continue; }
  (cd "$B" && find . -name '*.olean' | LC_ALL=C sort) > "$L/b4-$pk-list.txt"
  same=0; diff=0; miss=0
  while read -r f; do
    if [ ! -f "$A/$f" ]; then miss=$((miss+1)); echo "MISSING $f" >> "$L/b4-$pk-diff.txt"
    elif cmp -s "$A/$f" "$B/$f"; then same=$((same+1)); else diff=$((diff+1)); echo "DIFF $f" >> "$L/b4-$pk-diff.txt"; fi
  done < "$L/b4-$pk-list.txt"
  echo "$pk: from-source oleans $(wc -l < "$L/b4-$pk-list.txt"); byte-identical to cached $same; different $diff; missing in cached root $miss"
done | tee "$L/b4-olean-compare.txt"

log "== c run-audit.sh (repository copy) on the fresh tree"
cd "$R/lean/lean-verify" || fail cd
timed c-run-audit "${CLEAN[@]}" P2DIR="$R/lean/lean-p2" FB="$R/lean/fidelity-bridge" OUT="$OUT" TC="$TC" /bin/bash "$R/lean/lean-verify/scripts/run-audit.sh" || { tail -n 40 "$L/c-run-audit.log"; fail "run-audit"; }
tail -n 1 "$L/c-run-audit.log"

log "== d #print axioms on the SCOPE.md declarations"
cd "$R/lean/fidelity-bridge" || fail cd
timed d-scope-axioms "${CLEAN[@]}" "$TC/bin/lake" env "$TC/bin/lean" "$W/scope/ScopeAxioms.lean" || fail "ScopeAxioms"
log "scope: $(grep -c 'depends on axioms' "$L/d-scope-axioms.log") lines, $(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$L/d-scope-axioms.log") exactly standard"
log "total wall time $((SECONDS - T0)) s"
echo "== CLEAN-ROOM DONE"
