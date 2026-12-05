#!/bin/bash
# Audit of the P2 Lean formalization (lean-p2) and the fidelity bridge, following the verification protocol of an
# earlier, separate Lean formalization by the same author. Adapted from <RESEARCH_ROOT>/tauceti-audit/scripts/run-audit.sh and that formalization's reproduce-clean.sh.
# In place (default dirs = the sibling projects lean-p2/ and fidelity-bridge/):
#   bash scripts/run-audit.sh 2>&1 | tee out/run-audit.log
# Parameters (environment): P2DIR, FB (fidelity-bridge dir), OUT (output dir), TC (toolchain dir).
# Steps: (0) pins, (b) build check, (c) source scan, (d) closure audit + #print axioms,
#        (e) leanexport + nanoda (hard error), (n) negative controls, (h) sha256 records.
set -euo pipefail
V=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
P2DIR=$(cd "${P2DIR:-$V/../lean-p2}" && pwd); FB=$(cd "${FB:-$V/../fidelity-bridge}" && pwd)
OUT=${OUT:-$V/out}; TC=${TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1}
export V P2DIR FB OUT TC
mkdir -p "$OUT/closure" "$OUT/export" "$OUT/nanoda" "$OUT/olean" "$OUT/axioms"
. "$V/scripts/nanoda_cfg.sh"
fail() { echo "FAIL: $*"; exit 1; }
LK() { "$TC/bin/lake" -d "$FB" env "$@"; }   # environment of the fidelity-bridge project (P2 via path)
TAUCETI_REV=7b5e8b3fe214415f72518501b9849f00d27d83ab; MATHLIB_REV=9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52
echo "== (0) pins"
echo "P2DIR=$P2DIR"; echo "FB=$FB"; echo "TC=$TC"
"$TC/bin/lean" --version
[ "$(cat "$P2DIR/lean-toolchain")" = leanprover/lean4:v4.37.0-rc1 ] || fail "lean-p2 toolchain"
[ "$(cat "$FB/lean-toolchain")" = leanprover/lean4:v4.37.0-rc1 ] || fail "fidelity-bridge toolchain"
grep -q "rev = \"$TAUCETI_REV\"" "$P2DIR/lakefile.toml" || fail "TauCeti pin in lean-p2/lakefile.toml"
for d in "$P2DIR" "$FB"; do
  t=$(git -C "$d/.lake/packages/TauCeti" rev-parse HEAD); m=$(git -C "$d/.lake/packages/mathlib" rev-parse HEAD)
  echo "$d: TauCeti $t (url $(git -C "$d/.lake/packages/TauCeti" remote get-url origin)), Mathlib $m"
  [ "$t" = $TAUCETI_REV ] || fail "TauCeti commit in $d"; [ "$m" = $MATHLIB_REV ] || fail "Mathlib commit in $d"
  n=$(git -C "$d/.lake/packages/TauCeti" status --short --untracked-files=no | wc -l)
  echo "  TauCeti tracked-tree changes: $n"; [ "$n" = 0 ] || fail "TauCeti tree modified in $d"
done
echo "== (b) build check (replay; fails on any 'declaration uses sorry' and on any error)"
# Lake re-prints the (harmless) "imports `Mathlib` ... designed for use with the module system" warning of
# every upstream module at every downstream job (quadratic: 6.5 GB for the fidelity bridge); only that exact
# warning is dropped from the logs (every other line, incl. any sorry warning or error, is kept).
MSW='which is designed for use with the module system; consider adding `module` to the start of this file'
lbuild() { local d=$1 log=$2; shift 2; local rc=0
  (cd "$d" && "$TC/bin/lake" build "$@" 2>&1; echo "LAKE_EXIT=$?") | LC_ALL=C grep -vF "$MSW" > "$log" || true
  grep -qx "LAKE_EXIT=0" "$log" || { tail -n 30 "$log"; fail "build in $d"; }; }
lbuild "$P2DIR" "$OUT/build-p2.log" P2
lbuild "$FB" "$OUT/build-fb.log" P2FidelityA P2FidelityB FidelityBridge FidelityBridge.Corollaries
grep -h "^Build completed" "$OUT/build-p2.log" "$OUT/build-fb.log"
! grep -hE "declaration uses .sorry.|error:" "$OUT/build-p2.log" "$OUT/build-fb.log" || fail "sorry/error in build"
echo "== (c) source scan (every .lean file of library P2 and of the fidelity bridge; P2WIP excluded: not imported, not a default target)"
(cd "$P2DIR" && find P2 P2.lean -name '*.lean' | sort | sed "s#^#$P2DIR/#") > "$OUT/scan-files.txt"
(cd "$FB" && find FidelityBridge FidelityBridge.lean P2FidelityA P2FidelityA.lean P2FidelityB P2FidelityB.lean -name '*.lean' | sort | sed "s#^#$FB/#") >> "$OUT/scan-files.txt"
! grep -l "P2WIP" $(cat "$OUT/scan-files.txt") | xargs -r grep -n "^import P2WIP" || fail "a library file imports P2WIP"
xargs -a "$OUT/scan-files.txt" -d '\n' python3 -I "$V/scripts/leanscan.py" > "$OUT/scan-hits.txt" 2> "$OUT/scan-count.txt"
cat "$OUT/scan-count.txt"; [ ! -s "$OUT/scan-hits.txt" ] || { cat "$OUT/scan-hits.txt"; fail "forbidden token in code"; }
xargs -a "$OUT/scan-files.txt" -d '\n' grep -n set_option > "$OUT/scan-setoption.txt" || true
echo "set_option lines: $(wc -l < "$OUT/scan-setoption.txt")"
echo "== (d) closure audit"
LK "$TC/bin/lean" -o "$OUT/olean/AuditLib.olean" "$V/AuditLib.lean" > "$OUT/auditlib-compile.log" 2>&1 || { cat "$OUT/auditlib-compile.log"; fail "AuditLib"; }
(cd "$V" && LK /bin/bash -c "LEAN_PATH='$OUT/olean':\$LEAN_PATH AUDIT_OUT='$OUT/closure' '$TC/bin/lean' Audit.lean") > "$OUT/audit.log" 2>&1 || { tail -n 20 "$OUT/audit.log"; fail "audit failed"; }
sed 's/^Audit.lean:[0-9:]* info: //' "$OUT/audit.log" > "$OUT/audit-clean.log"
n=$(grep -c '^closure of' "$OUT/audit-clean.log"); [ "$n" = 14 ] || fail "expected 14 roots, got $n"
for pat in '  axioms exactly \[Classical.choice, Quot.sound, propext\]: true' '  forbidden constants present: \[\]' \
  '  sorryAx in closure: false' '  partial defs in closure \(0\)' '  unsafe constants in closure \(0\)' \
  'constants outside core \(Init/Std/Lean\): \[\]' '  modules outside core/Mathlib\(\+deps\)/TauCeti/P2/fidelity bridge: \[\]'; do
  [ "$(grep -cE "^$pat|$pat" "$OUT/audit-clean.log")" -ge "$n" ] || fail "closure check: $pat"
  [ "$(grep -cE "$pat" "$OUT/audit-clean.log")" = "$n" ] || fail "closure check count: $pat"
done
grep -qxF 'union closure axioms: [Classical.choice, Quot.sound, propext]' "$OUT/audit-clean.log" || fail "union axioms"
grep -qxF 'union closure forbidden constants present: []' "$OUT/audit-clean.log" || fail "union forbidden"
for lib in "all imported P2 modules" "all imported fidelity-bridge modules" "all imported TauCeti modules"; do
  for l in "axiom declarations: []" "declarations whose type or value uses sorryAx: []" \
    "declarations using Lean.ofReduceBool/ofReduceNat: []" "unsafe declarations (0): []" "opaque declarations (0): []" \
    "@[extern] declarations (0): []" "@[implemented_by] declarations (0): []" "sorryAx in closure: false" \
    "axioms in closure: [Classical.choice, Quot.sound, propext]" "native_decide (ofReduceBool/ofReduceNat) in closure: false"; do
    grep -qxF "$lib: $l" "$OUT/audit-clean.log" || fail "$lib: $l"
  done
  # the only `partial` declarations allowed: compiler-generated `._unsafe_rec` auxiliaries (never in a kernel closure)
  p=$(grep -F "$lib: partial declarations" "$OUT/audit-clean.log" | sed 's/.*: \[//; s/\]$//' | tr ',' '\n' | sed 's/^ *//' | grep -v '^$' | grep -v '\._unsafe_rec$' || true)
  [ -z "$p" ] || fail "$lib: partial declaration(s) other than ._unsafe_rec: $p"
done
echo "closure audit: $n roots, all checks passed"
grep -E "^union closure of|^(TauCeti|P2|fidelity bridge) constants in union closure" "$OUT/audit-clean.log" | cut -c1-120
echo "== (d2) #print axioms of the new corollaries; re-run of the projects' own AxiomAudit files"
(cd "$V" && LK "$TC/bin/lean" CorollariesAxioms.lean) > "$OUT/axioms/corollaries.log" 2>&1 || { cat "$OUT/axioms/corollaries.log"; fail "CorollariesAxioms"; }
grep "depends on axioms" "$OUT/axioms/corollaries.log"
[ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/axioms/corollaries.log")" = 5 ] || fail "corollary axioms"
(cd "$P2DIR" && "$TC/bin/lake" env "$TC/bin/lean" AxiomAudit.lean) > "$OUT/axioms/lean-p2-AxiomAudit.log" 2>&1 || fail "lean-p2 AxiomAudit"
(cd "$FB" && "$TC/bin/lake" env "$TC/bin/lean" AxiomAudit.lean) > "$OUT/axioms/fidelity-AxiomAudit.log" 2>&1 || fail "fidelity AxiomAudit"
for f in lean-p2-AxiomAudit fidelity-AxiomAudit; do
  a=$(grep -c "depends on axioms" "$OUT/axioms/$f.log"); s=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/axioms/$f.log")
  echo "$f: $a '#print axioms' lines, $s with exactly [propext, Classical.choice, Quot.sound]; others: $(grep "depends on axioms" "$OUT/axioms/$f.log" | grep -v "\[propext, Classical.choice, Quot.sound\]" | tr '\n' ' ')"
  ! grep -E "sorryAx|depends on axioms:.*[^]]$|does not depend" "$OUT/axioms/$f.log" | grep -v "^'.*' depends on axioms: \[" | grep . || fail "$f unexpected output"
  ! grep -q sorryAx "$OUT/axioms/$f.log" || fail "$f sorryAx"
done
diff <(grep "depends on axioms" "$P2DIR/axiom-audit.log") <(grep "depends on axioms" "$OUT/axioms/lean-p2-AxiomAudit.log") > /dev/null && echo "lean-p2/axiom-audit.log reproduced exactly" || echo "NOTE: lean-p2/axiom-audit.log differs from the re-run"
diff <(grep "depends on axioms" "$FB/axiom-audit.log") <(grep "depends on axioms" "$OUT/axioms/fidelity-AxiomAudit.log") > /dev/null && echo "fidelity-bridge/axiom-audit.log reproduced exactly" || echo "NOTE: fidelity-bridge/axiom-audit.log differs from the re-run"
echo "== (e) leanexport + nanoda"
DECLS=$(sed -n '/^def defaultRoots/,/\]$/p' "$V/AuditLib.lean" | grep -oE '`[^ ,]+' | tr -d '`]' | tr '\n' ' ')
echo "$DECLS" > "$OUT/export/decls.txt"; echo "export roots: $(wc -w <<<"$DECLS")"
LK "$TC/bin/lean" -o "$OUT/olean/ExportRoots.olean" "$V/ExportRoots.lean" > "$OUT/export/exportroots-compile.log" 2>&1 || fail "ExportRoots"
LK /bin/bash -c "LEAN_PATH='$OUT/olean':\$LEAN_PATH '$TC/bin/leanexport' ExportRoots -- $DECLS" > "$OUT/export/p2.ndjson" 2> "$OUT/export/export.err" || fail "leanexport"
echo "export: $(wc -l < "$OUT/export/p2.ndjson") lines, sha256 $(sha256sum < "$OUT/export/p2.ndjson" | cut -d' ' -f1)"
head -n 1 "$OUT/export/p2.ndjson"
nanoda_cfg "$OUT/nanoda/nanoda.json" "$OUT/export/p2.ndjson" "$OUT/nanoda/pp.txt" $DECLS
"$TC/bin/nanoda_bin" "$OUT/nanoda/nanoda.json" 2>&1 | tee "$OUT/nanoda/nanoda.log"
grep -qE "^Checked [0-9]+ declarations with no errors" "$OUT/nanoda/nanoda.log" || fail "nanoda"
for d in $DECLS; do grep -qE "^(theorem|def) ${d}[ .]" "$OUT/nanoda/pp.txt" || fail "$d missing from nanoda pp"; done
echo "all $(wc -w <<<"$DECLS") roots present in nanoda pp output"
echo "== (n) negative controls"
bash "$V/scripts/controls.sh" > "$OUT/control-run.log" 2>&1 || { cat "$OUT/control-run.log"; fail "controls"; }
tail -n 1 "$OUT/control-run.log"
echo "== (h) sha256"
srchash() { (cd "$1" && shift && find "$@" -name '*.lean' | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -d' ' -f1); }
{
  echo "nanoda version string: $(grep -aoE 'nanoda_bin [0-9]+\.[0-9]+\.[0-9]+' "$TC/bin/nanoda_bin" | head -1)"
  sha256sum "$OUT/export/p2.ndjson" "$TC/bin/nanoda_bin" "$TC/bin/lean" "$TC/bin/lake" "$TC/bin/leanexport" \
    "$TC/lib/lean/libleanshared.so" "$V/AuditLib.lean" "$V/Audit.lean" "$V/ExportRoots.lean" "$V/CorollariesAxioms.lean" \
    "$V/scripts/leanscan.py" "$V/scripts/controls.sh" "$V/scripts/run-audit.sh" "$V/scripts/nanoda_cfg.sh" \
    "$OUT/nanoda/nanoda.json" "$P2DIR/lakefile.toml" "$P2DIR/lake-manifest.json" "$FB/lakefile.toml" "$FB/lake-manifest.json" \
    "$FB/FidelityBridge/Corollaries.lean"
  echo "TauCeti tree: $(git -C "$P2DIR/.lake/packages/TauCeti" rev-parse 'HEAD^{tree}')"
  echo "lean-p2 library sources P2/ + P2.lean (sha256 of sorted per-file sha256 list): $(srchash "$P2DIR" P2 P2.lean)"
  echo "fidelity-bridge sources (FidelityBridge*, P2FidelityA*, P2FidelityB*; same method): $(srchash "$FB" FidelityBridge FidelityBridge.lean P2FidelityA P2FidelityA.lean P2FidelityB P2FidelityB.lean)"
} | tee "$OUT/sha256.txt"
echo "== ALL CHECKS PASSED"
