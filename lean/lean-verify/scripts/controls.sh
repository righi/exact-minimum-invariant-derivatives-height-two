#!/bin/bash
# Negative controls (adapted from <RESEARCH_ROOT>/tauceti-audit/scripts/controls.sh, itself modelled on step n
# of the clean-room script of an earlier, separate Lean formalization by the same author). Called by run-audit.sh with V, FB, TC, OUT set.
# A scratch module NegControl (outside every library) imports P2 + the fidelity bridge, declares
# `axiom bogus : False`, proves P2.Theorem3Spec 2 from it, and proves B's Q_general 4 (a statement
# NOT covered by the formalization) by `sorry`. The compiler, the source scan, the closure audit
# (same AuditLib code) and nanoda (hard error) must each REJECT it.
set -u
: "${V:?}" "${FB:?}" "${TC:?}" "${OUT:?}"
CTRL=$OUT/control; rm -rf -- "$CTRL"; mkdir -p "$CTRL"; R=$CTRL/controls.txt; : > "$R"
. "$V/scripts/nanoda_cfg.sh"
fail() { echo "FAIL: $*" | tee -a "$R"; exit 1; }
rec() { echo "$*" | tee -a "$R"; }
cat > "$CTRL/NegControl.lean" <<'EOF'
/- Negative-control scratch module; NOT part of any library.
   A `sorry` or an axiom mentioned in a comment, like this one, must not be reported. -/
import P2.Statements.Basic
import P2FidelityB.Question
axiom bogus : False
namespace NegControl
/-- `P2.Theorem3Spec 2` "proved" from the bogus axiom. -/
theorem uses_bogus : P2.Theorem3Spec 2 := bogus.elim
/-- B's `Q_general` at the composite `p = 4` (not covered by the formalization), by `sorry`. -/
theorem uses_sorry : P2FidelityB.Q_general 4 := sorry
end NegControl
EOF
LK() { "$TC/bin/lake" -d "$FB" env "$@"; }
# (1) compile: exactly one `declaration uses sorry` warning
(cd "$CTRL" && LK "$TC/bin/lean" -o "$CTRL/NegControl.olean" "$CTRL/NegControl.lean") > "$CTRL/compile.log" 2>&1 || fail "control module does not compile"
rec "== control 1: compile (expect exactly 1 'declaration uses sorry' warning)"; tee -a "$R" < "$CTRL/compile.log"
[ "$(grep -cE "declaration uses .sorry." "$CTRL/compile.log")" = 1 ] || fail "CONTROL PASSED: sorry warning not detected"
# (2) source scan: the axiom (line 5) and the sorry (line 10), not the comments
rec "== control 2: source scan (expect 2 hits: axiom line 5, sorry line 10)"
(cd "$CTRL" && python3 -I "$V/scripts/leanscan.py" NegControl.lean) > "$CTRL/scan.txt" 2>&1 || true
tee -a "$R" < "$CTRL/scan.txt"
grep -qxF 'NegControl.lean:5:axiom:axiom bogus : False' "$CTRL/scan.txt" || fail "CONTROL PASSED: scan missed the axiom"
grep -q '^NegControl.lean:10:sorry:' "$CTRL/scan.txt" || fail "CONTROL PASSED: scan missed the sorry"
[ "$(grep -c '^NegControl.lean:' "$CTRL/scan.txt")" = 2 ] || fail "control scan: unexpected hits"
# (3) closure audit with the same AuditLib functions
printf 'import AuditLib\nimport NegControl\n#p2ControlAudit\n#print axioms NegControl.uses_bogus\n#print axioms NegControl.uses_sorry\n' > "$CTRL/AuditControl.lean"
LK /bin/bash -c "LEAN_PATH='$CTRL':'$OUT/olean':\$LEAN_PATH '$TC/bin/lean' '$CTRL/AuditControl.lean'" > "$CTRL/audit.log" 2>&1 || fail "control audit did not run"
sed -i 's/^[^ ]*AuditControl.lean:[0-9:]* info: //' "$CTRL/audit.log"
rec "== control 3: closure audit / library scan of the scratch module"
grep -E "^control:|depends on axioms|axioms exactly|unpermitted axioms|sorryAx in closure|^closure of" "$CTRL/audit.log" | tee -a "$R"
for l in \
  'control: unpermitted axioms in closure of NegControl.uses_bogus (expect [bogus]): [bogus]' \
  'control: axiom set of NegControl.uses_bogus accepted (expect false): false' \
  'control: sorryAx in closure of NegControl.uses_sorry (expect true): true' \
  'control: axiom set of NegControl.uses_sorry accepted (expect false): false' \
  'control: scratch module NegControl: axiom declarations: [bogus]' \
  'control: scratch module NegControl: declarations whose type or value uses sorryAx: [NegControl.uses_sorry]' \
  'control: scratch module NegControl: axioms in closure within [Classical.choice, Quot.sound, propext]: false' \
  'control: scratch module NegControl: sorryAx in closure: true' \
  "'NegControl.uses_bogus' depends on axioms: [bogus, propext, Classical.choice, Quot.sound]" \
  "'NegControl.uses_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]"; do
  grep -qxF "$l" "$CTRL/audit.log" || fail "CONTROL PASSED (audit): missing line: $l"
done
# (4) leanexport + nanoda (hard error): each control export must be REJECTED
for c in bogus sorry; do
  LK /bin/bash -c "LEAN_PATH='$CTRL':\$LEAN_PATH '$TC/bin/leanexport' NegControl -- NegControl.uses_$c" > "$CTRL/ctrl-$c.ndjson" 2> "$CTRL/export-$c.err" || fail "control export $c failed"
  [ -s "$CTRL/ctrl-$c.ndjson" ] || fail "control export $c is empty"
  nanoda_cfg "$CTRL/nanoda-$c.json" "$CTRL/ctrl-$c.ndjson" "$CTRL/pp-$c.txt" "NegControl.uses_$c"
  rc=0; "$TC/bin/nanoda_bin" "$CTRL/nanoda-$c.json" > "$CTRL/nanoda-$c.log" 2>&1 || rc=$?
  [ "$c" = bogus ] && ax=bogus || ax=sorryAx
  rec "== control 4-$c: nanoda (hard_error) on export of NegControl.uses_$c (expect rejection naming $ax)"
  rec "export sha256: $(sha256sum < "$CTRL/ctrl-$c.ndjson" | cut -d' ' -f1), lines: $(wc -l < "$CTRL/ctrl-$c.ndjson")"
  rec "exit status: $rc"; tee -a "$R" < "$CTRL/nanoda-$c.log"
  [ "$rc" != 0 ] || fail "CONTROL PASSED: nanoda accepted NegControl.uses_$c"
  grep -qF "unpermitted axiom \"$ax\"" "$CTRL/nanoda-$c.log" || fail "control nanoda-$c: rejection does not name $ax"
  if grep -q "^Checked" "$CTRL/nanoda-$c.log"; then fail "CONTROL PASSED: nanoda printed a success line for $c"; fi
done
rec "== all negative controls rejected as required"
