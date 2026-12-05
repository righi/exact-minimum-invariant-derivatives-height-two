#!/bin/bash
# Clean-room reproduction of the P2 Lean formalization audit:
#   fresh clone of TauCeti from GitHub at the pinned commit, fresh copy of the lean-p2 and
#   fidelity-bridge sources (no .lake), fresh elan + pinned toolchain, fresh HOME / Mathlib cache,
#   `lake exe cache get`, full build of P2 + the bridge (TauCeti modules compiled from source),
#   then scripts/run-audit.sh (pins, build check, source scan, closure audit, #print axioms,
#   leanexport + nanoda hard error, negative controls, sha256) on the fresh tree.
#
# Usage (from anywhere, e.g. a fresh clone of this repository; WORKDIR must NOT be under /tmp):
#   bash lean/lean-verify/reproduce-clean.sh 2>&1 | tee out-clean.log
#   WORKDIR_BASE=/path/with/space bash lean/lean-verify/reproduce-clean.sh 2>&1 | tee out-clean.log
# Parameters (environment; all optional):
#   WORKDIR_BASE    parent of the default WORKDIR (default: $HOME)
#   WORKDIR         scratch dir; must not exist, must not be under /tmp, must not contain . or ..
#                   components or the characters # & \ " or a newline
#                   (default: $WORKDIR_BASE/p2-verify-clean-<epoch>)
#   KEEP=1          keep WORKDIR (default: delete it at the end, after copying the evidence; only a
#                   WORKDIR created by this run whose last component is p2-verify-clean-* is deleted)
#   EVIDENCE        where the evidence goes (default: <this dir>/out-clean)
#   SRC_P2, SRC_FB  lean-p2 / fidelity-bridge source dirs (default: ../lean-p2, ../fidelity-bridge
#                   next to this script's directory)
#   ORIG_TC_PATH    TauCeti git source string in the copied lakefile.toml / lake-manifest.json files,
#                   rewritten to WORKDIR/tauceti-src (default: https://github.com/TauCetiProject/TauCeti,
#                   as in the released sources; the archived run rewrote the absolute path of the
#                   author's local clone, see evidence/PATH-NORMALIZATION.md)
#   BASELINE        directory with the reference run for the final comparison (run-audit.log,
#                   sha256.txt, nanoda/nanoda.log). Default: <this dir>/out if it holds an in-place
#                   run (scripts/run-audit.sh), else the released evidence <this dir>/evidence/in-place.
#                   A missing baseline file is reported as a warning; it does not fail the run.
#   USER_ELAN_HOME  a user-level elan whose v4.37.0-rc1 binaries are hash-compared with the fresh ones
#                   (default: $HOME/.elan; skipped with a note if absent). ELAN_HOME itself is always
#                   the fresh WORKDIR/elan.
#   STOP_AFTER_COPY=1 / STOP_AFTER_TOOLCHAIN=1  partial (dry) runs: stop after step 1 / step a,
#                   keeping WORKDIR; no build, no audit, no evidence copy.
# Resources: about 32 GB of disk in WORKDIR; network access to github.com (elan release, Lean
# toolchain, TauCeti + Mathlib + deps) and the Mathlib cache server.
# Every lake/lean command runs under `env -i` with HOME, XDG_CACHE_HOME, MATHLIB_CACHE_DIR and
# ELAN_HOME inside WORKDIR: no user-level elan, Lake cache, Mathlib cache or LAKE_* variable is used.
#
# The ONLY change to the copied sources: the TauCeti git source (ORIG_TC_PATH) in
# lean-p2/lakefile.toml, lean-p2/lake-manifest.json and fidelity-bridge/lake-manifest.json is
# rewritten to the path of the fresh GitHub clone WORKDIR/tauceti-src. Revisions (TauCeti, Mathlib
# and all deps) are NOT changed.
set -euo pipefail
V=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
SRC_P2=$(cd "${SRC_P2:-$V/../lean-p2}" && pwd); SRC_FB=$(cd "${SRC_FB:-$V/../fidelity-bridge}" && pwd)
WORKDIR_BASE=${WORKDIR_BASE:-$HOME}
WORKDIR=${WORKDIR:-$WORKDIR_BASE/p2-verify-clean-$(date +%s)}
EVIDENCE=${EVIDENCE:-$V/out-clean}; KEEP=${KEEP:-0}
if [ -z "${BASELINE:-}" ]; then
  if [ -f "$V/out/run-audit.log" ]; then BASELINE=$V/out; else BASELINE=$V/evidence/in-place; fi
fi
USER_ELAN_HOME=${USER_ELAN_HOME:-$HOME/.elan}
TAUCETI_URL=https://github.com/TauCetiProject/TauCeti
TAUCETI_REV=7b5e8b3fe214415f72518501b9849f00d27d83ab; TAUCETI_TREE=321cd64fdc393da03b2e6d67338035d67c86def3
ORIG_TC_PATH=${ORIG_TC_PATH:-https://github.com/TauCetiProject/TauCeti}
TOOLCHAIN=leanprover/lean4:v4.37.0-rc1
ELAN_VERSION=v4.4.0
ELAN_URL=https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz
# --- WORKDIR safety checks: the directory is created here (mkdir without -p, so it cannot pre-exist),
# and only a directory created here, with last component p2-verify-clean-*, is ever deleted.
case "$WORKDIR" in /*) ;; *) WORKDIR=$PWD/$WORKDIR;; esac
case "$WORKDIR" in *$'\n'*|*'#'*|*'&'*|*\\*|*'"'*) echo "WORKDIR contains an unsupported character"; exit 1;; esac
case "/$WORKDIR/" in */../*|*/./*) echo "WORKDIR must not contain . or .. components"; exit 1;; esac
case "$ORIG_TC_PATH" in ''|*$'\n'*) echo "ORIG_TC_PATH must be a non-empty single line"; exit 1;; esac
while [ "${WORKDIR%/}" != "$WORKDIR" ]; do WORKDIR=${WORKDIR%/}; done
[ -n "$WORKDIR" ] || { echo "refusing WORKDIR=/"; exit 1; }
[ ! -e "$WORKDIR" ] && [ ! -L "$WORKDIR" ] || { echo "WORKDIR $WORKDIR exists"; exit 1; }
case "$WORKDIR" in /tmp/*) echo "WORKDIR must not be under /tmp"; exit 1;; esac
mkdir -p "$(dirname "$WORKDIR")"; mkdir "$WORKDIR"; WORKDIR=$(cd -P "$WORKDIR" && pwd -P)
case "$WORKDIR" in /tmp/*) echo "WORKDIR must not be under /tmp"; rmdir "$WORKDIR"; exit 1;; esac
H=$WORKDIR/home; export ELAN_HOME=$WORKDIR/elan; LOGS=$WORKDIR/logs; OUT=$WORKDIR/out
TC=$ELAN_HOME/toolchains/leanprover--lean4---v4.37.0-rc1
mkdir -p "$H/.cache" "$LOGS" "$OUT"
log() { echo "[$(date -u +%FT%TZ)] $*" | tee -a "$LOGS/steps.log"; }
fail() { echo "FAIL: $*" | tee -a "$LOGS/steps.log"; exit 1; }
CLEAN=(env -i HOME="$H" XDG_CACHE_HOME="$H/.cache" MATHLIB_CACHE_DIR="$H/.cache/mathlib" ELAN_HOME="$ELAN_HOME"
       PATH="$TC/bin:$ELAN_HOME/bin:/usr/local/bin:/usr/bin:/bin" LANG=C.UTF-8)
timed() { local n=$1; shift; local t0=$SECONDS rc=0; "$@" > "$LOGS/$n.log" 2>&1 || rc=$?
  echo -e "$n\t$((SECONDS - t0))\t$rc" >> "$LOGS/timings.tsv"; log "$n: exit $rc, $((SECONDS - t0)) s"; return $rc; }
MSW='which is designed for use with the module system; consider adding `module` to the start of this file'
T0=$SECONDS
log "WORKDIR=$WORKDIR SRC_P2=$SRC_P2 SRC_FB=$SRC_FB"

log "== 0 fresh clone of TauCeti from GitHub"
timed 0-clone git clone -q "$TAUCETI_URL" "$WORKDIR/tauceti-src" || fail "clone"
git -C "$WORKDIR/tauceti-src" -c advice.detachedHead=false checkout -q "$TAUCETI_REV" || fail "checkout"
[ "$(git -C "$WORKDIR/tauceti-src" rev-parse HEAD)" = "$TAUCETI_REV" ] || fail "TauCeti HEAD"
[ "$(git -C "$WORKDIR/tauceti-src" rev-parse 'HEAD^{tree}')" = "$TAUCETI_TREE" ] || fail "TauCeti tree differs from the audited tree"
log "TauCeti HEAD $TAUCETI_REV, tree $TAUCETI_TREE (matches the audited local clone)"

log "== 1 fresh copy of the sources (no .lake)"
for p in lean-p2:"$SRC_P2" fidelity-bridge:"$SRC_FB"; do
  n=${p%%:*}; s=${p#*:}
  tar -C "$s" --exclude=./.lake -cf - . | tar -C "$WORKDIR" --one-top-level="$n" -xf -
  [ ! -e "$WORKDIR/$n/.lake" ] || fail "copy of $n has .lake"
done
# literal (not regex) replacement: escape the sed pattern and the replacement
ORIG_RE=$(printf '%s' "$ORIG_TC_PATH" | sed 's/[][\.*^$#/]/\\&/g')
NEW_RE=$(printf '%s' "$WORKDIR/tauceti-src" | sed 's/[\&#]/\\&/g')
for f in lean-p2/lakefile.toml lean-p2/lake-manifest.json fidelity-bridge/lake-manifest.json; do
  cp "$WORKDIR/$f" "$WORKDIR/$f.orig"
  sed -i "s#\"$ORIG_RE\"#\"$NEW_RE\"#" "$WORKDIR/$f"
  diff "$WORKDIR/$f.orig" "$WORKDIR/$f" | tee -a "$LOGS/url-rewrite.diff" || true
  [ "$(grep -cF "\"$WORKDIR/tauceti-src\"" "$WORKDIR/$f")" = 1 ] || fail "URL rewrite in $f (check ORIG_TC_PATH)"
  rm -f -- "${WORKDIR:?}/${f:?}.orig"
done
grep -q "rev = \"$TAUCETI_REV\"" "$WORKDIR/lean-p2/lakefile.toml" || fail "TauCeti pin"
[ -z "${STOP_AFTER_COPY:-}" ] || { log "STOP_AFTER_COPY set: stopping after step 1 (WORKDIR kept)"; exit 0; }

log "== a fresh elan + $TOOLCHAIN"
mkdir -p "$WORKDIR/elan-dl"
timed a-elan-download curl -fsSL -o "$WORKDIR/elan-dl/elan.tar.gz" "$ELAN_URL" || fail "elan download"
sha256sum "$WORKDIR/elan-dl/elan.tar.gz" | tee "$OUT/../elan-tarball.sha256"
tar -C "$WORKDIR/elan-dl" -xzf "$WORKDIR/elan-dl/elan.tar.gz"
env -i HOME="$H" ELAN_HOME="$ELAN_HOME" PATH=/usr/bin:/bin "$WORKDIR/elan-dl/elan-init" -y --no-modify-path --default-toolchain none > "$LOGS/a-elan-init.log" 2>&1 || fail "elan-init"
timed a-toolchain env -i HOME="$H" ELAN_HOME="$ELAN_HOME" PATH=/usr/bin:/bin "$ELAN_HOME/bin/elan" toolchain install "$TOOLCHAIN" || fail "toolchain"
"$TC/bin/lean" --version | tee -a "$LOGS/steps.log"
for b in nanoda_bin leanexport lean lake; do [ -x "$TC/bin/$b" ] || fail "$b missing from toolchain"; done
[ -z "${STOP_AFTER_TOOLCHAIN:-}" ] || { log "STOP_AFTER_TOOLCHAIN set: stopping after step a (WORKDIR kept)"; exit 0; }

log "== b lake exe cache get + build (both Lake roots)"
for n in lean-p2 fidelity-bridge; do
  ( cd "$WORKDIR/$n" && timed "b-$n-cache-get" "${CLEAN[@]}" "$TC/bin/lake" exe cache get ) || fail "cache get $n"
  tail -n 2 "$LOGS/b-$n-cache-get.log"
done
( cd "$WORKDIR/lean-p2" && timed b-lean-p2-build /bin/bash -c "$(printf '%q ' "${CLEAN[@]}") '$TC/bin/lake' build P2 2>&1 | LC_ALL=C grep -vF '$MSW'; exit \${PIPESTATUS[0]}" ) || { tail -n 30 "$LOGS/b-lean-p2-build.log"; fail "build lean-p2"; }
( cd "$WORKDIR/fidelity-bridge" && timed b-fb-build /bin/bash -c "$(printf '%q ' "${CLEAN[@]}") '$TC/bin/lake' build P2FidelityA P2FidelityB FidelityBridge FidelityBridge.Corollaries 2>&1 | LC_ALL=C grep -vF '$MSW'; exit \${PIPESTATUS[0]}" ) || { tail -n 30 "$LOGS/b-fb-build.log"; fail "build fidelity-bridge"; }
grep -h "^Build completed" "$LOGS/b-lean-p2-build.log" "$LOGS/b-fb-build.log"
! grep -hE "declaration uses .sorry.|error:" "$LOGS/b-lean-p2-build.log" "$LOGS/b-fb-build.log" || fail "sorry/error in fresh build"
log "TauCeti modules compiled from source in the fresh build: $(grep -hcE 'Built TauCeti\.' "$LOGS/b-lean-p2-build.log") (lean-p2 root), $(grep -hcE 'Built TauCeti\.' "$LOGS/b-fb-build.log") (fidelity-bridge root)"
log "P2 / bridge modules compiled: $(grep -hcE 'Built P2\.|Built P2 ' "$LOGS/b-lean-p2-build.log") / $(grep -hcE 'Built (FidelityBridge|P2FidelityA|P2FidelityB)' "$LOGS/b-fb-build.log")"

log "== c audit (scripts/run-audit.sh on the fresh tree)"
timed c-run-audit "${CLEAN[@]}" P2DIR="$WORKDIR/lean-p2" FB="$WORKDIR/fidelity-bridge" OUT="$OUT" TC="$TC" \
  /bin/bash "$V/scripts/run-audit.sh" || { tail -n 40 "$LOGS/c-run-audit.log"; fail "run-audit on the fresh tree"; }
tail -n 1 "$LOGS/c-run-audit.log"

# The comparison is informational: the pass/fail verdict of the reproduction is that of steps 0-c.
# Missing baseline files are reported as warnings; they never abort the run.
firsthash() { local k=$1 f h; shift; for f in "$@"; do [ -f "$f" ] || continue
  h=$(grep -h "^$k" "$f" 2>/dev/null | head -n 1 | grep -oE '[0-9a-f]{40,64}' | tail -n 1 || true)
  [ -z "$h" ] || { echo "$h"; return 0; }; done; return 0; }
log "== h comparison with the baseline run ($BASELINE)"
{
  for f in run-audit.log sha256.txt nanoda/nanoda.log; do
    [ -f "$BASELINE/$f" ] || echo "WARNING: baseline file $BASELINE/$f is missing (items that need it show n/a)"
  done
  for k in "export:" "lean-p2 library sources" "fidelity-bridge sources" "TauCeti tree"; do
    a=$(firsthash "$k" "$LOGS/c-run-audit.log" "$OUT/sha256.txt")
    b=$(firsthash "$k" "$BASELINE/run-audit.log" "$BASELINE/sha256.txt")
    if [ -z "$b" ]; then v="BASELINE MISSING (warning)"; elif [ "$a" = "$b" ]; then v=SAME; else v=DIFFERENT; fi
    echo "$k clean=${a:-n/a} in-place=${b:-n/a} $v"
  done
  echo "nanoda (clean): $(grep -h '^Checked' "$OUT/nanoda/nanoda.log" 2>/dev/null || true)"
  echo "nanoda (in-place): $(grep -h '^Checked' "$BASELINE/nanoda/nanoda.log" 2>/dev/null || echo 'n/a (baseline missing)')"
  for f in "$TC/bin/lean" "$TC/bin/nanoda_bin" "$TC/bin/leanexport"; do
    u="$USER_ELAN_HOME/toolchains/leanprover--lean4---v4.37.0-rc1/bin/$(basename "$f")"
    if [ -f "$u" ]; then uh=$(sha256sum < "$u" | cut -d' ' -f1); else uh="n/a (no user-level toolchain under USER_ELAN_HOME; skipped)"; fi
    echo "$(basename "$f"): fresh $(sha256sum < "$f" | cut -d' ' -f1) user-toolchain $uh"
  done
} | tee "$LOGS/compare.txt" || true
log "total wall time: $((SECONDS - T0)) s"

log "== s evidence -> $EVIDENCE"
mkdir -p "$EVIDENCE"
cp -a "$LOGS" "$EVIDENCE/logs"
(cd "$OUT" && find . -type f ! -name '*.ndjson' ! -name '*.olean' -print0 | tar --null -T - -cf - ) | tar -C "$EVIDENCE" --one-top-level=out -xf -
cp "$WORKDIR/elan-tarball.sha256" "$EVIDENCE/" 2>/dev/null || true
echo "$WORKDIR" > "$EVIDENCE/workdir.txt"
if [ "$KEEP" != 1 ]; then
  case "$WORKDIR" in
    /|/tmp/*|"$HOME"|"$V"|"$V"/*|"$SRC_P2"|"$SRC_P2"/*|"$SRC_FB"|"$SRC_FB"/*)
      echo "WORKDIR $WORKDIR is a protected location: NOT deleted";;
    /?*/p2-verify-clean-*|/p2-verify-clean-*)
      case "${WORKDIR##*/}" in
        p2-verify-clean-*) chmod -R u+w "$WORKDIR"; rm -rf -- "${WORKDIR:?}"; echo "deleted $WORKDIR";;
        *) echo "WORKDIR not of the form */p2-verify-clean-*: NOT deleted";;
      esac;;
    *) echo "WORKDIR not of the form */p2-verify-clean-*: NOT deleted";;
  esac
fi
echo "== CLEAN-ROOM REPRODUCTION PASSED"
