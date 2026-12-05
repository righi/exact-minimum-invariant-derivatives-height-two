# P2 Lean formalization: P1-standard verification (2026-12-03)

**Result: all checks passed, both in place and in a clean-room rebuild.** No trust problem was found.

Scope:
- `lean-p2`: library `P2`.
- `fidelity-bridge`: libraries `P2FidelityA`, `P2FidelityB`, `FidelityBridge`, plus the new file `FidelityBridge/Corollaries.lean`.

Tooling:
- Copied from `tauceti-audit/` (see `evidence/tauceti-audit/REPORT.md`) and the P1 `verification/` and adapted. The originals are untouched. ("P1", as in the paper, denotes the verification protocol of an earlier, separate Lean formalization by the same author; that project is not part of this archive.)
- No pin was changed, nothing was written into `tauceti-src/`, and nothing was published.

**Pins:**
- Lean v4.37.0-rc1 (commit 0b77e129…).
- TauCeti 7b5e8b3fe214415f72518501b9849f00d27d83ab (tree 321cd64fdc393da03b2e6d67338035d67c86def3).
- Mathlib 9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52.
- lean4export 3.1.0, nanoda_bin 0.4.31.
- The tauceti-src git remote is `https://github.com/TauCetiProject/TauCeti`.

## Files

| file | role |
|---|---|
| `AuditLib.lean` | Closure audit code (`fullClosure` is the P1 / TauCeti-audit code verbatim). Changes: P2 roots, a package split that adds P2 and the fidelity bridge, the statement of each root printed, and library scans of every imported P2, bridge and TauCeti module. |
| `Audit.lean` | `import AuditLib P2 FidelityBridge FidelityBridge.Corollaries` and `#p2ClosureAudit`. |
| `ExportRoots.lean` | The module that lean4export reads (imports the same three). |
| `CorollariesAxioms.lean` | `#check`, `#print axioms` and `#print` of the new corollaries and the A/B statements they refer to. |
| `scripts/run-audit.sh` | The audit (steps 0, b, c, d, d2, e, n, h). It works in place or on any tree via `P2DIR`, `FB`, `OUT`, `TC`. |
| `scripts/controls.sh` | Negative controls. |
| `scripts/leanscan.py`, `scripts/nanoda_cfg.sh` | Verbatim copies from `tauceti-audit/scripts/`. `nanoda_cfg.sh` is P1's hard-error configuration. |
| `reproduce-clean.sh` | The clean-room reproduction. |
| `out/` | In-place run: `run-audit.log`, `audit-clean.log`, `closure/*.tsv`, `export/p2.ndjson` (212 MB), `nanoda/`, `control/`, `axioms/`, `sha256.txt`. |
| `out-clean/`, `out-clean.log` | Clean-room evidence: logs, timings, compare.txt, and its `out/` without the .ndjson and .olean files. |

## 1. Closure audit (14 roots)

The roots fall into three groups:
- **P2:** `theorem1Honda`, `mainStatement_honda`, `mainStatement_honda_padicInt`, `theorem2`, `theorem3`.
- **Existing bridge theorems:** `A_general_iff`, `B_general_iff`, `A_katzMinQuestion_Honda_Zp`, `B_Q_Honda`.
- **New corollaries:** `A_katzMinQuestion_general_proved`, `B_Q_general_proved`, `A_katzMinQuestion_W_proved`, `B_Q_proved`, `B_Q_Zp_proved`.

For **every** root:
- The axioms in the closure are exactly `[Classical.choice, Quot.sound, propext]`.
- The forbidden constants list is empty: no `sorryAx`, no `Lean.ofReduceBool` or `ofReduceNat`, no `reduceBool` or `reduceNat`, no `trustCompiler`.
- There are 0 partial and 0 unsafe constants.
- Every `@[extern]`, `@[implemented_by]` or opaque constant in the closure comes from core. The list of such constants outside core is `[]`.
- No module lies outside core, Mathlib (and its dependencies), TauCeti, P2 or the bridge.

| root | closure | P2 | bridge | TauCeti | Mathlib | core |
|---|---|---|---|---|---|---|
| P2.theorem1Honda | 22215 | 211 | – | 316 | 15169 | 6379 |
| P2.mainStatement_honda | 22229 | 224 | – | 316 | 15170 | 6379 |
| P2.mainStatement_honda_padicInt | 25468 | 226 | – | 316 | 18115 | 6671 |
| P2.theorem2 | 19776 | 238 | – | 133 | 13510 | 5757 |
| P2.theorem3 | 31694 | 272 | – | 1492 | 22917 | 6868 |
| A_general_iff | 16838 | 22 | 59 | 7 | 10522 | 6096 |
| B_general_iff | 17116 | 23 | 65 | 0 | 10789 | 6107 |
| A_katzMinQuestion_Honda_Zp | 26054 | 230 | 53 | 326 | 18618 | 6687 |
| B_Q_Honda | 25733 | 231 | 59 | 326 | 18287 | 6690 |
| A_katzMinQuestion_general_proved | 31790 | 276 | 60 | 1492 | 22930 | 6887 |
| B_Q_general_proved | 31810 | 277 | 66 | 1492 | 22946 | 6884 |

The remaining three roots (A_katzMinQuestion_W_proved, B_Q_proved, B_Q_Zp_proved) have closures of 33043, 33108 and 32381 constants. Per-root splits for all 14 are in `out/audit-clean.log`, and the full listings are in `out/closure/closure-*.tsv`.

**Union closure of the 14 roots: 34094 constants.** The split is:
- Mathlib 24924
- core 7019
- TauCeti 1518 (in 84 modules)
- P2 317 (18 modules)
- fidelity bridge 168 (10 modules)
- Batteries 147
- Aesop 1

Its axioms are `[Classical.choice, Quot.sound, propext]`, and it contains no forbidden constants.

**Library scans.** These cover every declaration of every imported module, not only those in the closures.

| library | modules | declarations |
|---|---|---|
| P2 | 19 | 347 |
| fidelity bridge | 12 | 306 |
| TauCeti | 216 | 6976 |

Results for each library:
- Axiom declarations: `[]`.
- sorryAx users: `[]`.
- native_decide users: `[]`.
- Unsafe, opaque, `@[extern]` and `@[implemented_by]` declarations: 0 each.
- The closure of all declarations has only the 3 standard axioms, with no sorryAx and no native_decide.
- The only `partial` declarations are compiler-generated `._unsafe_rec` auxiliaries, which no kernel closure contains: `P2.hzMu._unsafe_rec`, `P2FidelityA.mulSeries._unsafe_rec` and `Nat.lah._unsafe_rec`. The script fails if any other `partial` declaration appears.

**Statements, as printed by the audit:**
- `P2.theorem1Honda : ∀ p, P2.Theorem1HondaSpec p`
- `P2.mainStatement_honda : ∀ p (hp : p.Prime) (R : Type) [CommRing R], P2.IsZpLocal p R → (∀ x : R, ↑p * x = 0 → x = 0) → ¬IsUnit ↑p → P2.MainStatement p (TauCeti.hondaFormalGroup p 2 R)`
- `P2.mainStatement_honda_padicInt : ∀ p [Fact p.Prime], P2.MainStatement p (TauCeti.hondaFormalGroup p 2 ℤ_[p])`
- `P2.theorem2 : ∀ p, P2.Theorem2Spec p`
- `P2.theorem3 : ∀ p, P2.Theorem3Spec p`
- `A_general_iff : ∀ p, KatzMinQuestion_general p ↔ Theorem3Spec p`
- `B_general_iff : ∀ p, p.Prime → (Q_general p ↔ Theorem3Spec p)`
- `A_katzMinQuestion_Honda_Zp : ∀ p [Fact p.Prime], KatzMinQuestion_Honda_Zp p`
- `B_Q_Honda : ∀ p [Fact p.Prime], Q_Honda p`

**Re-run of the projects' own axiom files:**
- `lean-p2/AxiomAudit.lean`: 59 of 59 lines show exactly the 3 axioms.
- `fidelity-bridge/AxiomAudit.lean`: 107 lines. 106 show the 3 axioms; `span_ne_top_iff` shows `[propext, Quot.sound]`.
- Both output sets reproduce the stored `axiom-audit.log` files exactly.

## 2. Source scan (`leanscan.py`)

The scan covers 33 files: all of `P2/` and `P2.lean`, plus `FidelityBridge/` (including Corollaries.lean), `FidelityBridge.lean`, `P2FidelityA*` and `P2FidelityB*`. Output: `# 0 hit(s) in code, 33 file(s) scanned`. There are 0 `set_option` lines.

`P2WIP/` contains a `sorry`, as expected. It is excluded from the scan for these reasons:
- It is not a default target.
- No scanned file imports it. The script checks this; the only mention is in a comment in `P2/Statements/Basic.lean`.
- No closure contains it: the closure audit would show sorryAx.

## 3. lean4export + nanoda (hard error)

- **Export:** `leanexport ExportRoots -- <14 roots>` produced 4163059 lines.
- **Export sha256:** `a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985`.
- **nanoda_bin** (permitted axioms are the 3 standard ones, `unpermitted_axiom_hard_error: true`): **`Checked 34684 declarations with no errors`**.
- All 14 roots appear in nanoda's pretty-printed output.

**Negative controls.** The scratch module `NegControl` contains `axiom bogus : False`. From it, `uses_bogus : P2.Theorem3Spec 2` is proved, and `uses_sorry : P2FidelityB.Q_general 4 := sorry` is added. Every check rejects it:
- **Compiler:** exactly 1 `declaration uses 'sorry'` warning.
- **Scan:** 2 hits, the axiom on line 5 and the sorry on line 10. The comments are not reported.
- **Closure audit:** unpermitted axioms `[bogus]`, and sorryAx is in the closure of `uses_sorry`. The library scan reports `axiom declarations: [bogus]`.
- **nanoda on the `uses_bogus` export** (sha256 2d302305…, 1338337 lines): exit 1, `Error: export file declares unpermitted axiom "bogus"`.
- **nanoda on the `uses_sorry` export** (sha256 e5aa7506…, 1458132 lines): exit 1, `Error: export file declares unpermitted axiom "sorryAx"`.

## 4. New corollaries (`fidelity-bridge/FidelityBridge/Corollaries.lean`, new file, sha256 37173b30…f9)

Each corollary follows from `P2.theorem3` through the existing bridge lemmas. No existing file was edited.

| theorem | statement | via |
|---|---|---|
| `A_katzMinQuestion_general_proved` | `∀ p, P2FidelityA.KatzMinQuestion_general.{0} p` | `A_general_iff` |
| `B_Q_general_proved` | `∀ p, p.Prime → P2FidelityB.Q_general p` | `B_general_iff` |
| `A_katzMinQuestion_W_proved` | `∀ p [Fact p.Prime], P2FidelityA.KatzMinQuestion_W.{0} p` | `theorem3Spec_imp_A_W` |
| `B_Q_proved` | `∀ p [Fact p.Prime], P2FidelityB.Q p` | `theorem3Spec_imp_B_Q` |
| `B_Q_Zp_proved` (extra) | `∀ p [Fact p.Prime], P2FidelityB.Q_Zp p` | `theorem3Spec_imp_B_Q_Zp` |

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all five. They are also covered by the closure audit, by nanoda and by the clean-room run.

Two limits apply:
- A's statements are proved at universe 0 only.
- B's `Q_general` at composite `p` is **not** covered, because B's statement has no primality hypothesis (see `B_ringHyp_four`).

## 5. Clean-room reproduction (`reproduce-clean.sh`): ran and passed

**Setup:**
- Fresh workdir `<VERIFY_DIR>`, on the same filesystem. It was deleted afterwards.
- `git clone https://github.com/TauCetiProject/TauCeti` and checkout of 7b5e8b3. HEAD and tree match the audited clone.
- Fresh tar copies of `lean-p2` and `fidelity-bridge`, without `.lake`.

**The only source change in the copy:** the TauCeti git path in `lean-p2/lakefile.toml`, `lean-p2/lake-manifest.json` and `fidelity-bridge/lake-manifest.json` was rewritten from `<RESEARCH_ROOT>/tauceti-src` (the absolute path of the author's local TauCeti clone; see `evidence/PATH-NORMALIZATION.md`) to `<workdir>/tauceti-src`, the fresh GitHub clone. The diff is in `out-clean/logs/url-rewrite.diff`. No revision changed.

**Environment and build:**
- Fresh elan v4.4.0 (tarball sha256 0e8250aa…32e2) and a fresh install of v4.37.0-rc1.
- Every step ran under `env -i`, with a fresh HOME, XDG_CACHE_HOME and MATHLIB_CACHE_DIR.
- `lake exe cache get` and `lake build` ran in both Lake roots.
- **216 TauCeti modules were compiled from source**, along with the 19 P2 modules and the 14 bridge modules.
- The fresh build logs contain no `sorry` warning and no error.
- `run-audit.sh` then ran on the fresh tree: `== ALL CHECKS PASSED`.

**Comparison with the in-place run (`out-clean/logs/compare.txt`):**

| item | match |
|---|---|
| export sha256 a43f9f9c… | SAME |
| lean-p2 source hash ce45cf15… | SAME |
| bridge source hash 03c9d036… | SAME |
| TauCeti tree 321cd64f… | SAME |
| nanoda: `Checked 34684 declarations with no errors` | in both runs |
| `lean`, `nanoda_bin`, `leanexport` binaries | identical between the fresh toolchain and the user's toolchain |

**Timings:** 645 s in total.

| step | time |
|---|---|
| clone | 91 s |
| toolchain | 65 s |
| cache get (lean-p2 root) | 114 s |
| cache get (fidelity-bridge root) | 86 s |
| build (lean-p2) | 77 s |
| build (fidelity-bridge) | 95 s |
| audit | 115 s |

To rerun, for example on a build server: `bash reproduce-clean.sh 2>&1 | tee out-clean.log`. Options:
- `WORKDIR=...` sets the workdir. It must not exist and must not be under /tmp.
- `KEEP=1` keeps the workdir.
- The other parameters (`WORKDIR_BASE`, `EVIDENCE`, `SRC_P2`, `SRC_FB`, `ORIG_TC_PATH`, `BASELINE`, `USER_ELAN_HOME`, `STOP_AFTER_COPY`, `STOP_AFTER_TOOLCHAIN`) are documented in the script header and in the top-level `README.md`. The script in this repository is a portable revision of the script that was run (whose sha256 is listed below); the differences are listed in `evidence/PATH-NORMALIZATION.md` and do not change the build or audit steps.

In-place audit: `bash scripts/run-audit.sh 2>&1 | tee out/run-audit.log` (about 2 min).

## sha256 (in place, `out/sha256.txt`)

```
a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985  out/export/p2.ndjson
5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe  $TC/bin/nanoda_bin
d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490  $TC/bin/lean
2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429  $TC/bin/lake
4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542  $TC/bin/leanexport
5ec16eaf15dec017177f8a5bb7e496588101fea78c45171729fee99d1a857fcd  $TC/lib/lean/libleanshared.so
a1797403512f9ac8ad1d6a008c2890cfd0dd2c285f4b1894924f1693a0abc7f4  AuditLib.lean
19c8c5cb721088679a643e1bb89b58b9012c46b7abcbae860e59deb830df3eea  Audit.lean
6a46be01fa92dfa3c2bbceebd1efd5b791c8822eb0dfa8c532755a88f8a367f5  ExportRoots.lean
83a17ea693947fb00b5c9e57f409e9e97c2fd2f1317c5ef4a6f1fc42e732a19e  CorollariesAxioms.lean
0ac9b80717d97acd6b77b9582c7d7ccb1fb47fe719dace665757ba68287fb632  scripts/leanscan.py
589f4c24d2d38c9498e0e15810c36067a2908820f6ee8d3099e5dbed7090f10f  scripts/controls.sh
9053dc49edd03a1f431d4c52eea4f16712ce7ea9b5faaaa4d15b1bfa45e26c85  scripts/run-audit.sh
aca78edf1bc10c4f8a5b433a72a011502acf86529a6604a7d25d0cb70cae8e48  scripts/nanoda_cfg.sh
aa7f4414de05f27e05509f877397b97dad2e9ec5aee6213d7de59c53760367b6  reproduce-clean.sh
b6cb999e17ed3e3e075754eb65c13603531de7cc12e93e8527455c2475336af1  lean-p2/lakefile.toml
cb7c736cdc2ed31b935ff08588bcc419edd628ee45e1ae346dad4333e8cfe175  lean-p2/lake-manifest.json
009f0151bf5842e563fa1e048570fef0d4bc8d7bd4e3c0816f38ba9a5202dfb2  fidelity-bridge/lakefile.toml
3a4a4c63b04abbfe0177f370c51e0870aa3503905188d0e5b09030198b35cf63  fidelity-bridge/lake-manifest.json
37173b307e8a4754fb49d9a1f0e53c3620c91bb0a810616d094179800ae375f9  fidelity-bridge/FidelityBridge/Corollaries.lean
TauCeti tree: 321cd64fdc393da03b2e6d67338035d67c86def3
lean-p2 sources P2/ + P2.lean (sha256 of sorted per-file sha256 list): ce45cf155753ab4f8809cfe1136854e69bf923ebb23fae1d5ad41e3ac6ca940f
fidelity-bridge sources (same method): 03c9d03638e0c8ca9c12865103e684108edc4a8dc9706e4a132e61b8e5fc8e4c
```

**Note (5 December 2026, after the archived runs).** The comments in the first lines of `AuditLib.lean`, `scripts/controls.sh`, `scripts/run-audit.sh` and `scripts/nanoda_cfg.sh` were later edited (comment-only edits, no code change; see `evidence/PATH-NORMALIZATION.md`, section 6). The sha256 values of these four files quoted above, and in the evidence logs, are those of the originals that were run; the current files have the new hashes listed there.

The clean run's `sha256.txt` differs only in `nanoda.json` (absolute paths) and the three files that contain the rewritten TauCeti path.

## Notes

- **Lake log noise.** Lake re-prints the harmless warning "imports `Mathlib` … designed for use with the module system" of every upstream module at every downstream job. The growth is quadratic: an unfiltered replay log of the bridge was 6.5 GB and has been deleted. The scripts drop only that exact fixed string (`grep -vF`); everything else is kept.
- **Explicit toolchain binaries.** The scripts call `$TC/bin/lake` and `$TC/bin/lean` explicitly. `lean-verify/` has no `lean-toolchain`, and the elan default is v4.36.0, which gives "incompatible header" errors.

## Not checked

- **Statement fidelity** (whether `Theorem1HondaSpec`, `Theorem2Spec`, `Theorem3Spec` and `MainStatement` match the paper) is not re-reviewed here. This run only prints the statements. Fidelity against A and B is the job of the fidelity bridge, and that bridge does **not** cover `Theorem2Spec` (see the bridge report).
- **Second kernel.** nanoda is the only one. lean4lean, leanchecker and leanchecker-paranoid are in the toolchain but were not run.
- **Mathlib and core sources** were not scanned. They are covered only by the closure audit and nanoda.
- **TauCeti sources** were not re-scanned here. They are covered by the closure audit, by this run's library scan of the 216 imported modules, and by the earlier `tauceti-audit/`.
- **Mathlib oleans** came from the Mathlib cache (`lake exe cache get`) and were not rebuilt from source. nanoda re-checks the exported Mathlib declarations in the closure.
- **The verification tooling** was used from `lean-verify/` in the clean run, not re-copied from an independent location. The elan tarball's signature was not checked; only its sha256 was recorded.
- **Determinism.** The export was compared between the in-place and clean runs (identical), but the same oleans were not exported twice.
- **`P2WIP`** is outside scope. It contains `sorry` and is not imported.
