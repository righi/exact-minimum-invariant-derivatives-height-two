# Verification record for this repository

This file has the following parts:
- **Version 3.5 re-check (5 December 2026).** No Lean file changed in v3.5; the checks below confirm that the evidence still matches.
- **Release copy.** What changed between the audited tree and this repository, and the hashes that let you check it. Written 3 December 2026.
- **Rebuild of the repository copy.** A rebuild and full audit of a fresh clone of this repository, for draft v3.4 (3 December 2026).
- **Clean-room rebuild of the repository copy, with Mathlib from source.** A fresh clone at commit 362e271 (draft v3.4), fresh elan and toolchain, empty environment (3 December 2026). Summarised below; full report in `evidence/CLEANROOM-v3.4.md`.
- **The Lean verification report.** `lean/lean-verify/VERIFICATION.md`, reproduced unchanged.

Scope: the Lean verification covers only the statements listed in `SCOPE.md`. **The manuscript as a whole is not formally verified.**

## Version 3.5 re-check (5 December 2026)

Version 3.5 changes only the paper's text (attribution, dating, the AI-use statement) and the repository's documentation. No Lean source, Lake file, audit script or evidence file was changed, so the Lean build and audit were **not** rerun. The following were re-checked by an AI agent with scripts:

- Lean source hashes, recomputed with the audit's own `srchash` method (`lean/lean-verify/scripts/run-audit.sh`, step (h)): `lean/lean-p2` `P2/` + `P2.lean` = `ce45cf155753ab4f8809cfe1136854e69bf923ebb23fae1d5ad41e3ac6ca940f`; `lean/fidelity-bridge` sources = `03c9d03638e0c8ca9c12865103e684108edc4a8dc9706e4a132e61b8e5fc8e4c`; `FidelityBridge/Corollaries.lean` = `37173b30…75f9`; the four Lake files as in the table below. All identical to the audited values.
- Evidence logs: every `nanoda` result in `lean/lean-verify/evidence/` reads `Checked 34684 declarations with no errors`, every audit log ends `== ALL CHECKS PASSED`, and every recorded export hash is `a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985`.
- `lean-p2/axiom-audit.log`: every listed declaration, including `P2.theorem1Honda`, `P2.theorem2` and `P2.theorem3`, depends on exactly `[propext, Classical.choice, Quot.sound]`.
- Pinned dependencies exist on GitHub: TauCeti `7b5e8b3fe214415f72518501b9849f00d27d83ab` (tree `321cd64fdc393da03b2e6d67338035d67c86def3`, committed 2026-12-03T04:29:56Z) and Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` (2026-11-30T14:06:34Z).
- Lean declaration names cited in the paper and in `SCOPE.md` for the three theorems (`theorem1Honda`, `Theorem1HondaSpec`, `theorem2`, `Theorem2Spec`, `theorem3`, `Theorem3Spec`, `typicalizationHyp`, `theorem3_of_typicalization`, `mainStatement_of_smul`, `keyLemma`, `lower_bound`, `a2_eq_A`, `B_Q_Honda`, `A_katzMinQuestion_W_proved`, among others) are present in the sources. `Theorem3Spec` states only the exact minimum (lower bound for all f, and existence of some f with valuation exactly A(n)); it names no witness.
- The computations package: `bash run_all.sh` in a scratch copy gave `ALL CHECKS PASSED` under Python 3.14.4, and `sha256sum -c SHA256SUMS` passed.

## Release copy (3 December 2026)

**Lean sources are byte-identical to the audited ones.** They were recomputed here with the audit's own method (`LC_ALL=C sort` of the per-file sha256 list, then sha256):

| tree | hash in this repository | audited hash |
|---|---|---|
| `lean/lean-p2`: `P2/` and `P2.lean` | `ce45cf155753ab4f8809cfe1136854e69bf923ebb23fae1d5ad41e3ac6ca940f` | same |
| `lean/fidelity-bridge` sources | `03c9d03638e0c8ca9c12865103e684108edc4a8dc9706e4a132e61b8e5fc8e4c` | same |
| `FidelityBridge/Corollaries.lean` | `37173b307e8a4754fb49d9a1f0e53c3620c91bb0a810616d094179800ae375f9` | same |

**Configuration changes.** The only edit is to the TauCeti git source. It was changed from the local read-only clone used in the audit to `https://github.com/TauCetiProject/TauCeti`. The revision is unchanged at `7b5e8b3fe214415f72518501b9849f00d27d83ab`, tree `321cd64f…`, the same tree the clean-room run cloned from GitHub. The edit touches three files:

| file | sha256 in this repository | audited sha256 |
|---|---|---|
| `lean/lean-p2/lakefile.toml` (URL and comment) | `9808532383d3efd255252e10c3a03a183886490cea6b8a7d8abbbe66e921cb9b` | `b6cb999e…2dfb2` |
| `lean/lean-p2/lake-manifest.json` (URL) | `67cf5d7345a1ceb4919cf1e23cd07485cebc0f948948c37b524b837ccc22a40f` | `cb7c736c…e175` |
| `lean/fidelity-bridge/lake-manifest.json` (URL) | `fcb8b5af0fc8daf48e56479cc21882dcb7d6a7757eda7594e5f83fd8b271903a` | `3a4a4c63…5cf63` |
| `lean/fidelity-bridge/lakefile.toml` (unchanged) | `009f0151bf5842e563fa1e048570fef0d4bc8d7bd4e3c0816f38ba9a5202dfb2` | same |

**Not committed.** Build artefacts (`.lake/`) are not in the repository. The 381 MB in-place output directory is not committed either: the 212 MB export, the closure listings, the negative-control exports and the oleans. The export's sha256 is `a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985`, from the in-place run, identical in the clean-room run. The logs, the axiom outputs, the nanoda result and `sha256.txt` of both runs are in `lean/lean-verify/evidence/`.

**Not re-run for the v3.3 release.** At v3.3 the Lean build and audit were not rerun on the repository copy. They were rerun for v3.4; see "Rebuild of the repository copy" below.

**Re-run for the v3.3 release.**
- The computations package: `bash run_all.sh` gave ALL CHECKS PASSED (289 checks). Its `SHA256SUMS` is identical, and the outputs differ only in timings.
- `evidence/referee4/check_r4.py`: for Remark 4.3 it gave 93 orders at p = 2 and 0 at p = 3.
- The LaTeX build: `latexmk -pdf main.tex` gave 0 LaTeX warnings and 0 overfull or underfull boxes.


## Rebuild of the repository copy (draft v3.4, 3 December 2026)

**Result: the full audit passed on a fresh clone of this repository, and the export hash is identical to the audited one.**

**Setup.**
- Fresh clone: `gh repo clone <WORKING_REPO>` (the author's earlier private working repository, from which this repository was derived; see `evidence/PATH-NORMALIZATION.md`) into a new directory outside the working tree, at commit `2b2018f6f814dcabbc3d626550f78b8e85755d45` (the v3.3 release commit; the Lean files are unchanged in v3.4).
- No `.lake` directories were copied. TauCeti, Mathlib and the other dependencies were fetched by Lake from the URLs and revisions in the committed `lake-manifest.json` files (TauCeti from GitHub).
- Caches reused: the user's elan toolchain v4.37.0-rc1 (binary hashes below are identical to the audited ones) and the user's Mathlib olean cache (`lake exe cache get`). This is therefore **not** a clean-room run in the sense of §5 below (no fresh toolchain, no `env -i`); it is a rebuild of the repository copy with the committed pins.
- `lake build P2` in `lean/lean-p2` and `lake build P2FidelityA P2FidelityB FidelityBridge FidelityBridge.Corollaries` in `lean/fidelity-bridge`: TauCeti (216 modules), P2 and the bridge (14 modules) were compiled from source in each Lake root; Mathlib came from the cache. Both builds report `Build completed successfully`, with no `sorry` warning and no error.
- `scripts/run-audit.sh` with `P2DIR`, `FB`, `OUT` pointing at the clone, run from `lean/lean-verify/`: steps 0, b, c, d, d2, e, n and h. (A first attempt run from another directory stopped at step d because Lean requires the compiled file to lie under the current directory; the rerun from `lean/lean-verify/` passed.) Times: clone 2 s, cache get 138 s + 137 s, builds 96 s + 123 s, audit 129 s.

**Dependency pinning.**
- Step 0: in both Lake roots TauCeti is at `7b5e8b3fe214415f72518501b9849f00d27d83ab` (remote `https://github.com/TauCetiProject/TauCeti`, 0 tracked-tree changes) and Mathlib at `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`.
- Every package checked out under `.lake/packages` is at the revision of the committed manifest, and the manifests' revisions are identical to those of the audited manifests (10 packages in `lean-p2`, 11 in `fidelity-bridge`; only the TauCeti URL differs): aesop 637fdbb8, batteries 3b21c695, Cli c830de39, importGraph cf947504, LeanSearchClient 146200e1, mathlib 9a422c5b, plausible 0d8633ef, proofwidgets 197b8bdf, Qq ad0c9f87, TauCeti 7b5e8b3f.

**Audit results (identical to the audited run).**
- Closure audit of the 14 roots: axioms exactly `[Classical.choice, Quot.sound, propext]` for every root; no forbidden constants; union closure 34094 constants (Mathlib 24924, core 7019, TauCeti 1518, P2 317, bridge 168, Batteries 147, Aesop 1).
- `#print axioms`: `lean-p2/AxiomAudit.lean` 59 of 59 lines with exactly the three standard axioms; `fidelity-bridge/AxiomAudit.lean` 106 of 107 (the 107th, `span_ne_top_iff`, shows `[propext, Quot.sound]`); both reproduce the stored logs exactly. In addition, `#print axioms` on all 63 declarations named in SCOPE.md and §9.1 gives exactly `[propext, Classical.choice, Quot.sound]` (`evidence/repo-rebuild-v3.4/scope/`).
- Source scan: 0 hits in 33 files, 0 `set_option` lines.
- Independent kernel: a fresh `lean4export` of the 14 roots from the rebuilt oleans, 4163059 lines, **sha256 `a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985`, identical to the audited export**; nanoda (hard-error configuration): `Checked 34684 declarations with no errors`, all 14 roots present.
- Negative controls: rejected by every check, with the same control-export hashes as before (`2d302305…`, `e5aa7506…`).
- `== ALL CHECKS PASSED`.

**Checksum comparison with the audited `sha256.txt` (§"sha256" below)** (`evidence/repo-rebuild-v3.4/compare.txt`):
- SAME: export `p2.ndjson`; `lean`, `lake`, `leanexport`, `nanoda_bin`, `libleanshared.so`; `AuditLib.lean`, `Audit.lean`, `ExportRoots.lean`, `CorollariesAxioms.lean`; `scripts/leanscan.py`, `controls.sh`, `run-audit.sh`, `nanoda_cfg.sh`; `fidelity-bridge/lakefile.toml`; `Corollaries.lean`; lean-p2 source hash `ce45cf15…940f`; bridge source hash `03c9d036…8e4c`; TauCeti tree `321cd64f…`; nanoda version string.
- Different from the audited tree but equal to the "Release copy" hashes above (the TauCeti URL edit): `lean-p2/lakefile.toml`, `lean-p2/lake-manifest.json`, `fidelity-bridge/lake-manifest.json`.
- Different: `nanoda.json` only, because it embeds absolute paths (as in the clean-room run).

**Not done in this rebuild:** a fresh elan/toolchain install and an `env -i` environment (done in the clean-room run of §5); a rebuild of Mathlib from source; a second kernel other than nanoda.

**Evidence:** `lean/lean-verify/evidence/repo-rebuild-v3.4/` (logs of clone, cache, builds and audit; the audit's `out/` without the export, the oleans, the closure listings and the control exports; `compare.txt`; the scope axiom check).

## Clean-room rebuild of the repository copy, with Mathlib from source (3 December 2026)

**Result: all checks passed. Every Mathlib olean compiled from source is byte-identical to the cached one.** Full report: `evidence/CLEANROOM-v3.4.md`. Evidence: `lean/lean-verify/evidence/clean-room-v3.4/` (README there).

- Fresh clone at `362e271110de851107773f92b60657951664acf6`; every elan, lake and lean command under `env -i` with `HOME`, `XDG_CACHE_HOME`, `MATHLIB_CACHE_DIR` and `ELAN_HOME` inside the work directory; elan v4.4.0 from the official release (tarball sha256 recorded), toolchain `leanprover/lean4:v4.37.0-rc1`.
- `lean/lean-p2`: `lake exe cache get` (9166 files), then `lake build P2`, which compiled 216 TauCeti and 19 P2 modules and 0 Mathlib modules.
- `lean/fidelity-bridge`: **no cache**. Mathlib and all its dependencies were compiled from source (8749 Mathlib modules, 216 TauCeti, 14 bridge).
- Byte comparison (`cmp`) of every olean compiled from source with the cached olean of the other root: mathlib 8750/8750 identical, batteries 200/200, aesop 132/132, Qq 14/14, plausible 13/13, proofwidgets 16/16, importGraph 38/38, LeanSearchClient 4/4; 0 different. (11 proofwidgets and 15 importGraph oleans exist only in the from-source root, because Mathlib does not import them.)
- `scripts/run-audit.sh`: `== ALL CHECKS PASSED`; export sha256 `a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985` (identical); nanoda `Checked 34684 declarations with no errors`; negative controls rejected.
- `#print axioms` on the 64 declarations named in `SCOPE.md` (the 63 of the v3.4 rebuild plus `P2.coeff_one_of_isGoodCoord`): all exactly `[propext, Classical.choice, Quot.sound]`. Of the 64, 58 lie in the nanoda closure (`scope/nanoda-closure-membership.txt`).

This supersedes, for this repository copy, the "Mathlib oleans came from the Mathlib cache" item under "Not checked" in the report below, which describes the earlier runs.

---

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
