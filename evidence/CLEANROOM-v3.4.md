## Clean-room rebuild (v3.4, commit 362e271)

Date: 3 December 2026 (17:55 to 18:25 UTC; script wall time 1765 s). **Nothing was pushed, uploaded or sent.** The repository is still PRIVATE: `gh repo view` returned `{"isPrivate":true,"visibility":"PRIVATE"}`.

This run replaces the non-clean-room "Lean rebuild of the repository copy" (v3.4 §5), which reused the user's elan toolchain and Mathlib cache.

### Method

- **Clone.** `gh repo clone <WORKING_REPO>` into the fresh directory `<CLEANROOM_DIR>/repo`, then `git checkout 362e271`.
  - HEAD `362e271110de851107773f92b60657951664acf6`, tree `3bd8a7efd0cbd7ccd90fea99363f1a9d841e4a93`. The working tree was clean and had no `.lake`.
  - This is the only step that ran outside `env -i`: it needs the user's `gh` credentials, because the repository is private.
- **Fresh environment.** Every elan, lake and lean command ran under `env -i`, with these variables set inside the work directory: `HOME`, `XDG_CACHE_HOME`, `MATHLIB_CACHE_DIR` and `ELAN_HOME`. `PATH` contained only the fresh toolchain and `/usr/bin:/bin`. No user elan, Lake cache, Mathlib cache or `LAKE_*` variable was used.
- **elan.** v4.4.0 from the official GitHub release, `elan-x86_64-unknown-linux-gnu.tar.gz`, sha256 `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2`. It was installed with `elan-init -y --no-modify-path --default-toolchain none` and reports `elan 4.4.0 (3cc76985a 2026-11-18)`.
- **Toolchain.** `elan toolchain install leanprover/lean4:v4.37.0-rc1` took 70 s.
- **Two Lake roots, built two different ways (the strongest variant):**
  - **`lean/lean-p2`: official cache.** `lake exe cache get` was used (**yes**). It downloaded and decompressed 9166 files in 180 s.
    - `lake build --no-build Mathlib` then reported "All targets up-to-date (18355 jobs)", so every cached Mathlib olean matches its Lake trace hash.
    - `lake build P2` (75 s) compiled 216 TauCeti modules and 19 P2 modules from source, and 0 Mathlib modules.
  - **`lean/fidelity-bridge`: no cache.** `lake exe cache get` was **not** run. Mathlib and all its dependencies were compiled from source in 1219 s on 48 cores: 8749 Mathlib modules, 216 TauCeti modules and 14 bridge modules.
  - Neither build log contains a `sorry` warning or an error.
- **Cached versus from-source oleans.** Every olean built from source in the bridge root was compared byte for byte (`cmp`) with the cached olean in the lean-p2 root:

| package | oleans built from source | byte-identical to the cached olean | different | not present in the cached root |
|---|---|---|---|---|
| mathlib | 8750 | 8750 | 0 | 0 |
| batteries | 200 | 200 | 0 | 0 |
| aesop | 132 | 132 | 0 | 0 |
| Qq | 14 | 14 | 0 | 0 |
| plausible | 13 | 13 | 0 | 0 |
| proofwidgets | 27 | 16 | 0 | 11 (widget modules Mathlib does not import, so not in the cache) |
| importGraph | 53 | 38 | 0 | 15 (the ImportGraph tool and its executables, not in the cache) |
| LeanSearchClient | 4 | 4 | 0 | 0 |

  **Every cached Mathlib olean used here is byte-identical to one compiled from source.**
- **Pins.** In both roots, all 10 packages are checked out at exactly their `lake-manifest.json` revisions: TauCeti `7b5e8b3f…`, mathlib `9a422c5b…`, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli. The TauCeti tracked tree is unmodified (`321cd64f…`).

### Audit (`lean/lean-verify/scripts/run-audit.sh` from the repository, under `env -i`, in 199 s): **ALL CHECKS PASSED**

- **Source scan and closure audit:** 14 roots, all checks passed. The union closure has 34094 constants: TauCeti 1518 (84 modules), P2 317 (18 modules), bridge 168 (10 modules).
- **`#print axioms`:**
  - every root gives exactly `[Classical.choice, Quot.sound, propext]`;
  - the five corollaries give the standard three;
  - lean-p2 `AxiomAudit`: 59 of 59 standard;
  - bridge `AxiomAudit`: 106 of 107 standard, the exception being `FidelityBridge.span_ne_top_iff`, which uses only `[propext, Quot.sound]`;
  - both stored `axiom-audit.log` files were reproduced exactly.
- **SCOPE.md declarations:** `#print axioms` was run on 64 declarations: the 63 from the v3.4 rebuild, plus `P2.coeff_one_of_isGoodCoord`, which SCOPE.md cites in the Theorem 3 coverage answer. **All 64 give exactly `[propext, Classical.choice, Quot.sound]`**, with no error.
  - Source file: `lean-verify/out-cleanroom-v3.4/scope/ScopeAxioms.lean`, sha256 `689b1d25…33cb`.
- **lean4export of the 14 roots:** 4163059 lines, sha256 `a43f9f9cfe786662f77b971ff88a8d71d586544de5c9ab66e540b51647bdc985`. **This is identical to VERIFICATION.md.**
- **nanoda** (`nanoda_bin 0.4.31`, from the fresh toolchain): `Checked 34684 declarations with no errors`, the same count as before. All 14 roots are present in the pretty-printed output.
- **Negative controls:** all rejected as required.
  - `sorry` control: nanoda reports `export file declares unpermitted axiom "sorryAx"`.
  - The bogus-axiom control is also rejected.
  - The control exports have sha256 `2d302305…4ab9` and `e5aa7506…352d`, the same as before.

### Comparison table (sha256)

The columns compare this clean-room run with the v3.4 rebuild (user toolchain and cache) and with the audited in-place run (VERIFICATION.md).

| artefact | clean-room sha256 | vs v3.4 rebuild | vs audited in-place |
|---|---|---|---|
| export `p2.ndjson` | `a43f9f9c…c985` | SAME | SAME |
| `bin/lean` | `d42bdbe5…0490` | SAME | SAME |
| `bin/lake` | `2242a9c3…b429` | SAME | SAME |
| `bin/leanexport` | `4f522668…8b542` | SAME | SAME |
| `bin/nanoda_bin` (0.4.31) | `5c34d612…1ffe` | SAME | SAME |
| `lib/lean/libleanshared.so` | `5ec16eaf…7fcd` | SAME | SAME |
| AuditLib / Audit / ExportRoots / CorollariesAxioms `.lean` | `a1797403…` / `19c8c5cb…` / `6a46be01…` / `83a17ea6…` | SAME | SAME |
| leanscan.py / controls.sh / run-audit.sh / nanoda_cfg.sh | `0ac9b807…` / `589f4c24…` / `9053dc49…` / `aca78edf…` | SAME | SAME |
| bridge `lakefile.toml`, `Corollaries.lean` | `009f0151…` / `37173b30…` | SAME | SAME |
| `lean-p2/lakefile.toml`, `lean-p2/lake-manifest.json`, bridge `lake-manifest.json` | `98085323…` / `67cf5d73…` / `fcb8b5af…` | SAME | DIFFERENT. They match the "Release copy" hashes in VERIFICATION.md; the only change is the TauCeti URL. |
| lean-p2 sources (P2/ + P2.lean) | `ce45cf15…940f` | SAME | SAME |
| bridge sources | `03c9d036…8e4c` | SAME | SAME |
| TauCeti tree | `321cd64f…def3` | SAME | SAME |
| `nanoda.json` | `7a747c9c…` | DIFFERENT | DIFFERENT. The file embeds absolute paths, as in every earlier run. |

### Evidence and cleanup

- **Evidence kept (28 MB)** in `<RESEARCH_ROOT>/lean-verify/out-cleanroom-v3.4/`:
  - `run.sh` (sha256 `7406c40b…3620`);
  - `logs/`: step logs, timings, pins, olean comparison, toolchain and elan hashes;
  - `out/`: the audit output, without the `.ndjson` and `.olean` files;
  - `scope/`;
  - `prior-rebuild-v34-run.sh`, the driver of the earlier rebuild.
- **Deleted after inspection:**
  - `<CLEANROOM_DIR>` (32 GB): the clone, fresh elan, HOME cache and outputs.
  - `<REBUILD_DIR>` (20 GB).
- **Why nothing unique was lost:**
  - Both `repo/` clones had a clean `git status`: no untracked files, only ignored `.lake/`, no stash and no unpushed commits.
  - The earlier rebuild's `logs/`, `out/` (minus derived closure and control files), `scope/` and `compare.txt` are committed at 362e271 under `lean/lean-verify/evidence/repo-rebuild-v3.4/`, byte-identical.
  - Its `run.sh` was copied to the evidence folder. Its `out/closure` and `out/control` files are derived outputs that this run regenerated.
- **Disk, `/` used:** 2014054563840 B before and 1958748770304 B after, so 51 GiB was freed (`df -h`: 1.9T, 27%, to 1.8T, 26%).
