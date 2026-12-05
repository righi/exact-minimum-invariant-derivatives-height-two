# Path normalization of the v3.5 release archive

Date: 5 December 2026. Done by AI agents at the author's request, before the Zenodo upload, in two passes:
the first pass (v3.5) replaced absolute machine paths; the second pass (v3.5, revision r2, the same day) replaced
the remaining references to the author's private research folder and private working repository by neutral
placeholders, and made `reproduce-clean.sh` portable. This file describes the combined result.

The release candidate of this archive (v3.5, 321 entries) contained absolute paths from the machine on which the
Lean audits, clean-room runs and paper build were made, and the names of the author's private working folder and
private working repository. In this release they are replaced by neutral placeholders. The unsanitized original
archive is kept privately by the author, unchanged and read-only.

## 1. Mapping (fixed; applied identically in every file, in this order)

`<HOME>` below stands for the author's home directory on the build machine; it is not written out here, on purpose.
The mapping is given from the unsanitized original to this archive (both passes combined).

| Original string | Placeholder | Occurrences (path-only files) | Files |
|---|---|---|---|
| `/tmp/<per-session-directory>` (a temporary directory of the AI agent under /tmp) | `<TMP>` | 1 | 1 |
| `<HOME>/projects/<research-folder>/<P2-subfolder>` (the author's private P2 working folder) | `<RESEARCH_ROOT>` | 109 | 11 |
| `<HOME>/projects/p2-cleanroom-20261203` | `<CLEANROOM_DIR>` | 106 | 17 |
| `<HOME>/projects/p2-repo-rebuild-v34` | `<REBUILD_DIR>` | 73 | 8 |
| `<HOME>/projects/p2-verify-clean-1796282885` | `<VERIFY_DIR>` | 94 | 18 |
| `<HOME>/.elan` (the user-level elan installation) | `<ELAN_HOME>` | 27 | 5 |
| `<HOME>` (any remaining occurrence) | `<HOME>` | 0 | 0 |
| `<owner>/<private-repository>` (the author's earlier private working repository on GitHub, from which this repository was derived) | `<WORKING_REPO>` | 3 | 3 |
| `<P2-subfolder>` written relative to the research folder | `<RESEARCH_ROOT>` | 1 | 1 |
| the words "under the scratchpad" (the agent's temporary directory, in prose) | "under `<TMP>`" | 1 | 1 |

Each row is a literal string replacement. The longer strings are replaced first, so that the replacements do not
overlap. No placeholder string occurred in any original file. Sub-paths are kept: for example,
`<CLEANROOM_DIR>/repo/lean/lean-p2` is `<HOME>/projects/p2-cleanroom-20261203/repo/lean/lean-p2` in the original,
and `<RESEARCH_ROOT>/lean-verify/out` is the `lean-verify/out` directory of the private working folder.
Relative references such as `$HOME/.elan` or `~/.elan` in scripts and READMEs were already portable and are unchanged.
In the first pass, the private working folder was written with an intermediate placeholder for the research folder; the second pass
replaced that string by `<RESEARCH_ROOT>`. The occurrence counts above are those of the path-only files of section 2;
the documentation files of section 3 contain further occurrences.

## 2. What was changed, and what was not

- **Only path strings and repository names were changed** in the 49 evidence and documentation files marked
  "path-only" in section 5. No result, count, verdict, timing, axiom list, theorem statement, hash value or line
  structure was changed. Every changed line differs from the original only by the replacements in section 1. This was
  checked mechanically: for every changed line, applying the mapping to the original line gives the sanitized line, and
  applying the reverse mapping to the sanitized line gives the original line. The line counts are unchanged.
  Result: 49 files, 404 changed lines, 0 failures. The JSON files still parse.
- **Eight files with intentional non-path edits** (section 3).
- **Unchanged:** every other file, including `paper/main.tex` (it contains no machine path; the only personal string
  is the author's contact e-mail in `\email`), `paper/main.pdf` (byte-identical to the released
  `p2-v3.5.pdf`), `paper/build.log` (it contains no machine path), all Lean sources, the Lake files, and the audit
  scripts whose sha256 is recorded in the evidence (`scripts/run-audit.sh`, `scripts/controls.sh`,
  `scripts/nanoda_cfg.sh`, `scripts/leanscan.py`). Some comments in those recorded files and in `AuditLib.lean` still
  name the folder from which they were copied; they were left unchanged so that their recorded sha256 still verifies. (Superseded by a later comment-only edit: see section 6.)
- **Added:** this file, `evidence/PATH-NORMALIZATION.md`.

## 3. Intentional non-path edits

1. `lean/lean-verify/reproduce-clean.sh`. The hard-coded defaults of the script as it was run are environment
   parameters, and the usage text documents them: `WORKDIR_BASE` (default `$HOME`; `WORKDIR` defaults to
   `$WORKDIR_BASE/p2-verify-clean-<epoch>`), `ORIG_TC_PATH` (default `https://github.com/TauCetiProject/TauCeti`, the
   TauCeti source string in the released `lean-p2/lakefile.toml` and `lake-manifest.json`; the archived run rewrote
   the absolute path of the author's local TauCeti clone, `<RESEARCH_ROOT>/tauceti-src`), `USER_ELAN_HOME` (default
   `$HOME/.elan`, used only for the final toolchain-hash comparison, which is skipped if it is absent), `BASELINE`
   (the reference run of the final comparison: `out/` next to the script if it holds an in-place run, else the
   released `evidence/in-place/`; the script as it was run read `out/` only), and `STOP_AFTER_COPY` /
   `STOP_AFTER_TOOLCHAIN` (partial runs). The final comparison is informational: a missing baseline file is reported
   as a warning instead of aborting the run under `set -euo pipefail`. The TauCeti source rewrite is a literal (not a
   regular-expression) replacement. The deletion guard deletes `WORKDIR` only if the script created it (it must not
   exist beforehand) and its last component is `p2-verify-clean-*`; `WORKDIR` values under `/tmp`, with `.` or `..`
   components, or with the characters `# & \ "` are refused. The steps of the build and of the audit, the pins and the
   checks are unchanged; `bash -n` and ShellCheck pass. The archived evidence was produced by the original script.
   Its sha256 (`aa7f4414…67b6`, recorded in `VERIFICATION.md` and `lean/lean-verify/VERIFICATION.md`) is listed in
   section 5.
2. `CITATION.cff`. The abstract reads "Theorems 1 and 2 (except the clauses listed in Table 1 of Section 9.1) and the
   exact-minimum claim of Theorem 3 are formally verified in Lean 4". This matches the formal-verification scope in
   the paper (section 9.1, Table 1) and in the Zenodo metadata. Nothing else in `CITATION.cff` changed.
3. `README.md`. The paragraph that said that `reproduce-clean.sh` contains machine-local paths is replaced by usage
   instructions and a table of the script's environment variables.
4. `VERIFICATION.md` and `lean/lean-verify/VERIFICATION.md` (path mapping of section 1, plus): a gloss of
   `<WORKING_REPO>` and of "P1" (the name the paper uses for the verification protocol of an earlier, separate Lean
   formalization by the same author), `.../<RESEARCH_ROOT>/tauceti-src` written as `<RESEARCH_ROOT>/tauceti-src`,
   and the list of the script's other parameters under "To rerun".
5. `SCOPE.md`: the pointer to a section of an internal release-preparation note in the private working folder is
   replaced by "an internal release-preparation note (not in this repository)".
6. `lean/lean-p2/NOTICE`: the first line names the directory in this repository (`lean/lean-p2`) instead of the
   private working folder.
7. `zenodo/metadata.json`: the internal `_comment` (upload instructions) is removed, and `reserved_doi` is renamed
   `doi`, with the same value `10.5281/zenodo.24875317`. The `metadata` object is unchanged.

## 4. Hashes quoted inside the evidence logs

The sha256 values quoted in the logs, in `sha256.txt` and in the VERIFICATION files are left exactly as recorded. They
are records of the original runs. Every 64-hex value quoted anywhere in the original archive was classified
mechanically (50 distinct values), and the set of all hexadecimal digests of 32 or more characters in each file is
the same in the original archive and in this archive (only this file adds digests, those of section 5):

- **Unaffected: values that match no archive file** (21 values, including the derived source digests in the next item). These are hashes of build artifacts, toolchains and downloads. Their
  content does not depend on the build directory, because the same value is recorded from runs in different absolute
  directories:
  - the Lean export `p2.ndjson` (`a43f9f9c…`): identical in the in-place run, the v3.4 repository rebuild, the v3.4
    clean room and the clean-room reproduction, which ran in four different directories;
  - the toolchain binaries `lean`, `lake`, `leanexport`, `nanoda_bin` and `libleanshared.so`: identical under the
    user-level elan and under two fresh elan installations in different directories;
  - the elan tarball: identical in two runs;
  - the remaining values (the two negative-control exports, the earlier 21742-declaration nanoda run, the external
    files `proof-v3.x.md`, and the lakefiles and manifests of the audited trees) hash files that are not in the archive.
    The sanitization did not touch them.
- **Unaffected: derived source digests.** These are the `srchash` digests of the lean-p2 and fidelity-bridge sources, a sha256 of
  the sorted per-file sha256 list, computed after `cd` into the tree with relative paths, and the TauCeti git tree
  hash `321cd64f…`, which depends only on the tracked content and relative names. All are identical across the runs.
- **Unaffected: hashes of archive files that were not modified** (24 values), among them the recorded audit scripts
  and Lean files of `lean/lean-verify/`, which still verify.
- **Affected: hashes of archive files that were modified** (5 values). The quoted value is the sha256 of the original
  file, as section 5 shows, and is not the hash of the sanitized file:
  - the four `nanoda.json` files (`evidence/in-place/nanoda/`, `evidence/repo-rebuild-v3.4/out/nanoda/`,
    `evidence/clean-room-v3.4/out/nanoda/`, `evidence/clean-room/out-clean/out/nanoda/`). These are nanoda
    configuration files that embed the absolute export and output paths; `repo-rebuild-v3.4/compare.txt` already
    records them as "DIFFERENT (file embeds absolute paths)". They are quoted in the corresponding `sha256.txt`,
    `run-audit.log` / `c-run-audit.log` and `compare.txt`;
  - `lean/lean-verify/reproduce-clean.sh` (`aa7f4414…`), quoted in `VERIFICATION.md` and `lean/lean-verify/VERIFICATION.md`.

The Lean evidence `sha256.txt` files cover build artifacts outside the archive, so they cannot be re-run from the
archive. They are kept as recorded; only their path strings were normalized. `computations/SHA256SUMS` covers
no modified file. It still verifies, and it was not regenerated.

## 5. Modified files: original sha256 and sanitized sha256

"v3.5 pass 1" is the first, path-only pass (the archive with sha256 `fe44ffa1…2b61` and commit `403549e` of this
repository); "this archive" is the result of both passes. Files marked * have intentional non-path edits (section 3).

| File | Original sha256 (unsanitized v3.5 archive) | v3.5 pass 1 sha256 | Sanitized sha256 (this archive) |
|---|---|---|---|
| `CITATION.cff` * | `601171c817bb5a47c0dc1f5e42698ba816e1222d0a707003604048e1a1d33fe2` | same as this archive | `6d727bbae5765a38c12adcee80d175686adad568cfd070f65b5ed2c8b3d4c819` |
| `README.md` * | `b1c354a8794e5a520ce859c6df2e84dd5990216d8f5485442feb805c91b510c1` | `b1c354a8794e5a520ce859c6df2e84dd5990216d8f5485442feb805c91b510c1` | `d3469ae54b4b46540290baefe3fdbc6d89f7ff2f2c4175d9a287f7467a9dd620` |
| `SCOPE.md` * | `59fae23c4aac3536843936c21eb9189e7783dd6ee93c9751dfe033864cf21a45` | `59fae23c4aac3536843936c21eb9189e7783dd6ee93c9751dfe033864cf21a45` | `d7f29ade2d1e00f6c1f9b60743f7887adc731ed6f9a2af29dc2e3b84c684ce18` |
| `VERIFICATION.md` * | `7b06a5a978250c9c6e3d05a35628170e9ae65b9368d2fe789a1a2cd09f2614bd` | `6fc98dece09975b11fb8af4e7e1eb15e0d5068fc53989a48ac36504849046bca` | `f871014b4b6fc62e1d92211f1d7c78ed445786aadc93f41893cf696a03cca5fe` |
| `evidence/CLEANROOM-v3.4.md` | `db6d07a43de627df25056d1b0d2185e5c8a7ea4d49706e332c7eb17b43e9892b` | `0302cb49efc5e4acc5d945e0ed9f8ac3ac9af2fd79a39ba2b140a3e77533b4af` | `39a3bb43c458e762ba5542bfac059b7c38be2dc10e32e6c9e2fa4ff5886ef19d` |
| `evidence/lean-stage3.md` | `83d979d8b485b1557b8a96c8c046b054dbe7d019c760a3e908ef502341b5c882` | `e5ec192d1faa6c39806a13a17d1978a4c5c6c97066264f06e8879297d8fa69ce` | `60719a92f70881d72b7d524cca928490f75712e34f8dd937a9e2bd11fab15ad1` |
| `lean/lean-p2/NOTICE` * | `88217cb7036959de691169a069ae74c9a533ddc5045e151788754e74ebedda0e` | `88217cb7036959de691169a069ae74c9a533ddc5045e151788754e74ebedda0e` | `57e34612e5abfabdae3c73e9a5bd672b0a487c2c8f1bcf8f3d9f5b293d795f80` |
| `lean/lean-verify/VERIFICATION.md` * | `c54315174942a0b2206cb9848df23ee85096348af6ef409db16e2dcdc86008db` | `79ba37d5ea453e83705092a9e12dc001f7810278dbfcbbb7e4f3acad84b8b3f9` | `4d0ccfcaa80be39fdda69e32ba4c00f55e2eeb38b0bcccc9cd0f497c568559c4` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/0-clone.log` | `ddc2e7473b477cdf31ac0686c53a5fdb02e29ce6f1806c76c2a7afec03a064e9` | same as this archive | `c5d43bc8abf3196c98a532ee73fe78272c7c1cda2659b685e721430af0fc98f7` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/a-toolchain.log` | `5650625fe9e016da2dbdd60ff7157984924e1c2eb64d72f032360631f817e969` | same as this archive | `ccf01894fbbf088b47f8ee6c8c81a93928b577a13198bec7914e64d11ffb3d39` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/c-run-audit.log` | `a7923967342dfb2f04ee09666da0a71b0c5705fb4679659e76656176b65e89cb` | same as this archive | `661f907c257f4dd9a48f2b545579055b32a177b9eccc178c9f514521ec220b30` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/elan-tarball.sha256` | `ee9591132ce72abc0e99a0ea95e71c3442960cf9d0403c66d974576b10f7e7bb` | same as this archive | `fe0f07ccfe1df574f180cb6a0bbd21e8ef69cc69c33a831bd23a6a922e8229f6` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/run.out` | `3d9c1d5c18d85ca14e759626a3c9b6ec5df8bc65434d56ffb1ef0b1251787676` | same as this archive | `54780175452ab0d96f8a9480a3021aec2798145dcee4f99a8a1854457d96ac0d` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/steps.log` | `7288ba18632e3b6369fc63d391ee2b9178f4e414d97b6c241b99011e36601c84` | same as this archive | `403bb7919e13c26d595911a6622e123ac8ad3b657955a9d7769b1d215a5653dc` |
| `lean/lean-verify/evidence/clean-room-v3.4/logs/toolchain.sha256` | `e3dd0a4f19aa88e04e4c815237301a7826db5e6439a8ba3591a9fdc2d0e5cf83` | same as this archive | `c4e12c509a85f9b1ad02e3bfd01dbd7517523dae71500fabfabf88bcd016888b` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/control-run.log` | `e6dc4a125b3bbfd8f2b2ac34f38d3d20e12088ce2e8022fd4898d54aa78a4275` | same as this archive | `57adff27acc2d6791bc5845f4b4c2d52f3de4036e82a7a90f842420458cfb38b` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/control/compile.log` | `5ada4457087c923ae32d45dc2d86a6509d026c3090087fe7732f9fe7f092da79` | same as this archive | `10bb377a73bd72f384e28110c464520698a368be858f343f3ded3a8b07ff9c7a` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/control/controls.txt` | `e6dc4a125b3bbfd8f2b2ac34f38d3d20e12088ce2e8022fd4898d54aa78a4275` | same as this archive | `57adff27acc2d6791bc5845f4b4c2d52f3de4036e82a7a90f842420458cfb38b` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/control/nanoda-bogus.json` | `4b277033a6eb3e9ee76f63e58a62b0d5675a0413675df266a11f1e466dbcdb35` | same as this archive | `b5dc86c296d23528b1f7e29799ea5a27492522a0f631cae52071ffdb9c65af54` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/control/nanoda-sorry.json` | `5d285869c4b097df9f89bfd9b80d9dfbea38de471196ded84fdb29722cc9165e` | same as this archive | `a2a757d6dd85461729bd38c1a4d38d44d37967aef75eeeadac2f67f42a1226f5` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/nanoda/nanoda.json` | `7a747c9cb069b7c25f97902acf17416af2c4707f77eb4ac74ca1152c6b9dce3d` | same as this archive | `53e653433937ec59c52bb7cfce1f0c37574bda88ed1f0a93e560559cdc07f56d` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/scan-files.txt` | `0cbdf3f297292b2e39f4721f8b864911507058bcbc213e365e00450f8916435e` | same as this archive | `2ce6970aad324b7819e007c8a4cff34eefd62251da261dce54cff8342798e2f9` |
| `lean/lean-verify/evidence/clean-room-v3.4/out/sha256.txt` | `89137dbacef70e0b65b1a6b52dc4c02e4f236bded8f56c278ad541348be7d707` | same as this archive | `5147dafbd5042f3b88f1a139f750b35f0c278858e86fe63293bc1e797b595de7` |
| `lean/lean-verify/evidence/clean-room-v3.4/prior-rebuild-v34-run.sh` | `86f25a9771eabd169468fbfe48f838454136972c623d0fba7ec4c3ab60a35818` | `29e8bf585bf5f570ef891acc7bbcb45f99cea3044b93894085cab7a65029929d` | `454426555e300b2844c46460237c58a3154033030e5f96dc0818628258f94764` |
| `lean/lean-verify/evidence/clean-room-v3.4/run.sh` | `7406c40b9a09bb6827b3d62c7d06f17d23ebae01d4f8d6abc023bce86af13620` | `b69e1a223837e5e55c930f9abed1cb40606b58a225d336950b18b9d61c393a5e` | `a1d3811383d1edd30d7a241c15475ceeb553a7caf82372fa4ee1c922a7b8a450` |
| `lean/lean-verify/evidence/clean-room/out-clean.log` | `0bdb1b43221136ae7a5d9566951ace33b8f1c4eeb6e8bbd105c194dd48763cc1` | `63bb0749c199094600c9686f30e9a5e17011bf6f25a51fddc2f65c5f88bd065a` | `c14b815f74b32cf01ca7d9929b94c785e3b64268107b9ec3647b15249a00a6d6` |
| `lean/lean-verify/evidence/clean-room/out-clean/elan-tarball.sha256` | `e1bf32fdede62f236a1196f1e568b5ff0e7622543719e80c4076330168b74838` | same as this archive | `2d80f8cfa003bebe6f137e358e9b1cc4c6d9416afed2c04948919ad6879a3f9b` |
| `lean/lean-verify/evidence/clean-room/out-clean/logs/a-toolchain.log` | `62feef164f556a243bc1566e06043d9f4716e5f8192832a7094f2fa8243d1234` | same as this archive | `c34d24633497ceee84d95d6585b75eff1cb16279fe55a3dde79024d728e91a4e` |
| `lean/lean-verify/evidence/clean-room/out-clean/logs/b-fidelity-bridge-cache-get.log` | `001f9f9fc244c40518d07b8c607a5268b9ea4b2ebf3d5d189f830b0546d6fe7e` | same as this archive | `d44826362e4fb88db8304a459e5792535c4da8e40b9ed275383acf032bec0a57` |
| `lean/lean-verify/evidence/clean-room/out-clean/logs/b-lean-p2-cache-get.log` | `a8ab6a6a38744189021ab251145c84c69709456a40a545f470be25dc8a3529fe` | same as this archive | `17a5ef497ce62b6be2de282350c3263279080d85b8abb62de188ae1de697a417` |
| `lean/lean-verify/evidence/clean-room/out-clean/logs/c-run-audit.log` | `25c86f0f5071937e84933ab35a8bdb71b47ddf6524b2fb24f7749d6c57cc92f4` | `f818538c206af825975f94d13a9f1076fa799306092e94d4264b319ffceadf63` | `836f6e9c4688b6f27942540ca3f74ee2f1f3b9e21210d2c5c02ef3baa90fcab5` |
| `lean/lean-verify/evidence/clean-room/out-clean/logs/steps.log` | `a351c7811d3fffc7dfee5eb1b909833f7f9ba50b99cf99cdb6b9321d9d78211c` | `3b73b364d29b586eaf09f6d1171cf134766060404b11f407645188762d306798` | `de72d170eb9427fd45da6efa61f0bb4e8b4d3f17c78b2d94ac4ec7eb905b64c7` |
| `lean/lean-verify/evidence/clean-room/out-clean/logs/url-rewrite.diff` | `e2a7ece140ce98cbf6f13590263c299c3067d82405b5797f91a9bad5ce87a00c` | `24abd70c226187242f47caa2395e286275663c2374e87fbda264f21e4797a632` | `4ba15b0b58b9173db3094f9e66d47cc10eff783a30fe5f04fa2f2c2a94d1e2ef` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/control-run.log` | `e2487cc370ba9f872e91c2720beade9ced92b524ede6f41e22d354f4b07bac97` | same as this archive | `b448b610f674fd8dabc0abb3f790dd86eb724b2dfd3a107fc16d0156fb1eb533` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/control/compile.log` | `b04bda656048fffb0cd1e305ef0834e6f0b715637875b067b790d6c5e0250bcc` | same as this archive | `333bc703f70625ba5202f6e9d4f25ab72d9cfcd93ebfe4c489d96b62fb87986d` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/control/controls.txt` | `e2487cc370ba9f872e91c2720beade9ced92b524ede6f41e22d354f4b07bac97` | same as this archive | `b448b610f674fd8dabc0abb3f790dd86eb724b2dfd3a107fc16d0156fb1eb533` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/control/nanoda-bogus.json` | `4e2c5d624ad5eb2d582d97ecc30060da3b7ea13e0371f5c7b2eb66665484a3b7` | same as this archive | `5b307055936f140f24ac82a69b0e1bc69e3eebee934ba4206f641282fe27a0ec` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/control/nanoda-sorry.json` | `3532e6c5c676003f259365820564cb23cb2b726efee3f0c298adef30066814de` | same as this archive | `d9ebaece4504722ad60fd5386d38f29d857f2d580663732dba911c8b39db74f0` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/nanoda/nanoda.json` | `28a3017dd5877a2f1fdee7d3282d142af91d17c0705e23c326a1f71120b38a77` | same as this archive | `7bb6fe9bff88912c40fef5e8ab245fd936bc176663ea2662bc9705d5bc5ba3eb` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/scan-files.txt` | `0655ed620723e642ad024838a8e9a9dadf88064f37cb56ab1109d9279070c7cf` | same as this archive | `d5c6e86803dc6ee439ec7036d903fa3063a56cfe1bc0a904ac90db493cc7b778` |
| `lean/lean-verify/evidence/clean-room/out-clean/out/sha256.txt` | `0de810e73636b6450f34bfae101007b067d51701b614ca4f7bb93b7924d55441` | `d8696ed7dec865c192087282697aacea13ff63493e662a47644697b4d4270236` | `0836db4f50033ee605a36f8e0b381c176083c5d5720698f288e3e1214c7992f7` |
| `lean/lean-verify/evidence/clean-room/out-clean/workdir.txt` | `a8b26ac1b1503939b9d9339e079011e1b4cb9f1f3a3834b18cc68435601c54e6` | same as this archive | `c54f428eb9df95d973be963170eb07cd96d5226998da66d00d0fc1e4310ad568` |
| `lean/lean-verify/evidence/in-place/control-run.log` | `da721b1adce35e8d62be2947c5ad0ba54b2c08e600e944b361df0c46680a6170` | `96e63e23ef950faadfb8c8fc2f213d85892fdb62834cd5badc07fadfb359b489` | `03968dec95b7c143714f3570b0ab941a3e3354742343ebc0610fd22bb9719a8a` |
| `lean/lean-verify/evidence/in-place/nanoda/nanoda.json` | `4e34946f89c075ff12b8264eb3092da63866e03fe9ebacf0661868fba3723e88` | `44d883f361c9dfaa785a3b2142a3430df2d3ee50a2a96128b7092e9951ecac32` | `c16c49e210ea9cf00bd058546f9e1f0e40adca736a0579819568b0ad426fe21c` |
| `lean/lean-verify/evidence/in-place/run-audit.log` | `5bce9041a05d6851f4e402c0ac6925d1cf931b49367b28fcd5cf56c66c30f5bd` | `d7d115d29bb2ac585d79c6045615b454b3727b9a25a1e59dfec8fade85d8f43d` | `2c0375f2c92f8f6abde001a6f6594bd9f407ad49d943be44ca04e1957c5bbdcd` |
| `lean/lean-verify/evidence/in-place/scan-files.txt` | `6d8ca0851cb8de1a4d0d1d27ae02e4bc8c7b91f140a5d1fc3b9774b35672d700` | `94f5a30a3194cac2d8c14383a47244094476c9466e9d5071fae2e7ed7e121c15` | `d41d527ec29d03dfdb9c69e5793297704511145f861cdf1590216b67e808e873` |
| `lean/lean-verify/evidence/in-place/sha256.txt` | `85a83ebc4cc5e23efd90deeddf373f066387924fafbd803f81a40faf3b919ae7` | `b18d915200a24dafff2b9b8244d4ac97228d0c0b5cb9553d81bc4bf0b1799cae` | `822b6696a1355d732ca9d1c779cd2296dbeee919965b507ee0eda2c774db234c` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/compare.txt` | `c55f9aa54ba324078af6c9c7c1b9ecef63486d0fb176e50a6cb5b1a6bdcd1b1d` | same as this archive | `00162f7357799ca6566cf9db10d1833f7b152d2c5488424f031fa5eb418eb99d` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/logs/clone.log` | `9a39b458cba147b06c1da9536c7500e2f5fff913ae3e4719a0a4d5254e9ddc2c` | same as this archive | `5f743ba8536cbb0cf48b84ea6092a8eedbc056edd889ce5d348e9c3c38331720` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/logs/run-audit.log` | `43af06017a631dcd92325ada1ff721e37c35318211466c41c4da29bc5e5fe8e4` | same as this archive | `f0e62a8b4f67fa99885c44d21c75178b0b2af23ad3790d73bc56de2c06607164` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/out/control-run.log` | `f566f7c78806bc37f5ec458a9e5b45985f3bec3b54e627c153ade6bb31ed7542` | same as this archive | `869751470c430d68579ae4221a9125a7cc90ee9e0ebcf962bfd07b8cc27c4f6e` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/out/nanoda/nanoda.json` | `26f0cb068e34a483872d914347057b0c686d99af87955422435b292cec9c9820` | same as this archive | `ad58a9e8a4c2f4fdd6ccec53c95f9bb2db32969a28e42504a02eaca36a9089ec` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/out/scan-files.txt` | `c16ab654c5161ad51462e211e351c517015b72349ebbc24ba440211d2fb9270b` | same as this archive | `79f79ad16a5a16477c6a5b4c078cd35174fb0643a8a4e5d6bb7a93f1a5d0d3ae` |
| `lean/lean-verify/evidence/repo-rebuild-v3.4/out/sha256.txt` | `594804c8a9e8a545cf61f4d439b9b947a941b8e733d6b749534d8dd1f4a10e7d` | same as this archive | `57f1ce60b4e1d2ee73dead521d20364f31869e21675f143b9d25ceb9c10a6adf` |
| `lean/lean-verify/out-clean.log` | `0bdb1b43221136ae7a5d9566951ace33b8f1c4eeb6e8bbd105c194dd48763cc1` | `63bb0749c199094600c9686f30e9a5e17011bf6f25a51fddc2f65c5f88bd065a` | `c14b815f74b32cf01ca7d9929b94c785e3b64268107b9ec3647b15249a00a6d6` |
| `lean/lean-verify/reproduce-clean.sh` * | `aa7f4414de05f27e05509f877397b97dad2e9ec5aee6213d7de59c53760367b6` | `c1c2c862205311118dda41c360700de38b5a57299e93fc3756857ad9bca5c1ca` | `7d6b6df21d18e5a725b7a5568af85dfdd46a8a96c9ce2419fa324f97b53f6baf` |
| `zenodo/metadata.json` * | `5e6f1ca1ddf3abe0973eacebcd2279c958f524f6c433daad2d69f7fb6dd64749` | `5e6f1ca1ddf3abe0973eacebcd2279c958f524f6c433daad2d69f7fb6dd64749` | `8427280318abff25d40c564cd21e85563e04626cff345af4227e40fdab59c186` |

57 files in total: 49 path-only, 8 with intentional non-path edits (*).

## 6. Comment-only edits after the archived runs

Date: 5 December 2026, after this file's first version. The comments in four recorded audit files that still named the
author's private folders and the earlier, separate Lean formalization (called "P1" in the paper) were neutralised.
Comment lines only were changed (the line counts are unchanged): `AuditLib.lean` lines 4-5 (inside the opening `/- ... -/`
block), `scripts/controls.sh` lines 2-3, `scripts/run-audit.sh` lines 2-3, `scripts/nanoda_cfg.sh` line 2 (all `#`
comments). The private folder is written `<RESEARCH_ROOT>` as in section 1; the earlier formalization is described as
"an earlier, separate Lean formalization by the same author". No code, statement, root list or check changed. `AuditLib.lean`
compiled with Lean v4.37.0-rc1 gives a byte-identical `.olean` before and after the edit, and `bash -n` passes for the
three scripts.

**The recorded hashes in the evidence logs (`sha256.txt`, `run-audit.log`, `c-run-audit.log`, `compare.txt`,
`CLEANROOM-v3.4.md`) and in `VERIFICATION.md` and `lean/lean-verify/VERIFICATION.md` refer to the originals**, which are
the files that were run.

| File (under `lean/lean-verify/`) | Original sha256 (as recorded in the evidence) | New sha256 (comment-only edit) |
|---|---|---|
| `AuditLib.lean` | `a1797403512f9ac8ad1d6a008c2890cfd0dd2c285f4b1894924f1693a0abc7f4` | `d44b8aa00124ea23117773cbb60b5e83b753823ac8be4db61916e81a90324648` |
| `scripts/controls.sh` | `589f4c24d2d38c9498e0e15810c36067a2908820f6ee8d3099e5dbed7090f10f` | `20530c059de327e37f80d8f00e0750e62776d79130eeaee542d973186e9d8c7f` |
| `scripts/run-audit.sh` | `9053dc49edd03a1f431d4c52eea4f16712ce7ea9b5faaaa4d15b1bfa45e26c85` | `98cc36b0676295452fe481b692d0d9a6e31aeb00cdd8cd34c0d4925ccc00f688` |
| `scripts/nanoda_cfg.sh` | `aca78edf1bc10c4f8a5b433a72a011502acf86529a6604a7d25d0cb70cae8e48` | `e27b3b2256d4bf88d6aab276231ec5ac98cb40c4971b0c9aa230dc704822c0bc` |
