# The exact minimum valuation of invariant derivatives on formal groups of height two

Michael Amor Righi ([ORCID 0009-0006-3170-9540](https://orcid.org/0009-0006-3170-9540)), with substantial AI assistance (paper §10).

**Version 3.5 (5 December 2026). Preprint, not peer reviewed. No human expert has reviewed the mathematics or the formalisation.**
Archive DOI: [10.5281/zenodo.24875317](https://doi.org/10.5281/zenodo.24875317). How to cite: see [CITATION.cff](CITATION.cff).

## What is claimed, and what is prior work

Let F be a one-dimensional formal group law over a p-torsion-free Z_(p)-algebra R with pR ≠ R. Let D = ∂₂F(t,0)·d/dt and q = p². Suppose that

- (H2) [p]_F ∈ pR[[t]] + t^qR[[t]], and
- the t^q-coefficient a_q of [p]_F is a unit mod p.

**Prior work (not ours): the lower bound.** For every integral f and every n ≥ 1, ord_p (Dⁿf)(0) ≥ A(n) = ⌈np/(p²−1)⌉ − 1. This is Theorem B of F. Alderliefste, *Divisibility of invariant derivatives on formal groups of every height, on a question of Katz*, hexagon:2611.00938, public since Version 1 (23 November 2026). For Lubin–Tate groups over unramified bases, including the Honda group, it already follows from Bannai–Kobayashi, Ann. Inst. Fourier 66 (2016), Props. 3.3 and 3.5. Every version of Alderliefste's preprint (v1 23 Nov, v2 24 Nov, v3 posted 3 Dec 2026) states that the exact minimum over integral f is not determined (§1.6, p. 5; §6, p. 11 in v1 and p. 12 in v2–v3).

**This paper: equality and attainment.** For every n ≥ 1 and every prime p,

  min over f ∈ R[[t]] of ord_p (Dⁿf)(0) = A(n),

with explicit minimisers t^{r(n)} (Honda group) and ψ^{r(n)} (in general, ψ from Cartier p-typification), where 1 ≤ r(n) ≤ q−1 and r(n) ≡ n mod (q−1), and the unit law U(n) ≡ (−a_q)^{j(n)} r(n)!/p^{⌊r(n)/p⌋} mod p for the normalised values. As a corollary, Katz's bound ⌊np/(p²−1)⌋ is the exact minimum over integral functions exactly when (p²−1) ∤ n, and is one too large at every multiple of p²−1.

- **Theorem 1:** the Honda group.
- **Theorem 2:** laws with a good coordinate, under (L2).
- **Theorem 3:** the general class above, via p-typification.
- **Corollary 6.0:** every formal group law of exact height two over W(k), k perfect, and over Cohen rings, Z_(p) and Z_p.
- **Corollary 1:** when Katz's bound is exact.

This answers Alderliefste's exact-minimum question at height two only. It does **not** resolve "Katz's question" in general, and says nothing new about height h ≥ 3. For prior art and novelty, see paper §1.3 and §8.

## Formalisation scope (exact)

The manuscript as a whole is **not** formally verified. What is machine-checked in Lean 4 (Mathlib `9a422c5b`, TauCeti `7b5e8b3`; axioms exactly `propext`, `Classical.choice`, `Quot.sound`; re-checked by the independent kernel nanoda, "Checked 34684 declarations with no errors"; clean-room rebuild with Mathlib compiled from source):

| Paper statement | Lean | What the Lean statement says |
|---|---|---|
| Theorem 1 (a), (b) | `P2.theorem1Honda : Theorem1HondaSpec p` (also `theorem1_hondaFormalGroup`, `mainStatement_honda`, `mainStatement_honda_padicInt`) | lower bound A(n) for all f; t^{r(n)} attains it; unit law mod p |
| Theorem 2 | `P2.theorem2 : Theorem2Spec p` | good coordinate z exists; exact minimum; z^{r(n)} attains it; unit law mod p |
| Theorem 3, exact minimum only | `P2.theorem3 : Theorem3Spec p` | lower bound A(n) for all f, and **some** f has valuation exactly A(n); no witness named |
| Lemma 2.3 (the prior lower bound, reproved) | `P2.lower_bound`, `P2.lowerBound_all` | abstract operator form |
| Key Lemma 3.1 | `P2.keyLemma` | abstract operator form |

In more detail:

- **Theorem 1**, parts (a) and (b), except two clauses: "the right-hand side is a unit of Z_(p)" and U(n+q−1) ≡ −U(n).
- **Theorem 2**, except the consequence U(n+q−1) ≡ −a_qU(n).
- **Theorem 3, exact-minimum claim only.** The lower bound holds for every f, and some f attains A(n).

**Not formalised:**
- Theorem 3(1), the ⌈k/2⌉ bound (only p ∣ p^kℓ_{p^k} is proved);
- the witnesses ψ^{r(n)} and ψ′;
- the unit law of Theorem 3(3), and Theorem 3(4);
- Corollary 1;
- Corollary 6.0;
- Lemma 6.2 (replaced by TauCeti's p-typification);
- §6.3 (Remark 6.4, Proposition 6.5, Remarks 6.6–6.7);
- Remarks 2.7, 3.2, 4.1–4.3, 5.2, 6.1, 6.3;
- Lemma 5.1;
- Lemma 7.1;
- the "In particular" consequences U(n+q−1) ≡ −U(n) and U(n+q−1) ≡ −a_qU(n);
- Step G for isomorphisms with c ≠ 1 (used only in Remark 5.2).

Fully formalised, some in an abstract or denominator-free form: Lemmas 2.2, 2.3, the Key Lemma 3.1, Steps B and F. Established by an alternative route: Lemmas 2.1, 2.1′ (denominator-free, via Remark 2.6), Lemma 6.2 and Steps A, C, D (via TauCeti's p-typification and Hazewinkel's generators). Partly formalised: Claim 2.4, Remarks 2.5 (in the fidelity bridge), 2.6 and 5.3, Step E. Special case: Step G (strict coordinate changes, which is all Theorem 3 needs; see SCOPE.md).

The statement-by-statement table, in five categories with the `#print axioms` and nanoda status of every declaration, is in [SCOPE.md](SCOPE.md) and in Table 1 of the paper (§9.1). Statement fidelity was reviewed by AI agents only.

## Layout

| path | contents | licence |
|---|---|---|
| `paper/main.tex`, `refs.bib`, `p2refs.bst`, `main.pdf` | version 3.5; `main.tex` is the source of record | CC BY 4.0 |
| `paper/build.log` | the pdfLaTeX log of the PDF in this archive (0 errors, 0 undefined references, 0 warnings) | CC BY 4.0 |
| `CITATION.cff` | citation metadata | CC BY 4.0 |
| `lean/lean-p2/` | Lean library `P2` (Theorems 1–3). `P2WIP/` is work in progress, contains `sorry`, and is not imported | Apache-2.0 |
| `lean/fidelity-bridge/` | two independent formal statements (A, B) and proofs of equivalence with P2's statements | Apache-2.0 |
| `lean/lean-verify/` | audit tooling (closure audit, source scan, lean4export + nanoda, negative controls, clean-room script) and `evidence/` logs | Apache-2.0 |
| `computations/` | pure-Python exact-arithmetic package that reproduces the paper's numerical claims (289 checks) | Apache-2.0 |
| `evidence/` | reports cited by the paper (`thm2-fidelity/`, `tauceti-audit/REPORT.md`, `referee4/check_r4.py`, `lean-stage3.md`, `proof-v3.3-changes.md`, `proof-v3.4-changes.md`, `proof-v3.4.1-changes.md`, `CLEANROOM-v3.4.md`). The change logs refer to the Markdown drafts v3.3–v3.4.1, which are no longer distributed; the paper's Appendix A.1 summarises every revision | as their directory |
| `VERIFICATION.md` | the Lean verification report, with export and source hashes | CC BY 4.0 |

See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## How to reproduce

**Paper**
```
cd paper && latexmk -pdf main.tex      # TeX Live 2025; uses refs.bib + p2refs.bst
```

**Computations** (about 30 s, Python ≥ 3.10, standard library only; written for draft v3.2, whose statement numbers and numerical claims are unchanged in v3.5)
```
cd computations && bash run_all.sh      # prints ALL CHECKS PASSED; outputs in out/, hashes in SHA256SUMS
```
The p = 3 count in Remark 4.3 comes from `evidence/referee4/check_r4.py`:
```
python3 -I evidence/referee4/check_r4.py
```

**Lean**

You need elan and the toolchain `leanprover/lean4:v4.37.0-rc1`, which is pinned in each `lean-toolchain`. Dependencies are pinned in `lake-manifest.json`:
- Mathlib `9a422c5b`;
- TauCeti `7b5e8b3` from https://github.com/TauCetiProject/TauCeti.

```
cd lean/lean-p2          && lake exe cache get && lake build      # library P2
cd ../fidelity-bridge    && lake exe cache get && lake build      # bridge (path dependency on ../lean-p2)
```

The audited build used a local clone of TauCeti at the same commit (tree `321cd64f`). In this release copy, the git source in `lean-p2/lakefile.toml` and both `lake-manifest.json` files was changed from that local path to the GitHub URL. No revision changed, and the Lean sources are byte-identical to the audited ones (see `VERIFICATION.md`, "Release copy"). The repository copy has since been rebuilt and audited (`VERIFICATION.md`, "Rebuild of the repository copy").

To run the full audit (needs `lean4export` and `nanoda_bin` in the toolchain's `bin/`):
```
cd lean/lean-verify && mkdir -p out
bash scripts/run-audit.sh 2>&1 | tee out/run-audit.log    # defaults: sibling lean-p2/ and fidelity-bridge/, TC=~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
```
It ends with `== ALL CHECKS PASSED`. Run it from inside `lean/lean-verify/` (as above): Lean refuses to compile `AuditLib.lean` if the current directory does not contain it.

This release copy was rebuilt from a fresh clone of this repository on 3 December 2026 (draft v3.4), and the full audit passed with the same export hash; see `VERIFICATION.md`, "Rebuild of the repository copy". A later clean-room rebuild of draft v3.4 (fresh toolchain, empty environment) compiled Mathlib from source in one Lake root and found every Mathlib olean byte-identical to the cache used in the other; see `VERIFICATION.md` and `evidence/CLEANROOM-v3.4.md`. The export is about 212 MB and is not committed; its sha256 is in `VERIFICATION.md`.

**Clean-room reproduction** (`lean/lean-verify/reproduce-clean.sh`; about 32 GB of disk, network access to GitHub and the Mathlib cache, about 11 min on the original machine). It contains no machine-local paths; every location is an environment variable with a portable default:
```
bash lean/lean-verify/reproduce-clean.sh 2>&1 | tee out-clean.log     # from the repository root
```

| variable | default | meaning |
|---|---|---|
| `WORKDIR_BASE` | `$HOME` | parent of the default `WORKDIR` |
| `WORKDIR` | `$WORKDIR_BASE/p2-verify-clean-<epoch>` | scratch directory; must not exist and must not be under `/tmp`; it is created by the script and deleted at the end (only if its last component is `p2-verify-clean-*`) |
| `KEEP` | `0` | `KEEP=1` keeps `WORKDIR` |
| `EVIDENCE` | `lean/lean-verify/out-clean` | where the logs and outputs of the run are copied |
| `SRC_P2`, `SRC_FB` | `lean/lean-p2`, `lean/fidelity-bridge` | the Lean sources that are copied into `WORKDIR` |
| `ORIG_TC_PATH` | `https://github.com/TauCetiProject/TauCeti` | the TauCeti git source in the copied Lake files, rewritten to the fresh clone `WORKDIR/tauceti-src` |
| `BASELINE` | `lean/lean-verify/out` if it holds an in-place run, else `lean/lean-verify/evidence/in-place` | reference run for the final hash comparison; a missing baseline file is a warning, not a failure |
| `USER_ELAN_HOME` | `$HOME/.elan` | optional user-level elan whose v4.37.0-rc1 binaries are hash-compared with the fresh ones; skipped if absent |
| `STOP_AFTER_COPY`, `STOP_AFTER_TOOLCHAIN` | unset | partial runs that stop before the toolchain install or before the Lake build |

The archived clean-room evidence (`lean/lean-verify/evidence/clean-room/`) was produced by the original version of this script, whose sha256 is recorded in `VERIFICATION.md`; the changes since then are listed in `evidence/PATH-NORMALIZATION.md`. They concern only parameters, robustness and safety checks, not the build or audit steps.

## AI assistance and responsibility

The proofs, the manuscript, the code and the formalisation were generated by AI agents (Anthropic Claude models) under the author's direction, and were checked by independent AI referees and by machine. No human expert has reviewed them. The author designed and directed the research process and takes full responsibility for the entire content of this work, including the correctness of its proofs, irrespective of how they were produced, as well as for its transparency, attribution and reproducibility. See paper §10 and Appendix A.
