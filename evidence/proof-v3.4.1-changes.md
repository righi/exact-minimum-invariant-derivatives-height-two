# proof-v3.4.1.md: changes from proof-v3.4.md

*3 December 2026.* `proof-v3.4.md` is unchanged (sha256 `c66b7cbef6657fe04c4bcd0dd6c9c8516df1a8a7a714a97f8a2ff6fdba62adb8`); so is `proof-v3.3.md` (sha256 `cd18c850b4bfe6ed98be33948cfe41c035431db97dc4cfdccd2339ae9dd64f3c`). `proof-v3.4.1.md` sha256 `32a56d1b4914880546f8daf4e44d45df5b1d4f37b02870b5bf8e07d237ae9227`.

**Presentational fixes only. No theorem, lemma, proof, formula or numerical claim was changed.** The edits come from the study-guide audit (STUDY-GUIDE-v3.4.md §8, points 13–16, and §9) and the clean-room rebuild (CLEANROOM-v3.4.md). They touch only the title block, §9.1 (two sentences, one new caveat item, one row of Table 1, the closing paragraph) and Appendix A.

Every edit was applied by a script (`latex/apply-v3.4.1.py`): each "before" string occurs exactly once in the file and is replaced by "after". The same edits were applied to the Markdown and to the LaTeX parts (`latex/parts/*.tex`); the LaTeX of v3.4 is kept in `latex/archive-v3.4/`.

One further change is LaTeX-only (L1 below) and does not change the text.

Repository-only change (not in the manuscript): SCOPE.md now says 64 declarations, not 63, and cites the evidence for `P2.coeff_one_of_isGoodCoord` (STUDY-GUIDE-v3.4.md §8 point 14); its table was updated by E3 and is identical to Table 1.


## E1

*Reason.* Version label.


**File:** `proof-v3.4.1.md`

**Before:**

> *Draft v3.4, 3 December 2026.

**After:**

> *Draft v3.4.1, 3 December 2026.


**File:** `latex/parts/frontnote.tex`

**Before:**

> \emph{Draft v3.4 (LaTeX edition), 3 December 2026.

**After:**

> \emph{Draft v3.4.1 (LaTeX edition), 3 December 2026.


## E2

*Reason.* STUDY-GUIDE-v3.4.md §8 point 15 (task fix 3): the two TauCeti lemmas cited for the on-paper ψ identification lie outside the nanoda closure (evidence: repo-rebuild-v3.4/scope/nanoda-closure-membership.txt and the clean-room audit: OUT for both; `#print axioms`: the standard three, lean-verify/out-cleanroom-v3.4/logs/d-scope-axioms.log). SCOPE.md already said so; the manuscript did not.


**File:** `proof-v3.4.1.md`

**Before:**

> keeps exactly the terms of ℓ_F of degree p^k (`log_pTypicalFormalGroup`, `coeff_log_pTypicalFormalGroup_of_prime`).

**After:**

> keeps exactly the terms of ℓ_F of degree p^k (TauCeti's `log_pTypicalFormalGroup` and `coeff_log_pTypicalFormalGroup_of_prime`; both lie outside the nanoda closure of the 14 audited roots, and `#print axioms` reports exactly propext, Classical.choice and Quot.sound for each).


**File:** `latex/parts/s9.tex`

**Before:**

> keeps exactly the terms of $\ell_F$ of degree $p^k$ (\lean{log\_pTypicalFormalGroup}, \lean{coeff\_log\_pTypicalFormalGroup\_of\_prime}).

**After:**

> keeps exactly the terms of $\ell_F$ of degree $p^k$ (TauCeti's \lean{log\_pTypicalFormalGroup} and \lean{coeff\_log\_pTypicalFormalGroup\_of\_prime}; both lie outside the \lean{nanoda} closure of the 14 audited roots, and \lean{\#print axioms} reports exactly \lean{propext}, \lean{Classical.choice} and \lean{Quot.sound} for each).


## E3

*Reason.* Task fix 3: flag the same two lemmas in Table 1. They are not added to the declaration column, because they do not formalise any clause of Theorem 3(2); the row records that the on-paper identification cites them and gives their audit status.


**File:** `proof-v3.4.1.md`

**Before:**

> the witnesses ψ^{r(n)} and ψ′^{r(n)} are not formalised. | axioms: the standard three; nanoda: all listed |

**After:**

> the witnesses ψ^{r(n)} and ψ′^{r(n)} are not formalised. The on-paper identification of the Lean witness with ψ^{r(n)} (§9.1) also cites TauCeti's `log_pTypicalFormalGroup` and `coeff_log_pTypicalFormalGroup_of_prime`; no formal claim depends on them. | axioms: the standard three (also for the two TauCeti lemmas); nanoda: all listed except the two TauCeti lemmas |


**File:** `latex/parts/scope-table.tex`

**Before:**

> the witnesses $\psi^{r(n)}$ and $\psi'^{r(n)}$ are not formalised. & axioms: the standard three; nanoda: all listed\\

**After:**

> the witnesses $\psi^{r(n)}$ and $\psi'^{r(n)}$ are not formalised. The on-paper identification of the Lean witness with $\psi^{r(n)}$ (\S9.1) also cites TauCeti's \lean{log\_pTypicalFormalGroup} and \lean{coeff\_log\_pTypicalFormalGroup\_of\_prime}; no formal claim depends on them. & axioms: the standard three (also for the two TauCeti lemmas); nanoda: all listed except the two TauCeti lemmas\\


## E4

*Reason.* STUDY-GUIDE-v3.4.md §8 point 16 (task fix 4): the clean-room rebuild (CLEANROOM-v3.4.md) compiled Mathlib from source in the fidelity-bridge root; all 8750 Mathlib oleans, and the 417 dependency oleans present in both roots (batteries 200, aesop 132, Qq 14, plausible 13, proofwidgets 16, importGraph 38, LeanSearchClient 4), are byte-identical to the cached oleans of the lean-p2 root; 0 differ. The caveat about the earlier verification is kept, qualified, and a new caveat item records the new evidence.


**File:** `proof-v3.4.1.md`

**Before:**

> the Mathlib build artefacts came from the Mathlib cache (`lake exe cache get`) and were not rebuilt from source, although nanoda re-checks the Mathlib declarations in the closure;

**After:**

> the Mathlib build artefacts came from the Mathlib cache (`lake exe cache get`), although nanoda re-checks the Mathlib declarations in the closure, and a later rebuild from source found them byte-identical (next item);


**File:** `latex/parts/s9.tex`

**Before:**

> the Mathlib build artefacts came from the Mathlib cache (\lean{lake exe cache get}) and were not rebuilt from source, although \lean{nanoda} re-checks the Mathlib declarations in the closure;

**After:**

> the Mathlib build artefacts came from the Mathlib cache (\lean{lake exe cache get}), although \lean{nanoda} re-checks the Mathlib declarations in the closure, and a later rebuild from source found them byte-identical (next item);


**File:** `proof-v3.4.1.md`

**Before:**

> - The fidelity checks above were made by AI agents, not by a human.

**After:**

> - *Mathlib rebuilt from source* (CLEANROOM-v3.4.md, AI agent with scripts, 3 December 2026). A clean-room rebuild from a fresh clone of the repository, with a fresh toolchain and every Lean command in an empty environment, used two Lake roots. In one, the Mathlib cache was downloaded; in the other, no cache was used, and Mathlib and all its dependencies were compiled from source. All 8750 Mathlib oleans compiled from source are byte-identical to the cached ones, as are the 417 oleans of its dependencies present in both roots; none differs. In that run the audit passed again, with the same export hash and the same nanoda result. Mathlib and core sources were still not scanned.
> - The fidelity checks above were made by AI agents, not by a human.


**File:** `latex/parts/s9.tex`

**Before:**

> \item The fidelity checks above were made by AI agents, not by a human.

**After:**

> \item \emph{Mathlib rebuilt from source} (\file{CLEANROOM-v3.4.md}, AI agent with scripts, 3 December 2026). A clean-room rebuild from a fresh clone of the repository, with a fresh toolchain and every Lean command in an empty environment, used two Lake roots. In one, the Mathlib cache was downloaded; in the other, no cache was used, and Mathlib and all its dependencies were compiled from source. All 8750 Mathlib oleans compiled from source are byte-identical to the cached ones, as are the 417 oleans of its dependencies present in both roots; none differs. In that run the audit passed again, with the same export hash and the same \lean{nanoda} result. Mathlib and core sources were still not scanned.
> \item The fidelity checks above were made by AI agents, not by a human.


## E5

*Reason.* STUDY-GUIDE-v3.4.md §8 point 13 (task fix 2): since v3.4 Table 1 has five categories and no "no" marks. The wording now refers to the category "Not formalised" and to the clauses named as not formalised in the other rows.


**File:** `proof-v3.4.1.md`

**Before:**

> §6.3 and every statement marked "no" in Table 1 are not formally verified;

**After:**

> §6.3, every statement in the category "Not formalised" of Table 1 and every clause that Table 1 names as not formalised are not formally verified;


**File:** `latex/parts/s9.tex`

**Before:**

> \S6.3 and every statement marked ``no'' in Table~\ref{tab:scope} are not formally verified;

**After:**

> \S6.3, every statement in the category ``Not formalised'' of Table~\ref{tab:scope} and every clause that Table~\ref{tab:scope} names as not formalised are not formally verified;


## E6

*Reason.* Verification record: the clean-room rebuild and the v3.4.1 changes, as rows of Appendix A.


**File:** `proof-v3.4.1.md`

**Before:**

> | Drafting agent; Lean status checked against the Lean and TauCeti sources | **Not yet independently reviewed.** No mathematical statement or proof was changed. |

**After:**

> | Drafting agent; Lean status checked against the Lean and TauCeti sources | **Not yet independently reviewed.** No mathematical statement or proof was changed. |
> | Clean-room rebuild with Mathlib from source (v3.4.1) | Fresh clone of the repository at the v3.4 commit; fresh elan and toolchain; every Lean command in an empty environment; Mathlib cache downloaded in one Lake root, Mathlib and its dependencies compiled from source in the other; byte comparison of the oleans; the audit script; `#print axioms` on 64 declarations cited in Table 1, §9.1 and the repository's SCOPE.md | AI agent with scripts, 3 December 2026 (CLEANROOM-v3.4.md) | **All checks passed.** All 8750 Mathlib oleans compiled from source are byte-identical to the cached ones, and so are the 417 dependency oleans present in both roots; export hash, source hashes and nanoda result ("Checked 34684 declarations with no errors") identical to the in-place run; all 64 declarations use exactly propext, Classical.choice, Quot.sound. Not checked: no kernel other than Lean's and nanoda; Mathlib and core sources not scanned. |
> | **Changes made in v3.4.1** | Presentation only: in §9.1, the closing paragraph worded by Table 1's categories, the audit status of the two TauCeti lemmas cited for the ψ identification, and the Mathlib-cache caveat; the Theorem 3(2) row of Table 1; this appendix | Drafting agent; checked against CLEANROOM-v3.4.md and the clean-room audit output | **Not yet independently reviewed.** No mathematical statement or proof was changed. |


**File:** `latex/parts/s10-A.tex`

**Before:**

> & Drafting agent; Lean status checked against the Lean and TauCeti sources & \textbf{Not yet independently reviewed.} No mathematical statement or proof was changed.\\

**After:**

> & Drafting agent; Lean status checked against the Lean and TauCeti sources & \textbf{Not yet independently reviewed.} No mathematical statement or proof was changed.\\
> Clean-room rebuild with Mathlib from source (v3.4.1) & Fresh clone of the repository at the v3.4 commit; fresh elan and toolchain; every Lean command in an empty environment; Mathlib cache downloaded in one Lake root, Mathlib and its dependencies compiled from source in the other; byte comparison of the oleans; the audit script; \lean{\#print axioms} on 64 declarations cited in Table~\ref{tab:scope}, \S9.1 and the repository's \file{SCOPE.md} & AI agent with scripts, 3 December 2026 (\file{CLEANROOM-v3.4.md}) & \textbf{All checks passed.} All 8750 Mathlib oleans compiled from source are byte-identical to the cached ones, and so are the 417 dependency oleans present in both roots; export hash, source hashes and \lean{nanoda} result (``Checked 34684 declarations with no errors'') identical to the in-place run; all 64 declarations use exactly \lean{propext}, \lean{Classical.choice}, \lean{Quot.sound}. Not checked: no kernel other than Lean's and \lean{nanoda}; Mathlib and core sources not scanned.\\
> \textbf{Changes made in v3.4.1} & Presentation only: in \S9.1, the closing paragraph worded by Table~\ref{tab:scope}'s categories, the audit status of the two TauCeti lemmas cited for the $\psi$ identification, and the Mathlib-cache caveat; the Theorem~3(2) row of Table~\ref{tab:scope}; this appendix & Drafting agent; checked against \file{CLEANROOM-v3.4.md} and the clean-room audit output & \textbf{Not yet independently reviewed.} No mathematical statement or proof was changed.\\


## E7

*Reason.* Appendix A outstanding items: item 4 now includes the v3.4.1 changes; item 5 records that the rebuild of Mathlib from source has been done.


**File:** `proof-v3.4.1.md`

**Before:**

> 4. An independent check of the v3.3 and v3.4 changes (

**After:**

> 4. An independent check of the v3.3, v3.4 and v3.4.1 changes (


**File:** `latex/parts/s10-A.tex`

**Before:**

> \item An independent check of the v3.3 and v3.4 changes (

**After:**

> \item An independent check of the v3.3, v3.4 and v3.4.1 changes (


**File:** `proof-v3.4.1.md`

**Before:**

> a check by a further kernel (lean4lean or leanchecker); a rebuild of Mathlib from source; formalisation

**After:**

> a check by a further kernel (lean4lean or leanchecker); a rebuild of Mathlib from source (done for v3.4.1: see the row "Clean-room rebuild with Mathlib from source" above); formalisation


**File:** `latex/parts/s10-A.tex`

**Before:**

> (\lean{lean4lean} or \lean{leanchecker}); a rebuild of Mathlib from source; formalisation

**After:**

> (\lean{lean4lean} or \lean{leanchecker}); a rebuild of Mathlib from source (done for v3.4.1: see the row ``Clean-room rebuild with Mathlib from source'' above); formalisation


## E8

*Reason.* Revision history.


**File:** `proof-v3.4.1.md`

**Before:**

> - *v3.3 → v3.4* (this version).

**After:**

> - *v3.3 → v3.4*.


**File:** `proof-v3.4.1.md`

**Before:**

> The full list of edits is in proof-v3.4-changes.md.


**After:**

> The full list of edits is in proof-v3.4-changes.md.
> - *v3.4 → v3.4.1* (this version). Presentation only; no mathematical statement, proof, formula or numerical claim was changed. In §9.1 the closing paragraph now refers to the categories of Table 1 (it referred to "no" marks, which the five-category table of v3.4 no longer has); the Theorem 3 bullet and the Theorem 3(2) row of Table 1 state that TauCeti's `log_pTypicalFormalGroup` and `coeff_log_pTypicalFormalGroup_of_prime` lie outside the nanoda closure; the Mathlib-cache caveat records the clean-room rebuild in which Mathlib was compiled from source and its oleans were found byte-identical to the cached ones (CLEANROOM-v3.4.md), which is also recorded in the table above. The full list of edits is in proof-v3.4.1-changes.md.
> 


**File:** `latex/parts/s10-A.tex`

**Before:**

> \item \emph{v3.3 $\to$ v3.4} (this version).

**After:**

> \item \emph{v3.3 $\to$ v3.4}.


**File:** `latex/parts/s10-A.tex`

**Before:**

> (insert after the v3.3 -> v3.4 item)

**After:**

> \item \emph{v3.4 $\to$ v3.4.1} (this version). Presentation only; no mathematical statement, proof, formula or numerical claim was changed. In \S9.1 the closing paragraph now refers to the categories of Table~\ref{tab:scope} (it referred to ``no marks, which the five-category table of v3.4 no longer has); the Theorem~3 bullet and the Theorem~3(2) row of Table~\ref{tab:scope} state that TauCeti's \lean{log\_pTypicalFormalGroup} and \lean{coeff\_log\_pTypicalFormalGroup\_of\_prime} lie outside the \lean{nanoda} closure; the Mathlib-cache caveat records the clean-room rebuild in which Mathlib was compiled from source and its oleans were found byte-identical to the cached ones (\file{CLEANROOM-v3.4.md}), which is also recorded in the table above. The full list of edits is in \file{proof-v3.4.1-changes.md}.


## L1 (LaTeX only)

*Reason.* The v3.4 build log contained two pdfTeX warnings, "destination with the same identifier (name{table.1}) has been already used" and the same for table.2. They come from `\setcounter{table}{0}` before Table 1, which made the uncaptioned longtables and Table 1 share hyperref anchor names. Output text is unchanged (Table 1 is still numbered 1).

**File:** `latex/parts/scope-table.tex`. Before `\setcounter{table}{0}`: save the counter in `ptwosavedtable` and set `\renewcommand{\theHtable}{scope.\arabic{table}}` (local to the table's group); after `\end{longtable}`: restore the counter.

## Build and checks

- `latexmk -pdf main.tex` (TeX Live 2025): 0 LaTeX warnings, 0 pdfTeX warnings, 0 undefined references or citations, 0 overfull or underfull boxes, 0 BibTeX warnings; 46 pages. The pdfTeX message "ignored error: Infinite glue shrinkage found in box being split" (longtable page breaks; not a warning) remains, as in v3.3 and v3.4.
- Fidelity check (`latex/fidelity/`, README there): references 23/23 identical; body, letters and digits, 50 difference blocks (43 in v3.4); a multiset comparison with the v3.4 results shows only six new "1"s of "Table 1" (produced by `\ref`) and the counter name of L1. No word differs.
