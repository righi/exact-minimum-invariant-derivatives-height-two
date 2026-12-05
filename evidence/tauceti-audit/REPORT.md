# TauCeti upstream trust audit (commit 7b5e8b3f): no trust problem found

AI audit, 2026-12-03. The agent was blocked from writing this file, so the orchestrator saved it here and re-ran `bash scripts/run-audit.sh` the same day: the result was "== ALL CHECKS PASSED", nanoda reported "Checked 21742 declarations with no errors", and the clone's git status was clean.

**Pins:** TauCeti 7b5e8b3fe214415f72518501b9849f00d27d83ab (tree 321cd64f…), Lean v4.37.0-rc1, Mathlib 9a422c5b…, lean4export 3.1.0, nanoda_bin 0.4.31.

## Summary
- **Axioms:** all 44 audited roots depend on exactly [Classical.choice, Quot.sound, propext].
- **Forbidden constructs:** no sorryAx, ofReduceBool/ofReduceNat, partial/unsafe constants, or non-core extern/implemented_by/opaque constants in any closure.
- **TauCeti library:** no `axiom` declarations in any of the 226 imported modules. Source scan: 0 code hits and 0 set_option lines.
- **nanoda (hard-error configuration, P1's config verbatim):** "Checked 21742 declarations with no errors". Export sha256: 2eb3bbe17a1d6228147e5412000188f533ade18b738b32a33435ac2be6152a92.
- **Negative controls** (axiom bogus, sorry): rejected by the compiler, the scan, the closure audit and nanoda.
- **Union closure:** 21287 constants (Mathlib 14423, core 6215, TauCeti 509 in 40 modules, Batteries 139, Aesop 1).
- **Integrality:** the Hazewinkel functional-equation integrality proof sits inside the closure of the definition `hondaFormalGroup`, via Exists.choose. That makes the definition noncomputable but sound.

## Roots audited
- **Logarithm.Basic:** 14, including invariantDerivation, log, exp, invariantDerivation_log, subst_toPowerSeries_log.
- **Exponential.Basic:** all 4 declarations, including constantCoeff_iterate_invariantDerivation.
- **Honda:** 8, including hondaFormalGroup, log_hondaFormalGroup, natCast_dvd_nsmulSeries_hondaFormalGroup_sub.
- **Hazewinkel / functional equation:** 7.
- **NSMul:** 4.
- **Taylor tools:** coeff_subst_X_add_X and hasseDeriv lemmas (7).

Per-root details are in `out/audit-clean.log` and `out/closure/`.

## Statement audit (`Spec.lean`; Mathlib-only statements)
- **invariantDerivation:** = ∂₁F(0,T)·d/dT. Checks proved: 𝔾ₐ gives d/dT and 𝔾ₘ gives (1+T)d/dT. Bridge to the paper's ∂₂F(T,0) proved for commutative F; Honda is commutative.
- **log:** characterised by log(0) = 0 and log′·∂₁F(0,T) = 1 over ℚ-algebras. log 𝔾ₐ = X, log 𝔾ₘ = Mathlib's log, and log is additive along F.
- **(I3):** (Dⁿg)(0) = n![zⁿ]g(exp z).
- **Honda:** log coefficients are p^{−k} at degrees p^{kh} and 0 elsewhere. Small cases checked. ℓ′ for h = 2 matches Stage 1's `hondaLogDeriv`, and [2](T) = T² over ZMod 2.
- **natCast_dvd_nsmulSeries_hondaFormalGroup_sub:** exactly p ∣ [p]_F − X^{p^h} over any commutative R.
- **nsmulSeries:** [n+1](T) = F([n](T), T), [2](T) = F(T,T), and [n] = nT for 𝔾ₐ.

## Licensing
- **TauCeti:** Apache-2.0, with no NOTICE file. Headers say "© 2026 The Tau Ceti contributors"; Hom/Basic.lean also names Wenrong Zou.
- **Use as a Lake dependency:** no obligation. Recommended line: "Depends on TauCeti (github.com/TauCetiProject/TauCeti, commit 7b5e8b3…, Apache-2.0, © The Tau Ceti contributors) and Mathlib (Apache-2.0)."
- **Copying TauCeti code:** ship the licence, keep the headers, and mark modified files.

## Not checked
- Mathlib and core sources were not scanned; they are covered only by the closure audit and nanoda.
- No second kernel besides nanoda (lean4lean and leanchecker are available but were not run).
- Group-law and exp coefficients were not computed directly.
- Only the listed declarations had their statements audited.
- TauCeti's own CI tools were not run.
- This was not a clean-room rerun; it reused hardlinked builds and the Mathlib cache.

Files: scripts/, out/, AuditLib.lean, Audit.lean, Spec.lean.
