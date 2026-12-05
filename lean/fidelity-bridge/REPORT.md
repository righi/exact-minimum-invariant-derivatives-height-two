# Fidelity bridge: lean-p2 vs Formalizer A vs Formalizer B

AI Lean work, 2026-12-03. The agent was blocked from writing this file, so the orchestrator saved the report and re-verified it:
- `lake build` succeeded (18823 jobs).
- 107 `#print axioms` lines: 106 show [propext, Classical.choice, Quot.sound]; 1 (span_ne_top_iff) shows [propext, Quot.sound].
- No sorry, native_decide, axiom or unsafe in FidelityBridge/.
- tauceti-src: HEAD 7b5e8b3, git status clean, fsck clean.

**Setup:** path dependency on ../lean-p2. A's and B's files were copied byte-for-byte (sha256 match) with **no adaptations**; they compile unchanged on Mathlib 9a422c5b. Bridge sources: FidelityBridge/{Basic,Hyp,General,Honda,Extra,Audit}.lean, 972 lines.

## Results
1. **Normalisations are equivalent.**
   - invVec/invDeriv: rfl; (Dⁿf)(0) agrees.
   - vp: rfl. `le_vp_iff` and `vp_eq_iff` hold in any commutative ring.
   - Exponent: katzA = a2 = a2Source = A. This needs the new bound `E2_le_A` and settles an open claim in A's READING §2.
   - MainStatement ↔ A's LowerBound∧Attained for all n; ↔ B's ExactMinAt given ¬IsUnit p (B's n = 0 case equals ¬IsUnit p).
2. **Hypotheses are equivalent.** IsZpLocal ↔ A's and B's forms. span ≠ ⊤ ↔ ¬IsUnit. (H₂) and the unit condition are equivalent under IsComm, which all specs assume. A's [p]-series recursion equals ours only under IsComm.
3. **Honda.**
   - A's and B's Honda hypotheses hold **iff** F = TauCeti.hondaFormalGroup p 2, over ℤ_[p] and ℤ_(p). This is the machine-checked non-vacuity both READINGs flagged as missing.
   - A's KatzMinQuestion_Honda_Zp/Zloc and B's Q_Honda are derived from P2.mainStatement_honda(_padicInt), with converses, so the three Honda statements are equivalent over ℤ_[p].
   - The general hypotheses are jointly satisfiable over ℤ_[p] and over W(k).
4. **General statements.**
   - A_general ↔ Theorem3Spec for all p.
   - B's Q_general ↔ Theorem3Spec for prime p. B lacks `p.Prime`, so for composite p only Q_general → Theorem3Spec holds (ℤ_[2] satisfies B's ring hypothesis at "p = 4"; Q_general 4 is undecided).
   - A's universe: the equivalence is proved at u = 0 only.
   - The W(k) and ℤ_p versions are implied by the general form.
5. **No hidden conclusion.**
   - No hypothesis mentions D, iterates, A(n) or valuations.
   - The hypothesis sets are jointly satisfiable.
   - Dropping the unit condition makes the statement false (𝔾ₐ over ℤ_[2], n = 4: `theorem3Spec_without_unit_false`).

**Caveat:** lean-p2 gained Theorem2Spec and related definitions while this ran. The definitions the bridge uses are textually unchanged. The bridge was built against Basic.lean sha256 8966c417…924b and Theorem1.lean 0676868a…7970. Theorem2Spec is NOT covered by this bridge.
