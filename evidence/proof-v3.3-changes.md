# proof-v3.3.md: changes from proof-v3.2.md

Drafting agent (AI), 3 December 2026. proof-v3.2.md is unchanged (sha256 d7a98c95…cc73). Nothing was published, pushed or sent, and lean-p2 was not touched. The author line, the AI disclosure (§10), the date and the label "Draft, not peer reviewed" are kept. The header now reads "Draft v3.3".

Sources: referee4/REPORT.md (fourth AI referee) and referee4/check_r4.py; lean-stage3.md; lean-p2/P2/Theorem3.lean, lean-p2/P2/Statements/Basic.lean and lean-p2/axiom-audit.log; thm2-fidelity/REPORT.md; fidelity-bridge/REPORT.md; tauceti-audit/REPORT.md; lean-verify/VERIFICATION.md.

## A. The seven changes requested by referee 4

**A1. Remark 2.6, inputs (gap).**
- *Change.* P is now defined as P := 1/v ∈ R[[t]], with P = ℓ′ as a consequence of (I2). The closing paragraph now lists both facts the in-R route needs:
  - P ∈ 1 + pR[[t]], used in Steps 1 and 3 of the Key Lemma;
  - the shape of P mod t^q, which gives Lemma 2.1 or 2.1′.
  For G₂ both are read off from ℓ′, via (I2) and (I5). A pointer to the new in-R derivation in Remark 5.3 is added for the z-coordinate case.
- *Why.* Referee: the Key Lemma also needs P ∈ 1 + pR[[t]] in every degree, not just the shape mod t^q, so "only the shape" understated the inputs.

**A2. Attainment wording on [BK] (error): Remark 2.7(iii), (iv) and §8.3.**
- *Change.* "[BK] state no attainment or exactness result" and "Neither it nor Props. 3.3 and 3.5 asserts that a bound is attained" are now restricted to the derivative bound of [BK, Prop. 3.5]. The text says that Prop. 3.3 has an equality case and Prop. 3.4 computes ρ exactly, that these concern the factorial inequality and ρ, not derivative values, and that the equality case does not transfer. §8.3 is changed the same way.
- *Why.* Referee E1: the old wording was literally false. The equality condition is not spelled out in the text, because we did not read it ourselves; the referee gives it as i ≡ −1 (mod q).

**A3. Remark 2.7(iv): "distribution" and "(p odd)".**
- *Change.* "measure μ_φ" becomes "distribution μ_φ (BK's term; for general K it need not be a measure)". "(p odd)" is added for [BK, §5] in Remark 2.7(iv) and in §8.3. §8.3 already said "distribution".
- *Why.* Referee E2. "(p odd)" was optional and is taken on the referee's reading of [BK, §5].

**A4. Remark 5.3 and §9.1: "unique polynomial of degree ≤ q−1".**
- *Change.* "the unique series with z(0) = 0 and dz/dt ≡ P (mod t^{q−1})" becomes "the unique polynomial of degree ≤ q−1 with …". §9.1 gets the same fix.
- *Why.* As a series, z is not unique: any terms of degree ≥ q could be added. The Lean definition `IsGoodCoord` sets dz/dt equal to the truncation of ℓ′, so z has degree ≤ q−1. Uniqueness is proved in Lean (`isGoodCoord_unique`) and in thm2-fidelity.

**A5. Remark 5.2: "supersedes" only for Lubin–Tate groups.**
- *Change.* The text now says that Theorem 3 supersedes the remark for Lubin–Tate groups, but not for general R → R′. It adds the referee's example: R = Z_p[X], R′ = Z_p[X^{±1}], F = X^{−1}G₂(Xx, Xy), isomorphic to G₂ over R′ by φ = Xt, with a_q(F) = X^{q−1}a_q(G₂) not a unit mod p. Proposition 6.5(2) still applies, since X^{q−1} is not nilpotent in F_p[X].
- *Checked by the drafting agent.*
  - F has coefficients c_{ij}X^{i+j−1} with i + j ≥ 1, so it is integral over R.
  - G₂(Xx, Xy) = X·F(x, y), so φ = Xt is an isomorphism F → G₂, with c = X ∈ R′^×.
  - (5.2.1) holds for Z_p[X] ⊂ Z_p[X^{±1}].
  - [p]_F(t) = X^{−1}[p]_{G₂}(Xt), so a_q(F) = X^{q−1}a_q(G₂).

**A6. Remark 4.3: p = 3 data and the list of inputs.**
- *Change.* The text adds that at p = 3 every order n ≤ 200 has a leading-term witness, so the heuristic is not yet visible in that range. The last sentence now lists all the p-adic inputs: v ≡ 1 (mod p), the shape of P mod t^q, and w ≡ 1 (mod p) (Lemma 2.2).
- *Source of the p = 3 count.* The count is not in the §7 package. I reran `python3 -I referee4/check_r4.py`, which gave "[4.3] p=3, n<=200: orders with no leading-term witness: 0", and the p = 2 figure of 93 (first n = 46) agrees with s05. Because of this, the header sentence and §7 now name this one exception to "every numerical claim is reproduced by the package", and Appendix A records the source. The alternative was to extend the package, which was outside this task.

**A7. Citations.**
- *Change.* Corollary 6.0 now cites only [Si, Ch. IV, §7, Prop. 7.2]. [Fr] is removed from the proof and from the references. The [Si] entry loses its dagger and "not checked" note, and records that an AI referee checked it against an OCR copy of Ch. IV, §7.
- *Why.* The referee verified [Si] but could not access Fröhlich LNM 74. I could not verify the [Fr] chapter either, so following the instruction it is dropped.

**Optional item: in-R derivation of the shape of P^{(z)} (new third item of Remark 5.3).**
- *The argument.*
  - Since D is intrinsic, P^{(z)}(z(t))·dz/dt = P(t) in R[[t]].
  - dz/dt is the truncation of P below degree q−1, a polynomial of degree ≤ q−2 in 1 + pR[t].
  - So P^{(z)}(z(t)) ∈ 1 + pR[[t]], and it is ≡ 1 mod t^{q−1}.
  - The t^{q−1} coefficient gives c = P_{q−1} = p·(pb), because dz/dt has no t^{q−1} term and all lower coefficients of P^{(z)}(z(t)) vanish.
- *Text changes.* The remark's opening sentence and closing paragraph are adjusted. The first two items are still credited to the Lean work, and the third is marked as added in v3.3.
- *Why.* This is short and self-contained, and it supplies both inputs of A1 in the coordinate z without using ℓ over K. "D is intrinsic" points to Step G, which is proved through logarithms. The Lean proof has its own lemma for this step, but the text does not claim that it matches.

## B. Lean status (§9.1, §10, Appendix A)

Each item was checked against the files, not taken from the task prompt.

**B1. Theorem 3 is machine-checked: exact-minimum claim only.**
- *What the files show.*
  - lean-p2/P2/Theorem3.lean proves `theorem3 (p : ℕ) : Theorem3Spec p`, and P2.lean imports P2.Theorem3.
  - grep finds no sorry in P2/; the only mention is a comment in Statements/Basic.lean.
  - lean-p2/axiom-audit.log has 59 entries, all `[propext, Classical.choice, Quot.sound]`, including P2.theorem3 and P2.typicalizationHyp.
  - lean-stage3.md (Completion section) agrees.
- *What `Theorem3Spec` contains* (Statements/Basic.lean). It covers commutative F (`[F.IsComm]`) over R : Type with IsZpLocal, p-torsion-free and ¬IsUnit p, under (H2) and AqUnitModP, and concludes `MainStatement`, i.e. ExactMin for all n ≥ 1.
- *Not covered.* §9.1 therefore says plainly that Theorem 3(1) (the ⌈k/2⌉ bound), the ψ^{r(n)} and ψ′ witness clauses, the unit law (3), part (4), Corollary 6.0 and §6.3 are not formalised, as lean-stage3.md §2 and §5 state.
- *Proof route.* The route differences are recorded: Steps A and C come from TauCeti, Step B is done mod p, and Step E is proved only to p ∣ μ_k. Because of this, Lemma 6.2 as proved in the paper is described as not formalised.

**B2. Theorem 2 fidelity.**
- thm2-fidelity/REPORT.md gives the verdict "faithful, with notes".
- The notes recorded in §9.1 and Appendix A are: universe `Type`; U(n+q−1) not stated separately; IsComm explicit.
- The statement that the bridge does not cover Theorem2Spec comes from fidelity-bridge/REPORT.md and VERIFICATION.md "Not checked".

**B3. Theorem 3 fidelity.**
- From fidelity-bridge/REPORT.md:
  - A_general ↔ Theorem3Spec holds for all p, at universe 0.
  - B's Q_general ↔ Theorem3Spec holds for prime p only, because B has no primality hypothesis.
- From VERIFICATION.md §4: new corollaries derive A's general and Witt-vector statements, and B's Q_general (prime p), Q and Q_Zp, from P2.theorem3.
- I did not describe the A_W corollary as a formalisation of Corollary 6.0. A's hypotheses there are (H2)-type conditions, not "exact height two over the residue field".

**B4. The TauCeti audit** (tauceti-audit/REPORT.md). The existing description is kept. It now says that the audit covered the TauCeti declarations used at the time, and that the full verification extends the audit to the complete closure.

**B5. The full verification** (lean-verify/VERIFICATION.md, which existed when this was finished, so the `[[LEAN-VERIFY]]` placeholder was not needed). It is stated as follows:
- 14 roots; every closure contains only the three axioms, with no sorryAx, native_decide, trustCompiler, partial or unsafe constants, and no non-core extern, implemented_by or opaque constants.
- Union closure of 34094 constants.
- Library scans: P2 347 declarations, bridge 306, TauCeti 216 modules with 6976 declarations.
- nanoda: "Checked 34684 declarations with no errors".
- Negative controls rejected.
- Clean-room rebuild from a fresh TauCeti clone at 7b5e8b3: 216, 19 and 14 modules compiled from source, with identical export hash, source hashes, TauCeti tree and nanoda result.

Its "Not checked" items are listed in §9.1 and Appendix A:
- no second kernel besides nanoda;
- Mathlib oleans taken from the cache, not rebuilt;
- Mathlib and core sources not scanned;
- statement fidelity not re-reviewed, with Theorem2Spec covered only by thm2-fidelity.

I also checked out-clean.log and out/run-audit.log, and both agree with the report.

**B6. Section changes.**
- *§9.1.* Rewritten as: machine-checked items, Theorem 3 scope and route, axioms, full verification, dependency, statement fidelity, caveats. The summary sentence now limits the machine-checked claim to Theorems 1, 2 and the exact-minimum claim of Theorem 3.
- *§10.* Updated the same way. It names what is not formalised, and says that fidelity was reviewed by AI only and that no human has reviewed the formalisation.
- *Appendix A, table.*
  - The Stage 2′ row no longer says the fidelity review is pending.
  - The "Theorem 3 (Lean) — Not verified" row is replaced by a Stage 3 row.
  - New rows: Theorem 2 fidelity, Theorem 3 fidelity, the full verification, the fourth referee, and the v3.3 changes (marked "Not yet independently reviewed").
  - The v3.2-changes row now points to the fourth referee.
- *Appendix A, outstanding list.*
  - Removed as done: the check of the v3.2 changes and the [Si]/[Fr] citation; the Theorem 2 fidelity review; completion of Theorem 3; the clean-room rebuild.
  - Kept: human expert reading; first-hand [K81]; independent reruns (now also of the Lean verification).
  - Added: an independent check of the v3.3 changes, and an optional Lean item for what remains unchecked or unformalised (a human reading of the formal statements, a further kernel, Mathlib from source, the rest of Theorem 3, Corollary 6.0, §6.3).
- *A.1.* A v3.2 → v3.3 entry was added, and "(this version)" was moved to it.
