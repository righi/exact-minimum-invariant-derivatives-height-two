# proof-v3.4.md: changes from proof-v3.3.md
*3 December 2026.* `proof-v3.3.md` is unchanged (sha256 `cd18c850b4bfe6ed98be33948cfe41c035431db97dc4cfdccd2339ae9dd64f3c`). `proof-v3.4.md` sha256 `c66b7cbef6657fe04c4bcd0dd6c9c8516df1a8a7a714a97f8a2ff6fdba62adb8`.
Every edit is listed below as before/after text, in the order applied (the script is mechanical: each "before" string occurs exactly the stated number of times in v3.3 and is replaced by "after"). **No theorem, lemma, proof, formula or numerical claim was changed.** The edits are attribution and bibliography corrections (NOVELTY-FINAL.md), the formalisation-status text of §9.1 (STUDY-GUIDE.md "Points to check" 3 and 4; RELEASE-PREP.md §2; the orchestrator's requirements A and B), and the record in §10 and Appendix A.
The same edits were applied to the LaTeX edition (`latex/parts/*.tex`, `latex/refs.bib`); in the LaTeX, the §9.1 headline, the Theorem 1 sentence, the route restrictions and the scope table already existed (LaTeX edition of v3.3), so M21, M22 and the table part of M25 change only the Markdown there, and the LaTeX table was revised to the same five-category form.
Not applied (optional in NOVELTY-FINAL): page pinpoints at ll. 35, 97, 101, 153, 740; "p. 5" for [AM]; mention of Berger 2612.01709 in §8.3; mention of [WB] Thm 15.4.2 (commit 94a6490).

## M1. Title block

*Reason.* Version label.

**Before:**

> *Draft v3.3, 3 December 2026.

**After:**

> *Draft v3.4, 3 December 2026.

## M2. Abstract, last paragraph

*Reason.* NOVELTY-FINAL §1.3/§4 item 2: K81 states the operator identity in congruence form, (3.17)–(3.18), p. 675.

**Before:**

> (Katz, as reproduced by Chellali for Katz's groups G(α); [Al] in general)

**After:**

> (for Katz's groups G(α), due to Katz in congruence form [K81, (3.17)–(3.18)] and reproduced in exact form by Chellali; [Al] in general)

## M3. §1.3, Known, operator-identity bullet

*Reason.* NOVELTY-FINAL §4 item 2: credit K81 (2.5.3), (3.17)–(3.18) for the congruence form; the exact form stays credited to Chellali's reproduction.

**Before:**

> For G(α) it is Katz's, as reproduced in [Ch, Prop. 2.3, (2.3.2) at n = 1, and (2.16)–(2.18)] (Chellali credits [K81]): D(p²) = D^{p²}/(p²)! + θD with pθ ≡ α (mod p²), which is our Lemma 2.1′.

**After:**

> For G(α) it is Katz's. Katz states it as a congruence, D^{p²} ≡ c·p^pD (mod p^{p+1}) with c a unit, in the p-adically completed algebra of invariant differential operators, so for all f [K81, (2.5.3), p. 670; (3.17)–(3.18), p. 675]. The exact form D(p²) = D^{p²}/(p²)! + θD with pθ ≡ α (mod p²), which is our Lemma 2.1′, is reproduced in [Ch, Prop. 2.3, (2.3.2) at n = 1, and (2.16)–(2.18)] (Chellali credits [K81]).

## M4. §1.3, Known, tie-classes bullet

*Reason.* NOVELTY-FINAL §4 item 3: Lemma 3.13 read first-hand (p. 674).

**Before:**

> the exponent comparison in the proof of [Ch, (2.7.3)], which Chellali credits to [K81, Lemma 3.13].

**After:**

> the exponent comparison in the proof of [Ch, (2.7.3)], which is [K81, Lemma 3.13, p. 674], as Chellali notes.

## M5. §1.3, Caveats

*Reason.* NOVELTY-FINAL §4 item 4: K81 now read in full.

**Before:**

> **Caveats.** Katz 1981 [K81] was not read first-hand (§8.2).

**After:**

> **Caveats.** Katz 1981 [K81] was read in full (§8.2).

## M6. §2, after the proof of Lemma 2.1

*Reason.* NOVELTY-FINAL §4 item 2 (l. 171).

**Before:**

> For Katz's groups G(α) the same identity, in the form Δ_q = D^q/q! + θD, is [Ch, Prop. 2.3, (2.3.2) at n = 1; displayed as (2.16)], credited there to Katz [K81];

**After:**

> For Katz's groups G(α), Katz states the identity as a congruence, D^{p²} ≡ c·p^pD (mod p^{p+1}) with c a unit, in the p-adically completed algebra of invariant differential operators, hence for all f [K81, (2.5.3), p. 670; (3.17)–(3.18), p. 675]. Its exact form Δ_q = D^q/q! + θD is [Ch, Prop. 2.3, (2.3.2) at n = 1; displayed as (2.16)], credited there to Katz [K81];

## M7. §2, comparison after Claim 2.4

*Reason.* NOVELTY-FINAL §4 item 3 (l. 215).

**Before:**

> (credited there to [K81, Lemma 3.13])

**After:**

> (this check is [K81, Lemma 3.13, p. 674], as Chellali notes)

## M8. Remark 2.7(ii) and Remark 5.2 (2 occurrences)

*Reason.* NOVELTY-FINAL §3, [Hz79]: the conclusion [π](X) ≡ X^q mod π is the sentence after (5.4), p. 77.

**Before:**

> [p]_{G₂} ≡ t^q (mod p) [Hz79, (5.4)]

**After:**

> [p]_{G₂} ≡ t^q (mod p) [Hz79, §5, (5.4) and the sentence after it, p. 77]

## M9. Remark 5.2

*Reason.* NOVELTY-FINAL §3, [LT65]: add [Hz79, §5, p. 77] for the strict-isomorphism claim (l. 419).

**Before:**

> By Lubin–Tate theory [LT65], all Lubin–Tate groups

**After:**

> By Lubin–Tate theory [LT65] (see also [Hz79, §5, p. 77]), all Lubin–Tate groups

## M10. §5, Examples, Katz's G(α)

*Reason.* NOVELTY-FINAL §1.3 and §4 item 1: existence of G(α) is in K81 (2.2), pp. 669–670, via the twist X → βX of the Lubin–Tate group of (2.1).

**Before:**

> It was introduced by Katz [K81] (the zbMATH review of [K81], Zbl 0559.14032, describes the formal group studied there by this p-series), and Chellali

**After:**

> Katz [K81, (2.2), pp. 669–670] defines G(α) over the ring of integers R of any finite extension of Q_p, for every unit α ∈ R^× (and at every height, with X^{p^h} in place of X^{p²}). He obtains its existence from the Lubin–Tate group G with [p](X) = pX + X^{p²} [K81, (2.1)] by the change of parameter X → βX, where β^{p²−1} = α. Chellali

## M11. §5, Examples, Katz's G(α)

*Reason.* NOVELTY-FINAL §4 item 1: remove the wrong statement that the existence statement is not in K81. The integrality argument sketched in NOVELTY-FINAL ("our check, not Katz's text") is NOT added, to change no mathematics; integrality stays cited to [K81] (STUDY-GUIDE point 7).

**Before:**

> So Lubin–Tate theory does not directly give its existence. We have not located the existence statement in [K81] itself, which we have not read first-hand. Integrality of its coefficients was checked numerically,

**After:**

> So Lubin–Tate theory gives its existence only through this twist. Katz leaves implicit why the twisted law has coefficients in R; we rely on [K81] for this. Integrality of its coefficients was also checked numerically,

## M12. Lemma 6.2, introduction

*Reason.* NOVELTY-FINAL §3, [Hz78] (Thm (15.2.9) = (16.4.14), Prop. (15.2.6)) and [Ra] (A2.1.18; A2.1.23 is a displayed formula; the p-typical log is (A2.1.24)). The "unverified" disclaimer is removed.

**Before:**

> see also Hazewinkel [Hz78, §§15–16] and Ravenel [Ra, App. A2, §A2.1]. (The relevant statements in [Ra] are reported to be A2.1.18 and A2.1.23; we have not checked these numbers, or theorem numbers in [Hz78], against a copy. The proof below makes them unnecessary.)

**After:**

> see also Hazewinkel [Hz78, Ch. III, Thm (15.2.9) (proved as (16.4.14)) and Prop. (15.2.6)] and Ravenel [Ra, Thm A2.1.18, with (A2.1.23)–(A2.1.24)], where (A2.1.23) is the p-typifying map and (A2.1.24) the p-typical logarithm. (The proof below makes these citations unnecessary.)

## M13. Remark after Step C; Remark 6.7 (2 occurrences)

*Reason.* NOVELTY-FINAL §3, [Ra]: universality is Thm A2.1.25; (A2.2.1) Hazewinkel recursion; Thm A2.2.3 (ll. 511, 628).

**Before:**

> [Ra, A2.2]

**After:**

> [Ra, Thm A2.1.25, (A2.2.1), Thm A2.2.3]

## M14. §8.2, Katz 1981

*Reason.* NOVELTY-FINAL §4 item 4 (l. 701).

**Before:**

> **Katz 1981 [K81]** (not read first-hand).

**After:**

> **Katz 1981 [K81]** (read in full, from the scan of the journal printing on the author's web page).

## M15. §8.2, Katz 1981

*Reason.* NOVELTY-FINAL §1.3 row l. 701/832: cite pages first-hand; record that K81 has no exact-valuation or attainment statement (§1.2).

**Before:**

> What we cite from [K81] (Cor. 1.8, Lemma 3.13, Main Thm 3.11) is known to us from [Al], [BK] and Chellali's first-hand reproduction [Ch, §2].

**After:**

> What we cite from [K81] was checked against that scan: Cor. 1.8 (p. 669); the groups G(α) at (2.1)–(2.2) (pp. 669–670); (2.5.3) (p. 670); Main Thm 3.11 (pp. 672–673); Lemma 3.13 (p. 674); (3.17)–(3.18) (p. 675). [K81] states no exact valuation, attainment or minimum over integral f: every statement it makes about the numbers c(n) is a lower bound or a congruence, and only for functions with the trace condition.

## M16. §8.3, GRH workbook

*Reason.* NOVELTY-FINAL §3, [WB]: numbering confirmed against the rendered HTML and the .tex.

**Before:**

> (The problem numbers are derived from the LaTeX source of the chapter, in which problems are numbered within sections; we have not checked them against a rendered copy.)

**After:**

> (The problem numbers were checked against the rendered chapter and its LaTeX source.)

## M17. §8.3, Boxall

*Reason.* NOVELTY-FINAL §3, [Bo]: read (Numdam); Thm B on p. 3 states an interpolation, which implies the bound with an f-dependent constant; setting is formal groups isomorphic over O_{C_p} to a Lubin–Tate group.

**Before:**

> - **Boxall [Bo].** According to [Al, §1.4], Boxall, for odd p and Lubin–Tate groups over a field with ramification index e ≤ p − 1, interpolated Ω_p^{−k} times the k-th invariant derivative at 0 of twisted averages of **every** integral f, with v(Ω_p) = 1/(p−1) − 1/(e(q−1)), which for e = 1 and q = p² is the slope p/(p²−1), with a constant depending on f [Bo, Thm B]. This is an earlier divisibility result for all integral f. We have not read [Bo]; this description is second-hand.

**After:**

> - **Boxall [Bo].** For odd p, a base field with ramification index e ≤ p − 1, and formal groups isomorphic over O_{C_p} to a Lubin–Tate group, Boxall [Bo, Thm B, p. 3] interpolates Ω_p^{−k} times the k-th invariant derivative at 0 of twisted averages of **every** integral f, k ≥ 0, by a locally analytic function on Z_p, where v(Ω_p) = 1/(p−1) − 1/(e(q−1)); for e = 1 and q = p² this is the slope p/(p²−1). Theorem B states the interpolation, not a bound; the interpolation implies a lower bound of this slope, with a constant depending on f. This is an earlier divisibility result for all integral f ([Al, §1.4] also describes it).

## M18. §8.4, row Theorem 1(a) and Theorem 3

*Reason.* NOVELTY-FINAL §4 item 4 (l. 734): the residual risk "K81 not read" is closed.

**Before:**

> Residual risk: [K81] not read first-hand. |

**After:**

> [K81] (read in full) states only lower bounds and congruences, for trace-zero functions. |

## M19. §8.4, row Claim 2.4(ii)

*Reason.* NOVELTY-FINAL §4 item 3 (l. 738).

**Before:**

> credited there to [K81, Lemma 3.13].

**After:**

> which is [K81, Lemma 3.13], as Chellali notes.

## M20. §8.4, row Lemma 2.1

*Reason.* NOVELTY-FINAL §4 item 2 (l. 739).

**Before:**

> | **Known.** [K81] as reproduced in [Ch, Prop. 2.3 (2.3.2), (2.16)–(2.18)] for G(α);

**After:**

> | **Known.** For G(α): [K81, (2.5.3), (3.17)–(3.18)] in congruence form, and [K81] as reproduced in [Ch, Prop. 2.3 (2.3.2), (2.16)–(2.18)] in exact form;

## M21. §9.1, headline

*Reason.* RELEASE-PREP §6 / STUDY-GUIDE: adopt the LaTeX edition's headline, which says the manuscript as a whole is not formally verified.

**Before:**

> **Machine-checked: Theorem 1, Theorem 2, and the exact-minimum statement of Theorem 3.**

**After:**

> **Machine-checked: Theorem 1, Theorem 2, and the exact-minimum statement of Theorem 3, each with the exceptions listed in Table 1.** **The manuscript as a whole is not formally verified**; Table 1 lists, statement by statement, exactly what is.

## M22. §9.1, Theorem 1 bullet

*Reason.* RELEASE-PREP §2: credit Remark 2.5 (fidelity bridge) and name the two unformalised Theorem 1 clauses (text of the LaTeX edition).

**Before:**

> It is also instantiated at R = Z_p, which shows that the hypotheses are satisfiable.
> 

**After:**

> It is also instantiated at R = Z_p, which shows that the hypotheses are satisfiable. The identity A(n) = a₂(n) in (a) is proved in the fidelity bridge (Remark 2.5 in Table 1). Not formalised: the assertion that the right-hand side of (b) is a unit of Z_(p), and the consequence U(n+q−1) ≡ −U(n), which is not stated separately.
> 

## M23. §9.1, Theorem 3 bullet (Lean witness)

*Reason.* STUDY-GUIDE point 3: make "ψ up to the choice of θ" precise, from lean-p2/P2/Theorem3.lean, Theorem3Reduction.lean, Theorem2.lean (witness z^{r(n)} in theorem2) and TauCeti Typical.lean (pTypicalCoordinate is the inverse of Cartier's projection of the tautological curve; smul_toPowerSeries; log_pTypicalFormalGroup; coeff_log_pTypicalFormalGroup_of_prime).

**Before:**

> The Lean witness is z_G∘θ, where θ is TauCeti's p-typification coordinate and z_G is the Theorem 2 coordinate of the p-typical law; this is ψ up to the choice of θ.

**After:**

> `Theorem3Spec` asserts only that some f attains the minimum; the witness is not part of the statement. Inside the Lean proof the minimum is transported to F from the p-typical law G = θ•F along θ (`mainStatement_of_smul`, Step G), where θ is TauCeti's `FormalGroup.pTypicalCoordinate` and G is identified with Hazewinkel's integral law; the function attaining it is (z_G∘θ)^{r(n)}, where z_G is the Theorem 2 coordinate of G (`theorem2`, Step F). This θ is the θ of Lemma 6.2. TauCeti defines θ^{−1} as Cartier's p-typical projection of the identity curve, the transported law is θ(F(θ^{−1}(x), θ^{−1}(y))), and over K its logarithm ℓ_F∘θ^{−1} keeps exactly the terms of ℓ_F of degree p^k (`log_pTypicalFormalGroup`, `coeff_log_pTypicalFormalGroup_of_prime`). Since ℓ_F is invertible over K, this determines θ^{−1} = δ uniquely. Since G is p-typical, z_G = t + ℓ_p t^p, so z_G∘θ = ψ and the function attaining the minimum in the Lean proof is ψ^{r(n)}. These two identifications are made here, on paper; no Lean theorem states them, and the witness clause of Theorem 3(2) remains unformalised.

## M24. §9.1, new bullets after the Theorem 3 bullet

*Reason.* STUDY-GUIDE point 4 (Corollary 1 status) and RELEASE-PREP §2 (extra unformalised items; Step G strict only; route restrictions of the LaTeX edition).

**Before:**

> - *Route for Theorem 3.* Steps B, D, E, F and G of §6.1 are formalised; Step B is done modulo p.

**After:**

> - *Corollary 1* is not formalised. No Lean statement compares A(n) with Katz's exponent ⌊np/(p²−1)⌋, and its witness ψ^{q−1} for the laws of Theorem 3 is not formalised. On paper it follows from the exact minimum, which is formalised (Theorem 1(a) and the first claim of Theorem 3(2)), by the arithmetic of A(n) in its proof.
> - *Other statements.* Also not formalised (Table 1): Lemmas 5.1, 6.2 (replaced by TauCeti's p-typification) and 7.1; Remarks 2.7, 3.2, 4.1–4.3, 5.2, 6.1, 6.3, 6.4, 6.6 and 6.7, and Proposition 6.5; the "In particular" consequences U(n+q−1) ≡ −U(n) of Theorem 1 and U(n+q−1) ≡ −a_qU(n) of Theorems 2 and 3; and Step G for isomorphisms with c ≠ 1. Formalised beyond the three theorems, in the forms given in Table 1: Lemmas 2.1, 2.1′, 2.2 and 2.3 and the Key Lemma (in abstract or denominator-free form), parts of Claim 2.4, Remark 2.5 (E₂(n) ≤ A(n), hence a₂(n) = A(n), in the fidelity bridge), and parts of Remarks 2.6 and 5.3.
> - *Route for Theorem 3.* Steps B, D, E, F and G of §6.1 are formalised, with the restrictions recorded in Table 1: Step B is done modulo p; Steps D and E are carried out for Hazewinkel's generators, and Step E only up to p ∣ p^kℓ_{p^k}; Step G is formalised for strict changes of coordinate only (c = 1), which is the only case the proof of Theorem 3 uses, since θ is strict (TauCeti's `FormalGroup.coeff_one_pTypicalCoordinate`); so this restriction does not narrow the formalised statement.

## M25. §9.1, scope table and closing paragraph

*Reason.* RELEASE-PREP §2 and the orchestrator's requirement B: the statement-by-statement table (five categories, with axiom and nanoda status) is now in the Markdown too; closing paragraph as in the LaTeX edition, plus Corollary 1.

**Before:**

> - The fidelity checks above were made by AI agents, not by a human.
> 
> In short, Theorems 1 and 2 and the exact-minimum claim of Theorem 3 are machine-checked, subject to the fidelity of the formal statements (reviewed by AI for all three, as described above) and to trust in Lean's kernel, nanoda, and the Mathlib and TauCeti dependencies. The other parts of Theorem 3, Corollary 6.0, §6.3 and the rest of this paper are not formally verified.

**After:** the same text with the scope table (Table 1, see §9.1 of proof-v3.4.md; not repeated here) inserted before the closing paragraph, which becomes:

> In short, Theorems 1 and 2 and the exact-minimum claim of Theorem 3 are machine-checked, with the exceptions listed in Table 1, subject to the fidelity of the formal statements (reviewed by AI for all three, as described above) and to trust in Lean's kernel, nanoda, and the Mathlib and TauCeti dependencies. The other parts of Theorem 3, Corollary 1, Corollary 6.0, §6.3 and every statement marked "no" in Table 1 are not formally verified; the manuscript as a whole is not formally verified.

## M26. References, [AB24]

*Reason.* NOVELTY-FINAL §3, [AB24]: DOI, appendix authors, pages; drop †.

**Before:**

> *Bounded functions on the character variety*, arXiv:2301.13650 (v1, 31 Jan 2023); Münster J. Math. 17 (2024), 1–83†. Cited: Prop. 6.1.2, Thm 1.5.2, Thm 1.7.5 (checked against the arXiv text).

**After:**

> *Bounded functions on the character variety*, with an appendix by D. Crișan and J. Yang, arXiv:2301.13650 (v1, 31 Jan 2023); Münster J. Math. 17 (2024), 1–83, DOI 10.17879/51958619387. Cited: Prop. 6.1.2 (p. 67), Thm 1.5.2 (p. 5), Thm 1.7.5 (p. 7) (checked against the arXiv text; the published numbering is the same).

## M27. References, [AB-M]

*Reason.* NOVELTY-FINAL §3, [AB-M]: DOI; drop †.

**Before:**

> Confluentes Math. 18 (2026), 71–79†. Abstract only.

**After:**

> Confluentes Math. 18 (2026), 71–79, DOI 10.5802/cml.105. Abstract only.

## M28. References, [BK]

*Reason.* NOVELTY-FINAL §3, [BK]: no. 2, DOI 10.5802/aif.3018, published pages; drop †.

**Before:**

> Ann. Inst. Fourier 66 (2016), 521–550†. Cited: §2 (the period ϖ_p), Props. 3.3, 3.5 (statement and proof), 5.3; Thms 4.7, 5.2, 5.8 (checked against the arXiv text, v3).

**After:**

> Ann. Inst. Fourier 66 (2016), no. 2, 521–550, DOI 10.5802/aif.3018. Cited: §2 (the period ϖ_p), Props. 3.3, 3.5 (statement and proof), 5.3; Thms 4.7, 5.2, 5.8 (checked against the arXiv text, v3, whose numbering the published version keeps; published pages: §2 pp. 526–527, Prop. 3.3 p. 529, Prop. 3.5 p. 531, Thm 4.7 p. 541, Thm 5.2 and Prop. 5.3 p. 544, Thm 5.8 p. 549).

## M29. References, [Bo]

*Reason.* NOVELTY-FINAL §3, [Bo]: DOI, read, Thm B is an interpolation from which the bound follows; drop †.

**Before:**

> Ann. Inst. Fourier 36 (1986), no. 3, 1–27†. Cited: Thm B. **Not read**; cited via [Al, §1.4].

**After:**

> Ann. Inst. Fourier 36 (1986), no. 3, 1–27, DOI 10.5802/aif.1056. Cited: Thm B (p. 3), which states an interpolation from which the bound follows. **Read** (Numdam).

## M30. References, [Ca67]

*Reason.* NOVELTY-FINAL §3, [Ca67]: "Sér. A", Zbl; still not consulted, so † kept.

**Before:**

> C. R. Acad. Sci. Paris Sér. A–B 265 (1967), A129–A132†. Not consulted;

**After:**

> C. R. Acad. Sci. Paris Sér. A 265 (1967), A129–A132†; Zbl 0168.27502. Not consulted;

## M31. References, [Hx]

*Reason.* NOVELTY-FINAL §3, [Hx]: contributor and date; drop †.

**Before:**

> Hexagon preprint hexagon:2611.01311 (v1, November 2026), https://hexagonmath.org/2611.01311. Contributor not recorded here†.

**After:**

> Hexagon preprint hexagon:2611.01311 (v1, 28 Nov 2026), https://hexagonmath.org/2611.01311. Contributor: twinheterodox.

## M32. References, [Hz78]

*Reason.* NOVELTY-FINAL §3, [Hz78]: series, Zbl, Thm (15.2.9) (= (16.4.14), p. 113), Prop. (15.2.6); drop † and disclaimer.

**Before:**

> Academic Press, 1978. p-typical groups and p-typification, §§15–16†. Not consulted; section numbers from earlier audits, theorem numbers not confirmed.

**After:**

> Pure Appl. Math. 78, Academic Press, 1978; Zbl 0454.14020. Cited: Ch. III, Thm (15.2.9) (every formal group law over a Z_(p)-algebra is strictly isomorphic to a p-typical one; proved as (16.4.14), p. 113) and Prop. (15.2.6) (the p-typical logarithm criterion) (checked against a scan of the table of contents and the pages cited).

## M33. References, [Hz79]

*Reason.* NOVELTY-FINAL §3, [Hz79]: pages and the sentence after (5.4).

**Before:**

> Astérisque 63 (1979), 73–82. Cited: §2 (2.1)–(2.8), §5 (5.4).

**After:**

> Astérisque 63 (1979), 73–82. Cited: §2 (2.1)–(2.8) (pp. 74–75), §5 (5.4) and the sentence after it (p. 77).

## M34. References, [K81]

*Reason.* NOVELTY-FINAL §4 item 4 (l. 832): read in full; pinpoints.

**Before:**

> Cited: Cor. 1.8, Lemma 3.13, Main Thm 3.11, and the groups G(α). **Not read first-hand**; cited via [Al], [BK] and Chellali's reproduction [Ch, §2].

**After:**

> Cited: Cor. 1.8 (p. 669); (2.1)–(2.2) and the groups G(α) (pp. 669–670); (2.5.3) (p. 670); Main Thm 3.11 (pp. 672–673); Lemma 3.13 (p. 674); (3.17)–(3.18) (p. 675). **Read in full** (scan of the journal printing on the author's web page).

## M35. References, [LT65]

*Reason.* NOVELTY-FINAL §3, [LT65]: series (2), no. 2, DOI.

**Before:**

> Ann. of Math. 81 (1965), 380–387.

**After:**

> Ann. of Math. (2) 81 (1965), no. 2, 380–387, DOI 10.2307/1970622.

## M36. References, [Ra]

*Reason.* NOVELTY-FINAL §3, [Ra]: verified numbers; disclaimer removed.

**Before:**

> 2nd ed., AMS Chelsea, 2004, Appendix A2 (§A2.1, Cartier's theorem and the p-typical logarithm; §A2.2, Hazewinkel and Araki generators). Not consulted; theorem numbers (A2.1.18, A2.1.23, A2.2.1) as reported to us, unverified.

**After:**

> 2nd ed., AMS Chelsea, 2004, Appendix A2. Cited: Thm A2.1.18 (Cartier's theorem, p. 345); the displayed formulas (A2.1.23) (the p-typifying map) and (A2.1.24) (the p-typical logarithm, p. 347); Thm A2.1.25 (universality of Z_(p)[v₁, v₂, …]); (A2.2.1) (Hazewinkel's generators; (A2.2.2) gives Araki's) and Thm A2.2.3 (both sets generate, and they agree mod p). Checked against the second-edition text.

## M37. References, [WB]

*Reason.* NOVELTY-FINAL §3, [WB].

**Before:**

> (numbering derived from the LaTeX source of the chapter; not checked against a rendered copy)

**After:**

> (checked against the rendered chapter and its LaTeX source)

## M38. §10, second paragraph

*Reason.* Corollary 1 status and reference to Table 1, as in the LaTeX §10.

**Before:**

> building on the TauCeti library; the parts of Theorem 3 beyond the exact minimum (the ⌈k/2⌉ bound, the explicit witness ψ^{r(n)} and the unit law), Corollary 6.0 and §6.3 are not formalised.

**After:**

> building on the TauCeti library, with the exceptions listed in Table 1 (§9.1); the parts of Theorem 3 beyond the exact minimum (the ⌈k/2⌉ bound, the explicit witness ψ^{r(n)} and the unit law), Corollary 1, Corollary 6.0 and §6.3 are not formalised.

## M39. §10, second paragraph

*Reason.* NOVELTY-FINAL §4 item 4 (l. 847).

**Before:**

> Katz [K81] was not read first-hand.

**After:**

> Katz [K81] was also read in full by an AI agent, from a scan of the journal printing.

## M40. Appendix A, row Priority

*Reason.* NOVELTY-FINAL §4 item 4 (l. 873). The historical outcome is kept and annotated, not rewritten.

**Before:**

> [K81] not read first-hand; [Bo] known only second-hand. |

**After:**

> [K81] not read first-hand; [Bo] known only second-hand. (Both were read for v3.4; see the row "Final literature check".) |

## M41. Appendix A, row Priority: Chellali

*Reason.* NOVELTY-FINAL §4 item 4 (l. 874). Historical outcome kept and annotated.

**Before:**

> [Rob2] and [K81] not read. |

**After:**

> [Rob2] and [K81] not read. ([K81] was read for v3.4.) |

## M42. Appendix A, new rows at the end of the table

*Reason.* Verification record of the final literature check and of the v3.4 changes.

**Before:**

> | **Not yet independently reviewed.** |
> 
> **Outstanding before any claim of priority:**

**After:**

> | **Not yet independently reviewed.** |
> | Final literature check (v3.4) | [K81] read in full (12-page scan of the journal printing, on the author's web page); concurrency screens for June 2025 – 3 December 2026 (arXiv, Hexagon, DataCite, zbMATH, Semantic Scholar, OpenCitations, HAL); remaining citations checked first-hand where accessible ([AB24], [AB-M], [BK], [Bo], [Hz78], [Hz79], [LT65], [Ra], [Hx], [WB]) | AI literature audit, 3 December 2026 | [K81] states no exact valuation, attainment or minimum over integral f, so it does not anticipate Theorem 1(a), Theorem 3, Corollary 1 or the Key Lemma. Two attributions corrected in v3.4: the existence of G(α) is [K81, (2.2)], and the operator identity is credited to [K81, (3.17)–(3.18)] in congruence form. No concurrent statement of the exact minimum or of attainment found. Bibliographic corrections applied. Gaps: the OpenAlex citing-works query was rate-limited, and zbMATH has no citation index. |
> | **Changes made in v3.4** | Attribution and bibliography corrections from the final literature check; in §9.1, the formalisation-scope table of the LaTeX edition, the Lean status of Corollary 1, a precise description of the Lean witness of Theorem 3, the credit for Remark 2.5, and the further statements that are not formalised | Drafting agent; Lean status checked against the Lean and TauCeti sources | **Not yet independently reviewed.** No mathematical statement or proof was changed. |
> 
> **Outstanding before any claim of priority:**

## M43. Appendix A, outstanding item 2

*Reason.* NOVELTY-FINAL §4 item 4 (l. 898).

**Before:**

> 2. Ideally, a first-hand reading of Katz [K81].

**After:**

> 2. A first-hand reading of Katz [K81]: done for v3.4 (see the row "Final literature check" above).

## M44. Appendix A, outstanding item 4

*Reason.* The v3.4 changes are not independently reviewed either.

**Before:**

> 4. An independent check of the v3.3 changes (Remarks 2.6, 2.7, 4.3, 5.2, 5.3 as revised, and §9.1).

**After:**

> 4. An independent check of the v3.3 and v3.4 changes (Remarks 2.6, 2.7, 4.3, 5.2, 5.3 as revised, §9.1, and the v3.4 attribution corrections).

## M45. Appendix A, outstanding item 5

*Reason.* Corollary 1 added to the optional formalisation list.

**Before:**

> formalisation of the parts of Theorem 3 beyond the exact minimum, of Corollary 6.0 and of §6.3.

**After:**

> formalisation of the parts of Theorem 3 beyond the exact minimum, of Corollary 1, of Corollary 6.0 and of §6.3.

## M46. A.1, v3.2 → v3.3 bullet

*Reason.* "(this version)" moves to the v3.4 bullet.

**Before:**

> - *v3.2 → v3.3* (this version).

**After:**

> - *v3.2 → v3.3*.

## M47. A.1, new bullets at the end

*Reason.* Revision history: the LaTeX-edition bullet (previously LaTeX-only) and the v3.4 bullet.

**Before:**

> The full justification of each change is in proof-v3.3-changes.md.
> 

**After:**

> The full justification of each change is in proof-v3.3-changes.md.
> - *LaTeX edition of v3.3.* Conversion of the Markdown manuscript to LaTeX, with no change to the mathematics. §9.1 gains the statement-by-statement formalisation table (Table 1) and states the exceptions it records; §10 refers to it.
> - *v3.3 → v3.4* (this version). Corrections from the final literature check, in which [K81] was read in full: the existence of G(α) is credited to [K81, (2.2)] (§5, Examples), where v3.3 said we had not located it; the operator identity is credited to Katz in its congruence form [K81, (2.5.3), (3.17)–(3.18)] (abstract, §1.3, §2, §8.4); [K81, Lemma 3.13] is cited first-hand; [K81] and [Bo] are marked as read, and [Bo, Thm B] is described as an interpolation from which the bound follows; bibliographic data for [AB24], [AB-M], [BK], [Ca67], [Hx], [Hz78], [Hz79], [LT65], [Ra] and [WB] corrected or completed. §9.1 now contains the formalisation-scope table of the LaTeX edition (Table 1), states the Lean status of Corollary 1, describes the function attaining the minimum in the Lean proof of Theorem 3, credits Remark 2.5 to the fidelity bridge, and lists the further statements that are not formalised. No mathematical statement or proof was changed. The full list of edits is in proof-v3.4-changes.md.
> 

## LaTeX-only changes (latex/parts, not in the Markdown)

- **L1. Front note** (`parts/frontnote.tex`). Before: "Draft v3.3 (LaTeX edition, with the formalisation-scope table of §9.1)". After: "Draft v3.4 (LaTeX edition)". The table is now in the Markdown too.
- **L2. Scope table** (`parts/scope-table.tex`). Before: four columns, status "yes / partially / no / via TauCeti / no (replaced)". After: five columns, the "Category" column with the five categories of M25 and a new "Audit" column, identical in content to the Markdown Table 1; footnotesize, tabcolsep 3pt, llowbreak inside three long Lean identifiers (no change to the letters).
- **L3. Table number** (`parts/scope-table.tex`). Before: the PDF numbered the scope table "Table 3", because the uncaptioned longtables of §7 and Appendix A step the table counter. After: \setcounter{table}{0} before it, so the PDF says "Table 1", as the Markdown and SCOPE.md do.
- **L4. §9.1 in LaTeX**: M23, M24 (Corollary 1 and "Other statements" bullets) and the Step G sentence of M24 applied; the headline, the Theorem 1 sentence and the route restrictions already existed in the LaTeX edition of v3.3.
- **L5. `assemble.py`** header now names proof-v3.4.md and its sha256.
