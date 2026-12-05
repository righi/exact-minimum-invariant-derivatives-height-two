# Statement-fidelity review: `P2.Theorem2Spec`

Scope: `lean-p2/P2/Statements/Basic.lean` (`Theorem2Spec` and everything it uses: `invV`, `invD`,
`mulSeries`/`tPoint`, `H2`, `AqUnitModP`/`UnitModP`, `logDeriv`, `L2`, `IsGoodCoord`,
`MainStatement`/`ExactMin`, `IsZpLocal`, `A`, `rWit`, `jIdx`, `unitConst`, and Mathlib's
`FormalGroup`, `FormalGroup.Point`, `FormalGroup.IsComm`), compared with Theorem 2 in
`proof-v3.1.md` §1.2 and §5. No proof files or reports about them were read.

Sanity checks: `thm2-fidelity/Check.lean`. Run it with
`cd lean-p2 && lake env lean ../thm2-fidelity/Check.lean`. It is read-only with respect to
lean-p2: nothing is built or written there. It compiles with no errors and no `sorry`.

## Verdict: faithful, with notes

None of the notes changes what the statement means mathematically.

## Item-by-item

| Paper | Lean | Match? |
|---|---|---|
| p prime, q = p² | `p.Prime →`, `p ^ 2` throughout | yes |
| R a Z_(p)-algebra | `IsZpLocal p R`: every prime ℓ ≠ p is a unit in R (equivalent; the Z_(p)-algebra structure on a ring is unique when it exists) | yes |
| R p-torsion-free | `∀ x, p * x = 0 → x = 0` | yes |
| pR ≠ R | `¬ IsUnit (p : R)` | yes |
| F a one-parameter commutative formal group law | Mathlib `FormalGroup R` (F ∈ R⟦X,Y⟧, F = X + Y + higher-order terms, associative) plus `[F.IsComm]` | yes |
| D = v d/dt, v = ∂₂F(t,0) | `invV = subst ![X, 0] (pderiv 1 F)`, i.e. ∂_Y F evaluated at (t,0); `invD = invV • d/dt`. Checked: `invV 𝔾ₘ = 1 + X` | yes. Under `IsComm`, ∂₂F(t,0) = ∂₁F(0,t) anyway |
| [p]_F, a_q = [t^q][p]_F | `mulSeries F n = (n • tPoint F).val`. Mathlib's `nsmul` is `nsmulRec`, and `rfl` checks give `mulSeries F 0 = 0` and `mulSeries F (n+1) = F(mulSeries F n, t)`. Checked: `mulSeries 𝔾ₘ 2 = 2t + t²`. So `coeff (p^2) (mulSeries F p)` is a_q | yes |
| (H2): [p]_F ∈ pR⟦t⟧ + t^qR⟦t⟧ | `∀ m < p², p ∣ coeff m [p]_F` | yes (equivalent) |
| ā_q ∈ (R/pR)^× | `UnitModP p a_q`: ∃ b, p ∣ a_q·b − 1 | yes (equivalent) |
| (L2): ℓ_F′ ∈ 1 + pR⟦t⟧ | `logDeriv F = invOfUnit (invV F) 1`, i.e. 1/v, which is ℓ_F′ by (I2); `L2`: p divides every coefficient of index m ≠ 0. Checked: `invV F * logDeriv F = 1` for every F, i.e. v(0) = 1, so `invOfUnit` is the true inverse | yes. The constant coefficient 1 holds automatically |
| z = t + Σ_{2≤m<q} ℓ_m t^m, ℓ_m ∈ K | `IsGoodCoord`: z(0) = 0 and z′ = trunc_{q−1}(ℓ′). See "Good coordinate" below | yes, equivalent |
| "z is an integral coordinate" | `∃ z : R⟦t⟧, IsGoodCoord p F z ∧ …` | yes. Existence of an integral z is exactly the claim, and z is unique (proved) |
| for every n ≥ 1: min_f ord_p (Dⁿf)(0) = A(n) | `MainStatement p F` = `ExactMin`: ∀ n ≥ 1, p^{A(n)} divides (Dⁿf)(0) for all f, and some f has p^{A(n)+1} ∤ (Dⁿf)(0) | yes. With ord_p x = sup{m : x ∈ p^mR}, this is "min = A(n)" exactly |
| A(n) = ⌈np/(p²−1)⌉ − 1 | `A p n = (np − 1)/(p² − 1)` (ℕ division); `A_eq_ceil` is proved in the file | yes |
| attained at z^{r(n)} | `¬ p^{A(n)+1} ∣ (Dⁿ z^{rWit p n})(0)`; the lower bound comes from `MainStatement` | yes |
| r(n) ∈ [1, q−1], r ≡ n (mod q−1); j(n) = (n − r)/(q−1) | `rWit = (n−1) % (q−1) + 1`, `jIdx = (n − rWit)/(q−1)`, the division being exact. Checked for p = 2, n = 1..10 | yes |
| (Dⁿz^r)(0) = p^{A(n)}U, U ≡ (−a_q)^{j} r!/p^{⌊r/p⌋} (mod pR) | `∃ U, … = p^{A n} * U ∧ p ∣ U − (−a_q)^{jIdx} * ↑(unitConst p r)` | yes. U is unique by p-torsion-freeness. `unitConst = r!/p^{r/p}` (ℕ division): `decide` checks for p = 3, r < 9 and p = 5, r < 25 that the division is exact and the result is prime to p |
| Quantifier order | `∃ z` before `∀ n ≥ 1` (one z for all n), as in the paper | yes |

### Good coordinate (proved in `Check.lean`)
- `isGoodCoord_coeff` / `isGoodCoord_of_coeff`: `IsGoodCoord p F z` holds iff z(0) = 0 and
  (m+1)·z_{m+1} = [t^m]ℓ′ for m < q−1, and (m+1)·z_{m+1} = 0 for m ≥ q−1.
  Over K, [t^{m−1}]ℓ′ = m·ℓ_m, so this says m·z_m = m·ℓ_m for 1 ≤ m < q and m·z_m = 0 for m ≥ q.
- `natCast_cancel`: `IsZpLocal` plus p-torsion-freeness give (n : R)·x = 0 → x = 0 for every
  n ≠ 0. So R is ℤ-torsion-free, and the conditions above force z_m = ℓ_m (m < q) and z_m = 0
  (m ≥ q). That is the paper's z.
- `isGoodCoord_unique'`: under the theorem's hypotheses at most one z satisfies `IsGoodCoord`.
  So `∃ z, IsGoodCoord p F z ∧ P z` is as strong as "P holds for the paper's z": nothing is lost
  by phrasing it as an existential.

## Notes (none affects fidelity)
1. **Universe.** The spec has `∀ (R : Type)`, i.e. `Type 0`, where the paper allows any ring.
   This is a standard harmless restriction, but strictly it is weaker than `Type*`.
2. **K and ℓ_F do not appear in Lean.** The spec uses ℓ′ := 1/v in R⟦t⟧ and defines z through
   z′. Matching the paper's ℓ_m ∈ K uses the standard identity (I2), ℓ_F′ = 1/v, which is
   proved in the paper. The Lean definition is a faithful rendering of z, not a different object.
3. **"In particular U(n+q−1) ≡ −a_q U(n)"** is not stated separately. It follows at once from the
   stated formula, since r(n+q−1) = r(n) and j(n+q−1) = j(n)+1.
4. **Redundancy, not over-assumption.** The `∃ f` half of `MainStatement` is implied by the
   attainment clause. No hypothesis restates or implies the conclusion: H2, AqUnitModP and L2
   are conditions on [p]_F and v only.
5. **`[F.IsComm]`** is an explicit hypothesis. The paper's standing convention (§1.1, §2) is
   "commutative formal group law", so this matches (and it is automatic in this setting anyway).
6. **Non-vacuity was not checked in Lean.** No formal group law satisfying (H2), ā_q a unit and
   (L2) is built in Lean: 𝔾ₘ has height 1 and fails H2. Mathematically the hypotheses can all
   hold together. The Honda law G₂ over ℤ_(p) has [p] ≡ t^q mod p, a_q ≡ 1 and
   ℓ′ = Σ p^k t^{q^k−1} ∈ 1 + pR⟦t⟧. Katz's G(α) also qualifies (paper §5, Examples). The ring
   hypotheses hold for ℤ_(p). The Lean definitions agree with the paper's on 𝔾ₘ (checked), so
   none of them is accidentally unsatisfiable. A formal witness would need a Lean construction
   of G₂ (Hazewinkel integrality), which does not exist here.
