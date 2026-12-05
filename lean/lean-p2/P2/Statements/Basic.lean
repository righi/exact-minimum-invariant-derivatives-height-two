import P2.Arith
import P2.Valuation

/-!
# Faithful statements (Mathlib vocabulary only)

Specification definitions only: every target is a `Prop`-valued `def`; nothing here is a
`sorry`'d theorem.  Proof attempts of the targets live in `P2WIP/` (not part of this library).

Conventions (`attempts/P2/proof-v2.md`, §2):
* `R` commutative, `p` prime, `q = p²`;
* `R` is a `ℤ_(p)`-algebra, encoded as `hunit : ∀ ℓ prime, ℓ ≠ p → IsUnit (ℓ : R)`;
* `p`-torsion-free: `∀ x, p * x = 0 → x = 0`;  `pR ≠ R`: `¬ IsUnit (p : R)`;
* `D = v(t) d/dt` with `v(t) = ∂₂F(t,0)` (the paper's normalisation, *not* TauCeti's `∂₁F(0,t)`);
* `x ∈ p^k R` is `(p : R)^k ∣ x`; `ord_p` is `P2.ordP` (= `emultiplicity`).
-/

open PowerSeries

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-- Invariant vector field coefficient `v(t) = ∂₂F(t,0)`. -/
def invV (F : FormalGroup R) : PowerSeries R :=
  MvPowerSeries.subst ![PowerSeries.X, 0] (MvPowerSeries.pderiv 1 F.toPowerSeries)

/-- Normalised invariant derivation `D = v(t) d/dt`, as a Mathlib `Derivation`. -/
def invD (F : FormalGroup R) : Derivation R (PowerSeries R) (PowerSeries R) :=
  invV F • PowerSeries.derivative (R := R)

/-- The point `t` of `F` with values in `R⟦t⟧`. -/
def tPoint (F : FormalGroup R) : F.Point Unit :=
  ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩

/-- `[n]_F(t)` via the `AddMonoid` structure Mathlib puts on `F.Point`. -/
def mulSeries (F : FormalGroup R) (n : ℕ) : PowerSeries R := (n • tPoint F).val

/-- (H2): `[p]_F ∈ pR⟦t⟧ + t^{p²}R⟦t⟧`: every coefficient below `p²` is divisible by `p`. -/
def H2 (p : ℕ) (F : FormalGroup R) : Prop :=
  ∀ m < p ^ 2, (p : R) ∣ coeff m (mulSeries F p)

/-- `a_q` (the `t^{p²}`-coefficient of `[p]_F`) is a unit mod `p`. -/
def AqUnitModP (p : ℕ) (F : FormalGroup R) : Prop :=
  UnitModP p (coeff (p ^ 2) (mulSeries F p))

/-- "The minimum over `f ∈ R⟦t⟧` of `ord_p (Dⁿ f)(0)` is exactly `A(n)` for every `n ≥ 1`." -/
def ExactMin (p : ℕ) (D : PowerSeries R → PowerSeries R) : Prop :=
  ∀ n ≥ 1, (∀ f : PowerSeries R, (p : R) ^ A p n ∣ constantCoeff (D^[n] f)) ∧
    ∃ f : PowerSeries R, ¬ (p : R) ^ (A p n + 1) ∣ constantCoeff (D^[n] f)

/-- Faithful target, part (a) of Theorem 3, for a given law `F`. -/
def MainStatement (p : ℕ) (F : FormalGroup R) : Prop := ExactMin p (invD F)

/-- `R` is a `ℤ_(p)`-algebra: every prime `ℓ ≠ p` is invertible. -/
def IsZpLocal (p : ℕ) (R : Type*) [CommRing R] : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnit (ℓ : R)

/-- **Theorem 3 (a)**, as a proposition: every commutative formal group law with (H2) and
`ā_q ∈ (R/p)^×` over a `p`-torsion-free `ℤ_(p)`-algebra with `pR ≠ R` has exact minimum `A(n)`.
(The `[F.IsComm]` hypothesis is automatic over `p`-torsion-free rings by Lazard, but is assumed.) -/
def Theorem3Spec (p : ℕ) : Prop :=
  p.Prime → ∀ (R : Type) [CommRing R], IsZpLocal p R → (∀ x : R, (p : R) * x = 0 → x = 0) →
    ¬ IsUnit (p : R) → ∀ (F : FormalGroup R) [F.IsComm], H2 p F → AqUnitModP p F →
      MainStatement p F

/-! ### Theorem 2 (a class with a good coordinate), paper v3.1 §5 -/

/-- `ℓ_F'(t) = 1/v(t)` with `v = ∂₂F(t,0)` (paper (I2)); an element of `R⟦t⟧`.  (Over
`K = R[1/p]` this is the derivative of the logarithm `ℓ_F`.) -/
def logDeriv (F : FormalGroup R) : PowerSeries R := PowerSeries.invOfUnit (invV F) 1

/-- (L2): `ℓ_F' ∈ 1 + pR⟦t⟧`, i.e. every non-constant coefficient of `ℓ_F'` is divisible by `p`. -/
def L2 (p : ℕ) (F : FormalGroup R) : Prop :=
  ∀ m, m ≠ 0 → (p : R) ∣ coeff m (logDeriv F)

/-- `z` is the paper's good coordinate `z = t + Σ_{2≤m<q} ℓ_m t^m` (with `ℓ_F = Σ ℓ_m t^m`):
`z(0) = 0` and `z' = ℓ_F' mod t^{q-1}`, i.e. `m · coeff m z = coeff (m-1) ℓ_F'` for `1 ≤ m < q`
and `coeff m z = 0` for `m ≥ q` (using `mℓ_m = coeff (m-1) ℓ_F'`).  The existence of such
`z ∈ R⟦t⟧` is the paper's integrality claim "z is an integral coordinate"; over a
`p`-torsion-free `ℤ_(p)`-algebra `z` is unique (`P2.isGoodCoord_unique`). -/
def IsGoodCoord (p : ℕ) (F : FormalGroup R) (z : PowerSeries R) : Prop :=
  constantCoeff z = 0 ∧
    PowerSeries.derivative (R := R) z = (PowerSeries.trunc (p ^ 2 - 1) (logDeriv F) : PowerSeries R)

/-- **Theorem 2** (paper v3.1 §5), as a proposition: for a commutative formal group law `F` over a
`p`-torsion-free `ℤ_(p)`-algebra with `pR ≠ R`, satisfying (H2), `ā_q ∈ (R/p)^×` and (L2), the
good coordinate `z` exists in `R⟦t⟧`, and for every `n ≥ 1`: `min_f ord_p (Dⁿ f)(0) = A(n)`
(`MainStatement`), attained at `f = z^{r(n)}`, with `(Dⁿ z^{r(n)})(0) = p^{A(n)} U`,
`U ≡ (-a_q)^{j(n)} r(n)!/p^{⌊r(n)/p⌋} (mod p)`.  `D = v d/dt`, `v = ∂₂F(t,0)` (paper
normalisation). -/
def Theorem2Spec (p : ℕ) : Prop :=
  p.Prime → ∀ (R : Type) [CommRing R], IsZpLocal p R → (∀ x : R, (p : R) * x = 0 → x = 0) →
    ¬ IsUnit (p : R) → ∀ (F : FormalGroup R) [F.IsComm], H2 p F → AqUnitModP p F → L2 p F →
      ∃ z : PowerSeries R, IsGoodCoord p F z ∧ MainStatement p F ∧
        ∀ n ≥ 1, ¬ (p : R) ^ (A p n + 1) ∣ constantCoeff ((invD F)^[n] (z ^ rWit p n)) ∧
          ∃ U : R, constantCoeff ((invD F)^[n] (z ^ rWit p n)) = (p : R) ^ A p n * U ∧
            (p : R) ∣ U - (-coeff (p ^ 2) (mulSeries F p)) ^ jIdx p n *
              (unitConst p (rWit p n) : R)

/-! ### Theorem 1 (Honda), written without formal groups (roadmap §4(b)) -/

open scoped Classical in
/-- `ℓ'(t) = Σ_k p^k t^{q^k - 1}`, the derivative of Honda's logarithm `Σ_k t^{q^k}/p^k`. -/
def hondaLogDeriv (p : ℕ) (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun m => if h : ∃ k, m + 1 = (p ^ 2) ^ k then (p : R) ^ Nat.find h else 0

/-- `v = 1/ℓ'`, so that `D = v d/dt` is the normalised invariant derivation of Honda's `G₂`
(paper (I2)). -/
def hondaV (p : ℕ) (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.invOfUnit (hondaLogDeriv p R) 1

/-- **Theorem 1** (Honda, parts (a) and (b)), F-free form: for `D = ℓ'(t)⁻¹ d/dt` and every
`n ≥ 1`, `p^{A(n)} ∣ (Dⁿ f)(0)` for all `f`, and `(Dⁿ t^{r(n)})(0) = p^{A(n)} U` with
`U ≡ (-1)^{j(n)} r(n)!/p^{⌊r(n)/p⌋} (mod p)` and `p^{A(n)+1} ∤ (Dⁿ t^{r(n)})(0)`. -/
def Theorem1HondaSpec (p : ℕ) : Prop :=
  p.Prime → ∀ (R : Type) [CommRing R], IsZpLocal p R → (∀ x : R, (p : R) * x = 0 → x = 0) →
    ¬ IsUnit (p : R) →
    let D : PowerSeries R → PowerSeries R := ⇑(hondaV p R • PowerSeries.derivative (R := R))
    ∀ n ≥ 1, (∀ f : PowerSeries R, (p : R) ^ A p n ∣ constantCoeff (D^[n] f)) ∧
      ¬ (p : R) ^ (A p n + 1) ∣ constantCoeff (D^[n] (X ^ rWit p n)) ∧
      ∃ U : R, constantCoeff (D^[n] (X ^ rWit p n)) = (p : R) ^ A p n * U ∧
        (p : R) ∣ U - (-1) ^ jIdx p n * (unitConst p (rWit p n) : R)

/-! ### Sanity checks on the arithmetic -/

example : (List.range 12).map (A 2) = [0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 7] := by decide
example : (List.range 12).map (A 3) = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4] := by decide
example : (List.range 9).map (rWit 2) = [1, 1, 2, 3, 1, 2, 3, 1, 2] := by decide

/-- `A(n) = ⌈np/(p²-1)⌉ - 1` for `n ≥ 1`: the ℕ-quotient definition is the paper's. -/
lemma A_eq_ceil (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ((A p n : ℕ) : ℤ) = ⌈((n * p : ℕ) : ℚ) / ((p ^ 2 - 1 : ℕ) : ℚ)⌉ - 1 := by
  have hQ : 3 ≤ p ^ 2 - 1 := Q_ge p hp
  have h1 : 1 ≤ n * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlo := Nat.div_mul_le_self (n * p - 1) (p ^ 2 - 1)
  have hhi := Nat.lt_div_mul_add (a := n * p - 1) (b := p ^ 2 - 1) (by omega)
  change A p n * (p ^ 2 - 1) ≤ n * p - 1 at hlo
  change n * p - 1 < A p n * (p ^ 2 - 1) + (p ^ 2 - 1) at hhi
  have hQpos : (0 : ℚ) < ((p ^ 2 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p ^ 2 - 1)
  have hc : ⌈((n * p : ℕ) : ℚ) / ((p ^ 2 - 1 : ℕ) : ℚ)⌉ = (A p n : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      rw [add_sub_cancel_right, lt_div_iff₀ hQpos]
      have : A p n * (p ^ 2 - 1) < n * p := by omega
      exact_mod_cast this
    · rw [div_le_iff₀ hQpos]
      have : n * p ≤ (A p n + 1) * (p ^ 2 - 1) := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
  rw [hc]; ring

end P2
