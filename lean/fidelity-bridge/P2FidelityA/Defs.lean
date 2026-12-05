/-
Formalizer A: the QUESTION (not a proof) of the exact minimum p-adic valuation of iterated
normalized invariant derivatives on a height-two formal group, after

  [Hex] Alderliefste, "Divisibility of invariant derivatives on formal groups of every height,
        on a question of Katz", hexagon:2611.00938 v3 (2 Dec 2026), §1.2, §1.6, §2, §3.1, §6.

Only Mathlib primitives are used.  Every definition below is documented with the passage of
[Hex] it encodes; see `READING.md` for the verbatim quotations and interpretive choices.
-/
import Mathlib

namespace P2FidelityA

open PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## 1. The normalized invariant derivation

[Hex, §1.1]: "Its normalized invariant derivation is D = v(t) d/dt, where v(t) = ∂₂F(t,0),
so that (Dt)(0) = 1."  -/

/-- `v(t) = ∂₂F(t, 0)`: partial derivative of `F(X₀, X₁)` in the second variable `X₁`,
then substitute `X₀ ↦ t`, `X₁ ↦ 0`.  (Literal transcription with Mathlib's `pderiv` and
`MvPowerSeries.subst`; a `PowerSeries R` is an `MvPowerSeries Unit R`.) -/
def invVec (F : FormalGroup R) : PowerSeries R :=
  MvPowerSeries.subst ![PowerSeries.X, (0 : PowerSeries R)]
    (MvPowerSeries.pderiv (1 : Fin 2) F.toPowerSeries)

/-- The normalized invariant derivation `D = v(t) · d/dt` acting on `R⟦t⟧`. -/
def invDeriv (F : FormalGroup R) (g : PowerSeries R) : PowerSeries R :=
  invVec F * derivative g

/-- `(Dⁿ f)(0)`: the constant coefficient of the `n`-fold iterate of `D` applied to `f`.
This is Katz's number `c(n)` [Hex, §1.1]. -/
def katzNumber (F : FormalGroup R) (n : ℕ) (f : PowerSeries R) : R :=
  constantCoeff ((invDeriv F)^[n] f)

/-! ## 2. Multiplication by `n` on the formal group -/

/-- `[n]_F(t)`, defined by `[0]_F = 0`, `[n+1]_F(t) = F(t, [n]_F(t))`.
(For commutative `F` the order of the arguments is immaterial.) -/
def mulSeries (F : FormalGroup R) : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 => MvPowerSeries.subst ![PowerSeries.X, mulSeries F n] F.toPowerSeries

/-! ## 3. The `p`-adic valuation on a general commutative ring

`vp p x := emultiplicity (p : R) x ∈ ℕ∞`, i.e. the supremum of the `k` with `p^k ∣ x`
(equivalently `x ∈ p^k R`), and `⊤` iff `x ∈ ⋂ₖ pᵏR` (in particular `vp p 0 = ⊤`).
Consequences (see READING.md): `(m : ℕ∞) ≤ vp p x ↔ p^m ∣ x` for every `m : ℕ`
(`pow_dvd_iff_le_emultiplicity`), and `vp p x = m ↔ p^m ∣ x ∧ ¬ p^(m+1) ∣ x`
(`emultiplicity_eq_coe`).  So the lower bound is exactly the source's divisibility
`(Dⁿf)(0) ∈ p^m R`, and attainment is exactly "in `p^m R` but not in `p^(m+1) R`",
the form used in [Hex, Theorem A(1), §3.3], whether or not `⋂ₖ pᵏR = 0`. -/
def vp (p : ℕ) (x : R) : ℕ∞ := emultiplicity (p : R) x

/-! ## 4. Hypotheses

[Hex, §1.2]: "Let R be a p-torsion-free Z_(p)-algebra: a commutative ring in which every integer
prime to p is invertible and p is not a zero divisor."  "We say that F satisfies (H_h) if
[p]_F(t) ∈ pR[[t]] + t^q R[[t]]" with `q = p^h`. -/

/-- `R` is a `p`-torsion-free `ℤ_(p)`-algebra, in the source's words. -/
structure IsPTorsionFreeZpAlgebra (p : ℕ) (R : Type*) [CommRing R] : Prop where
  natCast_isUnit : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : R)
  p_nonZeroDivisor : ∀ x : R, (p : R) * x = 0 → x = 0

/-- `(H_h)`: `[p]_F(t) ∈ pR⟦t⟧ + t^(p^h) R⟦t⟧`, transcribed literally as a sum decomposition. -/
def Hh (p h : ℕ) (F : FormalGroup R) : Prop :=
  ∃ a b : PowerSeries R, mulSeries F p = C (p : R) * a + X ^ (p ^ h) * b

/-- Exact height `h` in the form used in the proof of [Hex, Theorem A(2)] ("Now R = W(k) and
a_q is a unit"): the coefficient `a_q` of `t^q`, `q = p^h`, in `[p]_F` is a unit modulo `p`,
i.e. its image in `R ⧸ pR` is a unit.  (Over `W(k)`, a local ring with maximal ideal `pW(k)`,
this is the same as `a_q` being a unit of `W(k)`.) -/
def CoeffUnitModP (p h : ℕ) (F : FormalGroup R) : Prop :=
  IsUnit (Ideal.Quotient.mk (Ideal.span {(p : R)}) (coeff (p ^ h) (mulSeries F p)))

/-- The full hypothesis package for the height-two question over a general ring:
`p` prime, `R` a `p`-torsion-free `ℤ_(p)`-algebra with `pR ≠ R`, `F` commutative,
`(H₂)`, and the `t^{p²}`-coefficient of `[p]_F` a unit mod `p`. -/
structure HeightTwoSetting (p : ℕ) (F : FormalGroup R) : Prop where
  prime : p.Prime
  ring : IsPTorsionFreeZpAlgebra p R
  pR_ne_top : Ideal.span {(p : R)} ≠ ⊤
  comm : F.IsComm
  H2 : Hh p 2 F
  exactHeight : CoeffUnitModP p 2 F

/-! ## 5. The conjectured exponent

`A(n) = ⌈np/(p²−1)⌉ − 1` for `n ≥ 1`; the source's `a₂(n) = max{0, ⌈c₂ n⌉ − 1}` with
`c₂ = p/(p²−1)` [Hex, Prop. 3.1].  Taking `Int.toNat` implements the `max{0, ·}`. -/

/-- `max{0, ⌈np/(p²−1)⌉ − 1}` (computed in `ℚ`, literally). -/
def katzA (p n : ℕ) : ℕ :=
  (⌈((n : ℚ) * p) / ((p : ℚ) ^ 2 - 1)⌉ - 1).toNat

/-- The source's floor sum `E₂(n) = Σ_{r ≥ 0} ⌊n / p^{2r+1}⌋` [Hex, §1.2, Theorem B]
(terms with `r ≥ n` vanish for `p ≥ 2`). -/
def E2 (p n : ℕ) : ℕ := ∑ r ∈ Finset.range (n + 1), n / p ^ (2 * r + 1)

/-- The source's `a₂(n) = max{E₂(n), ⌈np/(p²−1)⌉ − 1, 0}` exactly as in Theorem B. -/
def a2Source (p n : ℕ) : ℕ := max (E2 p n) (katzA p n)

/-! ## 6. The question -/

/-- Lower bound at order `n`: `v_p((Dⁿ f)(0)) ≥ A(n)` for every `f ∈ R⟦t⟧`. -/
def LowerBound (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  ∀ f : PowerSeries R, (katzA p n : ℕ∞) ≤ vp p (katzNumber F n f)

/-- Attainment at order `n`: some `f ∈ R⟦t⟧` has `v_p((Dⁿ f)(0)) = A(n)` exactly. -/
def Attained (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  ∃ f : PowerSeries R, vp p (katzNumber F n f) = (katzA p n : ℕ∞)

/-- "`min_{f ∈ R⟦t⟧} v_p((Dⁿ f)(0)) = A(n)`", as lower bound ∧ attainment. -/
def MinIsKatzA (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  LowerBound p F n ∧ Attained p F n

/-- **The question, general-ring form.**  For every `p`-torsion-free `ℤ_(p)`-algebra `R` with
`pR ≠ R` (in universe `u`), every commutative formal group law `F` over `R` satisfying `(H₂)`
whose `t^{p²}`-coefficient of `[p]_F` is a unit mod `p`, and every `n ≥ 1`,
`min_f v_p((Dⁿ f)(0)) = ⌈np/(p²−1)⌉ − 1`. -/
def KatzMinQuestion_general.{u} (p : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] (F : FormalGroup R), HeightTwoSetting p F →
    ∀ n : ℕ, 1 ≤ n → MinIsKatzA p F n

/-- **The question, Witt-vector form** (the setting of the source's sharpness statement
[Hex, Theorem A(2)]: `R = W(k)`, `k` perfect of characteristic `p`, `F` of exact height two). -/
def KatzMinQuestion_W.{u} (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (F : FormalGroup (WittVector p k)),
    F.IsComm → Hh p 2 F → CoeffUnitModP p 2 F →
    ∀ n : ℕ, 1 ≤ n → MinIsKatzA p F n

/-- The coefficientwise variant (source's Theorems A/B are stated as `Dⁿ f ∈ p^m R⟦t⟧`):
`p^A(n)` divides every coefficient of every `Dⁿ f`, and some `Dⁿ f` has a coefficient not
divisible by `p^(A(n)+1)`. (Not the primary formalization; see READING.md.) -/
def MinIsKatzA_coeffwise (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  (∀ f : PowerSeries R, ∀ j : ℕ, (katzA p n : ℕ∞) ≤ vp p (coeff j ((invDeriv F)^[n] f))) ∧
  (∃ f : PowerSeries R, ∃ j : ℕ, vp p (coeff j ((invDeriv F)^[n] f)) = (katzA p n : ℕ∞))

/-! ## 7. The Honda special case

[Hex, §1.2]: "The Honda formal group G_h over Z_p is the one with logarithm
Σ_{n≥0} T^{q^n}/p^n"; at `h = 2`, `q = p²`: `L(T) = Σ_k T^{p^{2k}} / p^k`.
We cannot *construct* the Honda law from Mathlib primitives without proving the integrality
of `L⁻¹(L(X)+L(Y))` (Hazewinkel's functional-equation lemma).  Instead we characterize it:
`F` over `R` is "the Honda law" if `L(F(X,Y)) = L(X) + L(Y)` in `R[1/p]⟦X,Y⟧`. -/

/-- The Honda height-two logarithm with coefficients in `R[1/p] = Localization.Away (p : R)`:
coefficient of `T^m` is `p^{-k}` if `m = p^{2k}`, else `0`. -/
def hondaLog2 (p : ℕ) (R : Type*) [CommRing R] : PowerSeries (Localization.Away (p : R)) :=
  PowerSeries.mk fun m =>
    by classical exact
      if h : ∃ k : ℕ, p ^ (2 * k) = m then
        (IsLocalization.Away.invSelf (p : R) : Localization.Away (p : R)) ^ (Nat.find h)
      else 0

/-- `F` has logarithm `hondaLog2`: `L(F(X,Y)) = L(X) + L(Y)` over `R[1/p]`. -/
def IsHondaLaw2 (p : ℕ) (F : FormalGroup R) : Prop :=
  let φ := algebraMap R (Localization.Away (p : R))
  let L := hondaLog2 p R
  PowerSeries.subst (F.map φ).toPowerSeries L =
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) L +
      PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) L

/-- **Honda case over `ℤ_p`** (the ring named in the source): every formal group law over
`ℤ_[p]` with logarithm `Σ T^{p^{2k}}/p^k` satisfies `min_f v_p((Dⁿ f)(0)) = A(n)` for `n ≥ 1`. -/
def KatzMinQuestion_Honda_Zp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ F : FormalGroup ℤ_[p], IsHondaLaw2 p F → ∀ n : ℕ, 1 ≤ n → MinIsKatzA p F n

/-- `ℤ_(p)`, the localization of `ℤ` at `(p)`. -/
abbrev Zloc (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

instance (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.mp hp.out)

/-- **Honda case over `ℤ_(p)`** (as phrased in the task). -/
def KatzMinQuestion_Honda_Zloc (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ F : FormalGroup (Zloc p), IsHondaLaw2 p F → ∀ n : ℕ, 1 ≤ n → MinIsKatzA p F n

end

end P2FidelityA
