/-
Formalizer B: the exact-minimum QUESTION of hexagon:2611.00938v3 (Alderliefste),
§1.6 / §6, at height two.  Only definitions (Prop-valued) and sanity checks; no claim
is proved or assumed.  See READING.md for quotes and interpretive choices.
-/
import Mathlib

open PowerSeries

namespace P2FidelityB

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## Invariant derivation (source §1.1, §2)

"Its normalized invariant derivation is D = v(t) d/dt, where v(t) = ∂₂F(t,0),
so that (Dt)(0) = 1." -/

/-- `v(t) = ∂₂F(t,0)`: partial derivative of `F(X,Y)` in the second variable `Y`,
then substitute `X ↦ t`, `Y ↦ 0`. -/
def invVec (F : FormalGroup R) : PowerSeries R :=
  MvPowerSeries.subst ![PowerSeries.X, (0 : PowerSeries R)]
    (MvPowerSeries.pderiv (1 : Fin 2) F.toPowerSeries)

/-- The normalized invariant derivation `D = v(t) d/dt` on `R[[t]]`. -/
def invDer (F : FormalGroup R) (f : PowerSeries R) : PowerSeries R :=
  invVec F * derivative f

/-- `c(n) = (Dⁿ f)(0) ∈ R`. -/
def derivAtZero (F : FormalGroup R) (n : ℕ) (f : PowerSeries R) : R :=
  constantCoeff ((invDer F)^[n] f)

/-! ## The `[m]`-series, by iterating `F` -/

/-- The coordinate `t` as a point of `F` with values in `R[[t]]`. -/
def tPoint (F : FormalGroup R) : F.Point Unit := ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩

/-- `[m]_F(t)`: `[0] = 0`, `[m+1](t) = F([m](t), t)` (Mathlib's `nsmulRec` for the
`AddMonoid (F.Point Unit)` instance, whose addition is `x + y = F(x, y)`). -/
def mulSeries (F : FormalGroup R) (m : ℕ) : PowerSeries R := (m • tPoint F).val

/-! ## Hypotheses -/

/-- (H₂) of the source: `[p]_F(t) ∈ pR[[t]] + t^{p²}R[[t]]`, stated coefficientwise:
every coefficient of `[p]_F` in degree `< p²` lies in `pR`. -/
def H2 (p : ℕ) (F : FormalGroup R) : Prop :=
  ∀ m < p ^ 2, (p : R) ∣ coeff m (mulSeries F p)

/-- Exact height two (not part of (H₂); used by the source for sharpness, Theorem A(2)):
the coefficient `a_{p²}` of `[p]_F` is a unit modulo `p`. -/
def ExactHeight2 (p : ℕ) (F : FormalGroup R) : Prop :=
  IsUnit (Ideal.Quotient.mk (Ideal.span {(p : R)}) (coeff (p ^ 2) (mulSeries F p)))

/-- The source's base rings (§1.2): "a commutative ring in which every integer prime to `p`
is invertible and `p` is not a zero divisor", plus `pR ≠ R` (used in Theorem A(1)/B). -/
structure PTorsionFreeZpAlg (p : ℕ) (R : Type*) [CommRing R] : Prop where
  inv_coprime : ∀ m : ℕ, p.Coprime m → IsUnit (m : R)
  nzd : ∀ x : R, (p : R) * x = 0 → x = 0
  not_unit : ¬ IsUnit (p : R)

/-! ## Valuation and the bound `a₂(n)` -/

/-- `v_p(x) = sup {k : x ∈ p^k R} ∈ ℕ∞` (`⊤` for `x = 0`), i.e. `emultiplicity p x`. -/
def vp (p : ℕ) (x : R) : ℕ∞ := emultiplicity (p : R) x

/-- Floor sum at height two, `E₂(n) = Σ_{r ≥ 0} ⌊n / p^{2r+1}⌋` (terms with `r > n` vanish). -/
def E2 (p n : ℕ) : ℕ := ∑ r ∈ Finset.range (n + 1), n / p ^ (2 * r + 1)

/-- Theorem B: `a₂(n) = max { E₂(n), ⌈np/(p²−1)⌉ − 1, 0 }`. -/
def a2 (p n : ℕ) : ℕ :=
  (max (max (E2 p n : ℤ) (⌈((n : ℚ) * p) / ((p : ℚ) ^ 2 - 1)⌉ - 1)) 0).toNat

/-- The exact minimum of `v_p((Dⁿ f)(0))` over integral `f ∈ R[[t]]`. -/
def minVal (p : ℕ) (F : FormalGroup R) (n : ℕ) : ℕ∞ :=
  ⨅ f : PowerSeries R, vp p (derivAtZero F n f)

/-- "the exact minimum ... at order `n` equals `a₂(n)`". -/
def ExactMinAt (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  minVal p F n = (a2 p n : ℕ∞)

/-- Unfolded form: lower bound (Theorem B, claimed proved by the source) and attainment
(the open part). -/
def ExactMinAt' (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  (∀ f : PowerSeries R, (a2 p n : ℕ∞) ≤ vp p (derivAtZero F n f)) ∧
    ∃ f : PowerSeries R, vp p (derivAtZero F n f) = a2 p n

theorem exactMinAt_iff (p : ℕ) (F : FormalGroup R) (n : ℕ) :
    ExactMinAt p F n ↔ ExactMinAt' p F n := by
  constructor
  · intro h
    refine ⟨fun f => h ▸ iInf_le _ f, ?_⟩
    obtain ⟨f, hf⟩ := ciInf_mem (fun f : PowerSeries R => vp p (derivAtZero F n f))
    exact ⟨f, hf.trans h⟩
  · rintro ⟨hlow, f, hf⟩
    exact le_antisymm (iInf_le_of_le f hf.le) (le_iInf hlow)

/-! ## The questions -/

/-- **(Q)**, the main formalization: over `R = W(k)`, `k` perfect of characteristic `p`
(the setting of Theorem A(2)), for every commutative formal group law satisfying (H₂)
and of exact height two, the exact minimum of `v_p((Dⁿ f)(0))` over `f ∈ R[[t]]`
equals `a₂(n)` at every order `n`. -/
def Q (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (F : FormalGroup (WittVector p k)) [F.IsComm],
    H2 p F → ExactHeight2 p F → ∀ n : ℕ, ExactMinAt p F n

/-- (Q) over `ℤ_p = W(𝔽_p)` only. -/
def Q_Zp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F : FormalGroup ℤ_[p]) [F.IsComm],
    H2 p F → ExactHeight2 p F → ∀ n : ℕ, ExactMinAt p F n

/-- Stronger variant (not asked by the source in this form): any `p`-torsion-free
`ℤ_(p)`-algebra with `pR ≠ R`, exact height two meaning `a_{p²}` is a unit mod `p`. -/
def Q_general (p : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R], PTorsionFreeZpAlg p R →
    ∀ (F : FormalGroup R) [F.IsComm],
      H2 p F → ExactHeight2 p F → ∀ n : ℕ, ExactMinAt p F n

/-! ## The Honda formal group of height two over `ℤ_p` -/

open Classical in
/-- Logarithm of the Honda group `G₂`: `Σ_{n≥0} T^{q^n}/p^n`, `q = p²` (source §1.2). -/
def hondaLog (p : ℕ) [Fact p.Prime] : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun m => if h : ∃ n, m = (p ^ 2) ^ n then ((p : ℚ_[p]) ^ Nat.find h)⁻¹ else 0

/-- `F` (over `ℤ_p`) is the Honda law of height two: over `ℚ_p`, `L(F(X,Y)) = L(X) + L(Y)`
with `L` the Honda logarithm. (A law over a `ℚ`-algebra is determined by its normalized
logarithm, and `ℤ_p → ℚ_p` is injective, so this pins `F` down uniquely.) -/
def IsHonda2 (p : ℕ) [Fact p.Prime] (F : FormalGroup ℤ_[p]) : Prop :=
  PowerSeries.subst (F.map (algebraMap ℤ_[p] ℚ_[p])).toPowerSeries (hondaLog p) =
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (hondaLog p) +
      PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (hondaLog p)

/-- **(Q_Honda)**: for the Honda group `G₂` over `ℤ_p`, the exact minimum is `a₂(n)`
at every order. -/
def Q_Honda (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ F : FormalGroup ℤ_[p], IsHonda2 p F → ∀ n : ℕ, ExactMinAt p F n

end

end P2FidelityB
