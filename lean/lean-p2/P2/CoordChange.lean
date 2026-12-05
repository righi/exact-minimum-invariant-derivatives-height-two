import Mathlib
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic

/-!
# Invariant derivations under a change of coordinate

Let `F` be a formal group law over a commutative ring `R` and `φ` a formal coordinate
(`TauCeti.FormalCoordinate R`, `φ = u X + ⋯`, `u` a unit). TauCeti's `φ • F` is the law
`φ(F(φ⁻¹X, φ⁻¹Y))`, i.e. `F` written in the new parameter `z = φ(t)`.

Main results (general `F`, no commutativity, any commutative `R`; upstream candidates):

* `P2.subst_invariantDifferential_smul_mul_derivative`:
  `P_{φ•F}(φ(t)) · φ'(t) = u · P_F(t)` (the invariant differential pulls back along `φ`);
* `P2.subst_invariantDerivation_smul`: for strict `φ` (`u = 1`),
  `(D_{φ•F} g)(φ(t)) = D_F (g(φ(t)))`, i.e. `D_{φ•F} = σ_φ⁻¹ ∘ D_F ∘ σ_φ` with `σ_φ g = g ∘ φ`;
* `P2.subst_iterate_invariantDerivation_smul` and
  `P2.constantCoeff_iterate_invariantDerivation_smul`: the same for `Dⁿ`, and hence
  `(Dⁿ_F (g ∘ φ))(0) = (Dⁿ_{φ•F} g)(0)`;
* `P2.forall_dvd_constantCoeff_iterate_smul_iff`: the set of values `{(Dⁿ f)(0) : f ∈ R⟦t⟧}` is
  the same for `F` and `φ • F`, so any statement about the minimum of `ord_p (Dⁿ f)(0)` (or any
  other property of these values) is invariant under strict coordinate change.

This file uses TauCeti's `FormalGroup.smulIso`, `TauCeti.FormalGroupHom.subst_invariantDifferential_
mul_derivative` and `FormalCoordinate` (Apache-2.0).
-/

open PowerSeries TauCeti

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-- The invariant differential pulls back along a change of coordinate:
`P_{φ•F}(φ(t)) · φ'(t) = φ₁ · P_F(t)`, `φ₁ = coeff 1 φ`. -/
theorem subst_invariantDifferential_smul_mul_derivative (φ : FormalCoordinate R)
    (F : FormalGroup R) :
    subst φ.toPowerSeries (φ • F).invariantDifferential * derivative φ.toPowerSeries =
      coeff 1 φ.toPowerSeries • F.invariantDifferential := by
  have h := (FormalGroup.smulIso φ F).toHom.subst_invariantDifferential_mul_derivative
  simpa using h

lemma isUnit_invariantDifferential (F : FormalGroup R) : IsUnit F.invariantDifferential := by
  rw [isUnit_iff_constantCoeff, FormalGroup.constantCoeff_invariantDifferential]
  exact isUnit_one

/-- **Invariant derivations are conjugate under a strict change of coordinate**:
`(D_{φ•F} g)(φ) = D_F (g(φ))`. -/
theorem subst_invariantDerivation_smul (φ : FormalCoordinate R) (F : FormalGroup R)
    (hφ : coeff 1 φ.toPowerSeries = 1) (g : PowerSeries R) :
    subst φ.toPowerSeries ((φ • F).invariantDerivation g) =
      F.invariantDerivation (subst φ.toPowerSeries g) := by
  have hP := subst_invariantDifferential_smul_mul_derivative φ F
  rw [hφ, one_smul] at hP
  apply (isUnit_invariantDifferential F).mul_left_cancel
  rw [FormalGroup.invariantDifferential_mul_invariantDerivation, derivative_subst φ.hasSubst,
    ← hP, mul_comm (subst _ _) (derivative _), mul_assoc, ← subst_mul φ.hasSubst,
    FormalGroup.invariantDifferential_mul_invariantDerivation, mul_comm]

/-- Iterated form of `P2.subst_invariantDerivation_smul`. -/
theorem subst_iterate_invariantDerivation_smul (φ : FormalCoordinate R) (F : FormalGroup R)
    (hφ : coeff 1 φ.toPowerSeries = 1) (n : ℕ) (g : PowerSeries R) :
    subst φ.toPowerSeries ((⇑(φ • F).invariantDerivation)^[n] g) =
      (⇑F.invariantDerivation)^[n] (subst φ.toPowerSeries g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      subst_invariantDerivation_smul φ F hφ, ih]

/-- `(Dⁿ_F (g ∘ φ))(0) = (Dⁿ_{φ•F} g)(0)` for a strict coordinate `φ`. -/
theorem constantCoeff_iterate_invariantDerivation_smul (φ : FormalCoordinate R)
    (F : FormalGroup R) (hφ : coeff 1 φ.toPowerSeries = 1) (n : ℕ) (g : PowerSeries R) :
    constantCoeff ((⇑F.invariantDerivation)^[n] (subst φ.toPowerSeries g)) =
      constantCoeff ((⇑(φ • F).invariantDerivation)^[n] g) := by
  rw [← subst_iterate_invariantDerivation_smul φ F hφ,
    FormalCoordinate.constantCoeff_subst_toPowerSeries]

/-- Every power series is `g ∘ φ` for some `g` (namely `g = f ∘ φ⁻¹`). -/
lemma subst_subst_inv_toPowerSeries (φ : FormalCoordinate R) (f : PowerSeries R) :
    subst φ.toPowerSeries (subst φ⁻¹.toPowerSeries f) = f := by
  rw [FormalCoordinate.subst_subst, inv_mul_cancel, FormalCoordinate.toPowerSeries_one,
    X_subst]

/-- **Coordinate invariance of the values `(Dⁿ f)(0)`**: for a strict coordinate `φ`, a property
holds for all `(Dⁿ_F f)(0)` iff it holds for all `(Dⁿ_{φ•F} f)(0)`. -/
theorem forall_constantCoeff_iterate_smul_iff (φ : FormalCoordinate R) (F : FormalGroup R)
    (hφ : coeff 1 φ.toPowerSeries = 1) (n : ℕ) (Q : R → Prop) :
    (∀ f, Q (constantCoeff ((⇑F.invariantDerivation)^[n] f))) ↔
      ∀ f, Q (constantCoeff ((⇑(φ • F).invariantDerivation)^[n] f)) := by
  constructor
  · intro h f
    rw [← constantCoeff_iterate_invariantDerivation_smul φ F hφ]
    exact h _
  · intro h f
    rw [← subst_subst_inv_toPowerSeries φ f, constantCoeff_iterate_invariantDerivation_smul φ F hφ]
    exact h _

end P2
