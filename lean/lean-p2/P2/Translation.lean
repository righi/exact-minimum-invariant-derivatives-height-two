import Mathlib
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

/-!
# Katz's translation operators of a one-dimensional formal group law

For a formal group law `F(t, u)` over a commutative ring `R` and `g ∈ R⟦t⟧`, write
`g(F(t, u)) = ∑ⱼ (Δⱼ g)(t) uʲ`.  The **translation operators** `Δⱼ : R⟦t⟧ → R⟦t⟧` are `R`-linear
(they are defined over `R` itself, so they preserve `R⟦t⟧` by construction).

Main results (all over an arbitrary commutative ring `R`; no `ℚ`-algebra is needed):

* `P2.translationOp_zero`: `Δ₀ = id` (because `F(t, 0) = t`);
* `P2.translationOp_apply_one`: `Δⱼ 1 = 0` for `j ≥ 1`;
* `P2.pderiv_one_subst_eq`: for commutative `F`, the **invariance identity**
  `∂ᵤ [g(F(t,u))] = (D g)(F(t,u)) · P(u)`, where `D = F.invariantDerivation` and
  `P = F.invariantDifferential` (so `ω = P(u) du`);
* `P2.translationOp_succ`: the resulting **recurrence**
  `(j + 1) Δⱼ₊₁ g = ∑_{a ≤ j} P_a · Δ_{j-a}(D g)`.

The recurrence determines all `Δⱼ` from `D` and `P`; over a `ℚ`-algebra it is equivalent to Katz's
`∑ Δⱼ uʲ = exp(ℓ(u) D)`, but it is proved here without logarithms, exponentials or Taylor
expansions.

This file uses TauCeti's `FormalGroup.subst_invariantDifferential_mul_pderiv_one` (Apache-2.0).
-/

open MvPowerSeries

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-! ### Coefficient extraction in the second variable -/

/-- `uCoeff j G` is the coefficient of `uʲ` in `G(t, u)`, as a power series in `t`. -/
def uCoeff (j : ℕ) : MvPowerSeries (Fin 2) R →ₗ[R] PowerSeries R where
  toFun G := PowerSeries.mk fun i => coeff (Finsupp.single 0 i + Finsupp.single 1 j) G
  map_add' G H := by ext i; simp
  map_smul' c G := by ext i; simp

lemma coeff_uCoeff (j i : ℕ) (G : MvPowerSeries (Fin 2) R) :
    PowerSeries.coeff i (uCoeff j G) = coeff (Finsupp.single 0 i + Finsupp.single 1 j) G := by
  simp [uCoeff]

lemma uCoeff_one {j : ℕ} (hj : j ≠ 0) : uCoeff j (1 : MvPowerSeries (Fin 2) R) = 0 := by
  ext i
  rw [coeff_uCoeff, coeff_one, ite_eq_right, map_zero]
  intro h
  have := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  simp at this
  exact hj this

/-- `uCoeff j (∂ᵤ G) = (j + 1) • uCoeff (j + 1) G`. -/
lemma uCoeff_pderiv_one (j : ℕ) (G : MvPowerSeries (Fin 2) R) :
    uCoeff j (pderiv 1 G) = ((j : R) + 1) • uCoeff (j + 1) G := by
  ext i
  rw [coeff_uCoeff, coeff_pderiv, PowerSeries.coeff_smul, coeff_uCoeff, smul_eq_mul, mul_comm,
    add_assoc, ← Finsupp.single_add]
  simp

/-- Multiplication by `uᵐ` shifts the `u`-coefficients. -/
lemma uCoeff_mul_X_one_pow (j m : ℕ) (G : MvPowerSeries (Fin 2) R) :
    uCoeff j (G * X 1 ^ m) = if m ≤ j then uCoeff (j - m) G else 0 := by
  ext i
  rw [coeff_uCoeff, X_pow_eq, coeff_mul_monomial, mul_one]
  have hle : (Finsupp.single (1 : Fin 2) m ≤ Finsupp.single 0 i + Finsupp.single 1 j) ↔ m ≤ j := by
    rw [Finsupp.single_le_iff]; simp
  by_cases h : m ≤ j
  · rw [ite_eq_left (hle.mpr h), ite_eq_left h, coeff_uCoeff]
    congr 2
    exact Finsupp.ext fun s => by fin_cases s <;> simp
  · rw [ite_eq_right (mt hle.mp h), ite_eq_right h, map_zero]

/-- `u`-coefficients of a product with a power series in `u` alone: a finite convolution. -/
lemma uCoeff_mul_subst_X_one (j : ℕ) (G : MvPowerSeries (Fin 2) R) (h : PowerSeries R) :
    uCoeff j (G * PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) h) =
      ∑ a ∈ Finset.range (j + 1), PowerSeries.coeff a h • uCoeff (j - a) G := by
  have hX := PowerSeries.HasSubst.X (S := R) (1 : Fin 2)
  -- split `h = ∑_{a ≤ j} h_a Xᵃ + X^{j+1} h'`
  obtain ⟨h', hh'⟩ : ∃ h' : PowerSeries R,
      h' = PowerSeries.mk fun i => PowerSeries.coeff (i + (j + 1)) h := ⟨_, rfl⟩
  have hsplit : h = (∑ a ∈ Finset.range (j + 1), PowerSeries.C (PowerSeries.coeff a h) *
      PowerSeries.X ^ a) + PowerSeries.X ^ (j + 1) * h' := by
    ext n
    rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hn : n < j + 1
    · rw [ite_eq_left (Finset.mem_range.mpr hn), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (by simpa using hn), ite_eq_left (by omega), zero_add, hh', PowerSeries.coeff_mk,
        Nat.sub_add_cancel (by omega)]
  have hsubst : PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) h =
      (∑ a ∈ Finset.range (j + 1), PowerSeries.coeff a h • X 1 ^ a) +
        X 1 ^ (j + 1) * PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) h' := by
    conv_lhs => rw [hsplit]
    rw [← PowerSeries.coe_substAlgHom hX, map_add, map_sum, map_mul, map_pow,
      PowerSeries.coe_substAlgHom hX, PowerSeries.subst_X hX]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul hX, ← PowerSeries.coe_substAlgHom hX,
      map_pow, PowerSeries.coe_substAlgHom hX, PowerSeries.subst_X hX]
  rw [hsubst, mul_add, Finset.mul_sum, map_add, map_sum,
    show G * (X 1 ^ (j + 1) * PowerSeries.subst (X 1) h') =
      (G * PowerSeries.subst (X 1) h') * X 1 ^ (j + 1) by ring,
    uCoeff_mul_X_one_pow, ite_eq_right (by omega), add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [mul_smul_comm, map_smul, uCoeff_mul_X_one_pow,
    ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]

/-! ### The translation operators -/

lemma hasSubst_toPowerSeries (F : FormalGroup R) : PowerSeries.HasSubst F.toPowerSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff

/-- **Katz's translation operator** `Δⱼ`: `g(F(t, u)) = ∑ⱼ (Δⱼ g)(t) uʲ`. -/
def translationOp (F : FormalGroup R) (j : ℕ) : Module.End R (PowerSeries R) :=
  (uCoeff j).comp (PowerSeries.substAlgHom (hasSubst_toPowerSeries F)).toLinearMap

lemma translationOp_apply (F : FormalGroup R) (j : ℕ) (g : PowerSeries R) :
    translationOp F j g = uCoeff j (PowerSeries.subst F.toPowerSeries g) := by
  simp [translationOp, PowerSeries.coe_substAlgHom]

/-- `Δⱼ 1 = 0` for `j ≥ 1`. -/
lemma translationOp_apply_one (F : FormalGroup R) {j : ℕ} (hj : j ≠ 0) :
    translationOp F j 1 = 0 := by
  rw [translationOp_apply, ← PowerSeries.coe_substAlgHom (hasSubst_toPowerSeries F), map_one,
    uCoeff_one hj]

/-- `Δ₀ = id`, since `F(t, 0) = t`. -/
lemma translationOp_zero (F : FormalGroup R) (g : PowerSeries R) : translationOp F 0 g = g := by
  have hF := hasSubst_toPowerSeries F
  have hb : HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) := HasSubst.X_zero
  have key : subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)
      (PowerSeries.subst F.toPowerSeries g) = g := by
    rw [subst_powerSeriesSubst hb hF, F.add_zero PowerSeries.HasSubst.X', PowerSeries.X_subst]
  ext i
  rw [translationOp_apply, coeff_uCoeff, Finsupp.single_zero, add_zero, ← coeff_subst_X_zero, key]

/-! ### Invariance and the recurrence -/

/-- **Invariance identity** (commutative `F`): `∂ᵤ [g(F(t,u))] = (D g)(F(t,u)) · P(u)`, where
`D = F.invariantDerivation = P⁻¹ d/dt` and `P = F.invariantDifferential`. -/
theorem pderiv_one_subst_eq (F : FormalGroup R) [F.IsComm] (g : PowerSeries R) :
    pderiv 1 (PowerSeries.subst F.toPowerSeries g) =
      PowerSeries.subst F.toPowerSeries (F.invariantDerivation g) *
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) F.invariantDifferential := by
  have hF := hasSubst_toPowerSeries F
  rw [PowerSeries.pderiv_subst hF, ← F.subst_invariantDifferential_mul_pderiv_one,
    FormalGroup.invariantDerivation_apply, PowerSeries.subst_mul hF]
  have h1 : PowerSeries.subst F.toPowerSeries
      (subst ![(0 : PowerSeries R), PowerSeries.X] (pderiv 0 F.toPowerSeries)) *
      PowerSeries.subst F.toPowerSeries F.invariantDifferential = 1 := by
    rw [← PowerSeries.subst_mul hF, mul_comm, F.invariantDifferential_mul_subst_pderiv,
      ← PowerSeries.coe_substAlgHom hF, map_one]
  linear_combination (-PowerSeries.subst F.toPowerSeries (PowerSeries.derivative g) *
    pderiv 1 F.toPowerSeries) * h1

/-- **The translation recurrence** (commutative `F`):
`(j + 1) Δⱼ₊₁ g = ∑_{a ≤ j} P_a · Δ_{j-a}(D g)`. -/
theorem translationOp_succ (F : FormalGroup R) [F.IsComm] (j : ℕ) (g : PowerSeries R) :
    ((j : R) + 1) • translationOp F (j + 1) g =
      ∑ a ∈ Finset.range (j + 1), PowerSeries.coeff a F.invariantDifferential •
        translationOp F (j - a) (F.invariantDerivation g) := by
  rw [translationOp_apply, ← uCoeff_pderiv_one, pderiv_one_subst_eq, uCoeff_mul_subst_X_one]
  simp_rw [translationOp_apply]

end P2
