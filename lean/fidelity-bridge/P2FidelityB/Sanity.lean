import P2FidelityB.Question

open PowerSeries

namespace P2FidelityB

variable {R : Type*} [CommRing R]

/-! ## Sanity checks (non-vacuity / non-triviality)

All proofs below are `sorry`-free and `decide` is used only on closed `ℕ∞` facts. -/

section values

/-- Example 1.1 of the source (p = 2): the row `a₂(n)` for `n = 1, …, 9` is
`0 1 1 2 3 3 4 5 5`. -/
example : a2 2 1 = 0 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 2 = 1 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 3 = 1 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 4 = 2 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 5 = 3 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 6 = 3 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 7 = 4 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 8 = 5 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 2 9 = 5 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
example : a2 3 8 = 2 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]

end values

/-! ### `D`, `[m]` for `Ĝ_a` and `Ĝ_m`; role of each hypothesis -/

theorem subst_one' {a : Fin 2 → PowerSeries R} (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (1 : MvPowerSeries (Fin 2) R) = 1 := by
  rw [← MvPowerSeries.coe_substAlgHom ha, map_one]

theorem invVec_Gm : invVec (FormalGroup.𝔾ₘ (R := R)) = 1 + PowerSeries.X := by
  have ha : MvPowerSeries.HasSubst ![PowerSeries.X, (0 : PowerSeries R)] := MvPowerSeries.HasSubst.X_zero
  simp only [invVec, FormalGroup.𝔾ₘ_toPowerSeries, map_add, Derivation.leibniz,
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  simp [MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, subst_one' ha]

theorem invVec_Ga : invVec (FormalGroup.𝔾ₐ (R := R)) = 1 := by
  have ha : MvPowerSeries.HasSubst ![PowerSeries.X, (0 : PowerSeries R)] := MvPowerSeries.HasSubst.X_zero
  simp only [invVec, FormalGroup.𝔾ₐ_toPowerSeries, map_add,
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  simp [subst_one' ha]

theorem invDer_Ga (f : R⟦X⟧) : invDer (FormalGroup.𝔾ₐ (R := R)) f = derivative f := by
  simp [invDer, invVec_Ga]

theorem hasSubst_pair {a b : PowerSeries R} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    MvPowerSeries.HasSubst ![a, b] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> simpa

theorem mulSeries_Ga (m : ℕ) : mulSeries (FormalGroup.𝔾ₐ (R := R)) m = (m : R⟦X⟧) * X := by
  induction m with
  | zero => simp [mulSeries]
  | succ m ih =>
    have : ((m+1) • tPoint (FormalGroup.𝔾ₐ (R := R))) = m • tPoint _ + tPoint _ := rfl
    simp only [mulSeries] at ih ⊢
    rw [this, FormalGroup.add_apply, ih]
    have h := hasSubst_pair (R := R) (a := (m : R⟦X⟧) * X) (b := X) (by simp) (by simp)
    change MvPowerSeries.subst ![(m : R⟦X⟧) * X, (X : R⟦X⟧)] _ = _
    rw [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add h, MvPowerSeries.subst_X h,
      MvPowerSeries.subst_X h]
    simp; ring

theorem mulSeries_Gm (m : ℕ) : mulSeries (FormalGroup.𝔾ₘ (R := R)) m = (1 + X) ^ m - 1 := by
  induction m with
  | zero => simp [mulSeries]
  | succ m ih =>
    have : ((m+1) • tPoint (FormalGroup.𝔾ₘ (R := R))) = m • tPoint _ + tPoint _ := rfl
    simp only [mulSeries] at ih ⊢
    rw [this, FormalGroup.add_apply, ih]
    have h := hasSubst_pair (R := R) (a := (1 + X) ^ m - 1) (b := X) (by simp) (by simp)
    change MvPowerSeries.subst ![(1 + X) ^ m - 1, (X : R⟦X⟧)] _ = _
    rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add h, MvPowerSeries.subst_add h,
      MvPowerSeries.subst_mul h, MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
    simp; ring

theorem H2_Ga (p : ℕ) : H2 p (FormalGroup.𝔾ₐ (R := R)) := by
  intro m _
  rw [mulSeries_Ga]
  have : ((p : R⟦X⟧) * X) = (p : R) • X := by simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [this, coeff_smul]
  exact dvd_mul_right _ _

theorem not_exactHeight2_Ga (p : ℕ) (hp : ¬ IsUnit (p : R)) :
    ¬ ExactHeight2 p (FormalGroup.𝔾ₐ (R := R)) := by
  intro h
  have h0 : Ideal.Quotient.mk (Ideal.span {(p : R)}) (coeff (p ^ 2) (mulSeries FormalGroup.𝔾ₐ p)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mulSeries_Ga]
    have : ((p : R⟦X⟧) * X) = (p : R) • X := by simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    rw [this, coeff_smul]
    exact dvd_mul_right _ _
  rw [ExactHeight2, h0, isUnit_zero_iff] at h
  apply hp
  rw [← Ideal.span_singleton_eq_top]
  exact Ideal.Quotient.zero_eq_one_iff.mp h

theorem derivAtZero_Ga (n : ℕ) (f : R⟦X⟧) :
    derivAtZero (FormalGroup.𝔾ₐ (R := R)) n f = n.factorial * coeff n f := by
  have : invDer (FormalGroup.𝔾ₐ (R := R)) = ⇑(derivative (R := R)) := funext invDer_Ga
  rw [derivAtZero, this, constantCoeff_iterate_derivative]

theorem not_exactMinAt_Ga : ¬ ExactMinAt 2 (FormalGroup.𝔾ₐ (R := R)) 4 := by
  intro h
  have h3 : (3 : ℕ∞) ≤ minVal 2 (FormalGroup.𝔾ₐ (R := R)) 4 := by
    refine le_iInf fun f => ?_
    rw [vp, derivAtZero_Ga]
    apply le_emultiplicity_of_pow_dvd
    refine Dvd.dvd.mul_right ⟨3, ?_⟩ _
    norm_num [Nat.factorial]
  have ha : a2 2 4 = 2 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
  rw [ExactMinAt, ha] at h
  rw [h] at h3
  exact absurd h3 (by decide)

theorem not_H2_Gm (hp : ¬ IsUnit (2 : R)) : ¬ H2 2 (FormalGroup.𝔾ₘ (R := R)) := by
  intro h
  have := h 2 (by norm_num)
  rw [mulSeries_Gm] at this
  have hc : coeff 2 ((1 + X : R⟦X⟧) ^ 2 - 1) = 1 := by
    simp [add_sq, coeff_X_pow, coeff_one, coeff_X]
  rw [hc] at this
  exact hp (isUnit_of_dvd_one (by exact_mod_cast this))

theorem iterate_invDer_Gm (n : ℕ) :
    (invDer (FormalGroup.𝔾ₘ (R := R)))^[n] (1 + X) = 1 + X := by
  apply Function.iterate_fixed
  simp [invDer, invVec_Gm]

theorem not_exactMinAt_Gm (hp : ¬ IsUnit (2 : R)) :
    ¬ ExactMinAt 2 (FormalGroup.𝔾ₘ (R := R)) 2 := by
  intro h
  have h0 : minVal 2 (FormalGroup.𝔾ₘ (R := R)) 2 = 0 := by
    refine le_antisymm (iInf_le_of_le (1 + X) ?_) zero_le
    rw [vp, derivAtZero, iterate_invDer_Gm]
    simp only [map_add, map_one, constantCoeff_X, add_zero]
    rw [emultiplicity_eq_zero.mpr]
    intro hd
    exact hp (isUnit_of_dvd_one (by exact_mod_cast hd))
  have ha : a2 2 2 = 1 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
  rw [ExactMinAt, ha, h0] at h
  exact absurd h (by decide)

theorem ptf_padicInt (p : ℕ) [Fact p.Prime] : PTorsionFreeZpAlg p ℤ_[p] where
  inv_coprime m hm := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hm)
  nzd x hx := by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    · exact h
  not_unit h := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_p] at h
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [inv_eq_one] at h
    linarith

theorem two_not_unit_padicInt : ¬ IsUnit (2 : ℤ_[2]) := by
  simpa using (ptf_padicInt 2).not_unit

/-- The exact-height hypothesis is not decorative: dropping it from `Q_general` gives a
false statement (witness: the additive group over `ℤ_2`, at `n = 4`). -/
theorem exactHeight2_needed :
    ¬ (∀ (R : Type) [CommRing R], PTorsionFreeZpAlg 2 R →
        ∀ (F : FormalGroup R) [F.IsComm], H2 2 F → ∀ n : ℕ, ExactMinAt 2 F n) :=
  fun h => not_exactMinAt_Ga (h ℤ_[2] (ptf_padicInt 2) FormalGroup.𝔾ₐ (H2_Ga 2) 4)

/-- Without (H₂) even the lower-bound half fails: `Ĝ_m` over `ℤ_2` (height one) has
`(D² (1+t))(0) = 1`, valuation `0 < a₂(2) = 1`. -/
theorem lowerBound_fails_Gm :
    ¬ ∀ f : ℤ_[2]⟦X⟧, (a2 2 2 : ℕ∞) ≤ vp 2 (derivAtZero (FormalGroup.𝔾ₘ (R := ℤ_[2])) 2 f) := by
  intro h
  have h1 := h (1 + X)
  have ha : a2 2 2 = 1 := by norm_num [a2, E2, Finset.sum_range_succ, Int.ceil_eq_iff]
  rw [ha, vp, derivAtZero, iterate_invDer_Gm] at h1
  simp only [map_add, map_one, constantCoeff_X, add_zero, Nat.cast_one] at h1
  rw [emultiplicity_eq_zero.mpr] at h1
  · exact absurd h1 (by decide)
  · intro hd
    exact two_not_unit_padicInt (isUnit_of_dvd_one (by exact_mod_cast hd))

theorem Q_general_imp_Q_Zp (p : ℕ) [Fact p.Prime] : Q_general p → Q_Zp p :=
  fun h F _ h2 he n => h ℤ_[p] (ptf_padicInt p) F h2 he n

end P2FidelityB
