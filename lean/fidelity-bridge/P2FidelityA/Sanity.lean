import P2FidelityA.Defs

/-! Sanity checks: the definitions are not vacuous. -/

namespace P2FidelityA

open PowerSeries FormalGroup

noncomputable section

variable {R : Type*} [CommRing R]

lemma hasSubst_X_zero : MvPowerSeries.HasSubst ![PowerSeries.X, (0 : PowerSeries R)] :=
  MvPowerSeries.HasSubst.X_zero

lemma subst_X_zero_one :
    MvPowerSeries.subst ![PowerSeries.X, (0 : PowerSeries R)] (1 : MvPowerSeries (Fin 2) R) = 1 := by
  rw [← MvPowerSeries.coe_substAlgHom hasSubst_X_zero, map_one]

/-- For `𝔾ₐ(X,Y) = X + Y`: `v = 1`. -/
lemma invVec_Ga : invVec (𝔾ₐ (R := R)) = 1 := by
  simp [invVec, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne, subst_X_zero_one]

/-- For `𝔾ₘ(X,Y) = X + Y + XY`: `v = 1 + t`. -/
lemma invVec_Gm : invVec (𝔾ₘ (R := R)) = 1 + PowerSeries.X := by
  simp [invVec, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne, subst_X_zero_one,
    MvPowerSeries.subst_add hasSubst_X_zero, MvPowerSeries.subst_X hasSubst_X_zero]

/-- For `𝔾ₐ`, `D = d/dt`. -/
lemma invDeriv_Ga (g : PowerSeries R) : invDeriv (𝔾ₐ (R := R)) g = derivative g := by
  simp [invDeriv, invVec_Ga]

/-- For `𝔾ₐ`, `(Dⁿ tⁿ)(0) = n!` (the witness shape of [Hex, Theorem A(1)]). -/
lemma katzNumber_Ga_X_pow (n : ℕ) :
    katzNumber (𝔾ₐ (R := R)) n (PowerSeries.X ^ n) = (n.factorial : R) := by
  have : invDeriv (𝔾ₐ (R := R)) = derivative := funext invDeriv_Ga
  simp [katzNumber, this, constantCoeff_iterate_derivative, coeff_X_pow]

/-- For `𝔾ₘ`, `D(1+t) = 1+t` [Hex, Remark 3.4]. -/
lemma invDeriv_Gm_one_add_X :
    invDeriv (𝔾ₘ (R := R)) (1 + PowerSeries.X) = 1 + PowerSeries.X := by
  simp [invDeriv, invVec_Gm]

/-- For `𝔾ₘ`, `(Dⁿ (1+t))(0) = 1` for all `n`: height one, nothing to divide by. -/
lemma katzNumber_Gm (n : ℕ) :
    katzNumber (𝔾ₘ (R := R)) n (1 + PowerSeries.X) = 1 := by
  have : (invDeriv (𝔾ₘ (R := R)))^[n] (1 + PowerSeries.X) = 1 + PowerSeries.X := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, invDeriv_Gm_one_add_X]
  simp [katzNumber, this]

/-- Normalization check `(Dt)(0) = 1` [Hex, §1.1] for `𝔾ₘ`. -/
example : katzNumber (𝔾ₘ (R := R)) 1 PowerSeries.X = 1 := by
  simp [katzNumber, invDeriv, invVec_Gm]

/-! ### `[n]_F` for `𝔾ₐ` and `𝔾ₘ` -/

lemma hasSubst_X_g (g : PowerSeries R) (hg : constantCoeff g = 0) :
    MvPowerSeries.HasSubst ![PowerSeries.X, g] :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun s => by
    fin_cases s
    · simp [PowerSeries.X]
    · show IsNilpotent (MvPowerSeries.constantCoeff g)
      rw [show MvPowerSeries.constantCoeff g = constantCoeff g from rfl, hg]
      exact IsNilpotent.zero

/-- `[n]_{𝔾ₐ}(t) = n t`. -/
lemma mulSeries_Ga (n : ℕ) : mulSeries (𝔾ₐ (R := R)) n = (n : PowerSeries R) * PowerSeries.X := by
  induction n with
  | zero => simp [mulSeries]
  | succ n ih =>
    have h := hasSubst_X_g ((n : PowerSeries R) * PowerSeries.X) (by simp)
    rw [mulSeries, ih]
    simp [MvPowerSeries.subst_add h, MvPowerSeries.subst_X h]
    ring

/-- `[2]_{𝔾ₘ}(t) = 2t + t²`. -/
lemma mulSeries_Gm_two :
    mulSeries (𝔾ₘ (R := R)) 2 = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  have h0 : mulSeries (𝔾ₘ (R := R)) 0 = 0 := rfl
  have h1 : mulSeries (𝔾ₘ (R := R)) 1 = PowerSeries.X := by
    rw [mulSeries, h0]
    simp [MvPowerSeries.subst_add hasSubst_X_zero, MvPowerSeries.subst_mul hasSubst_X_zero,
      MvPowerSeries.subst_X hasSubst_X_zero]
  have h := hasSubst_X_g (PowerSeries.X : PowerSeries R) (by simp)
  rw [mulSeries, h1]
  simp [MvPowerSeries.subst_add h, MvPowerSeries.subst_mul h, MvPowerSeries.subst_X h]
  ring

/-- `𝔾ₐ` satisfies `(H₂)` for every `p` (it has infinite height: `[p] ∈ pR⟦t⟧`). -/
lemma Hh_Ga (p h : ℕ) : Hh p h (𝔾ₐ (R := R)) :=
  ⟨PowerSeries.X, 0, by simp [mulSeries_Ga, map_natCast]⟩

/-- ... but `𝔾ₐ` over `ℤ` fails the exact-height condition: the unit condition is what
excludes infinite height. -/
lemma not_coeffUnitModP_Ga (p : ℕ) (hp : p.Prime) : ¬ CoeffUnitModP p 2 (𝔾ₐ (R := ℤ)) := by
  have hne : Ideal.span {(p : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun h => hp.ne_one (by exact_mod_cast Int.isUnit_iff_natAbs_eq.mp h)
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  have hp2 : p ^ 2 ≠ 1 := by
    have := hp.two_le; nlinarith
  simp [CoeffUnitModP, mulSeries_Ga, coeff_X, hp.ne_one]

/-! ### valuation and exponent -/

example : vp 2 (6 : ℤ) = 1 := by
  rw [vp, show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) from rfl, emultiplicity_eq_coe]; decide

example : vp 3 (0 : ℤ) = ⊤ := by simp [vp]

/-- Example 1.1 of [Hex] (`p = 2`), row `⌈2n/3⌉ − 1`, `n = 1, …, 9`. -/
example : (List.range 9).map (fun i => katzA 2 (i + 1)) = [0, 1, 1, 2, 3, 3, 4, 5, 5] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append]
  norm_num [katzA, Int.ceil_eq_iff]

/-- Example 1.1 of [Hex], row `⌊n/2⌋ + ⌊n/8⌋ + ⋯`. -/
example : (List.range 9).map (fun i => E2 2 (i + 1)) = [0, 1, 1, 2, 2, 3, 3, 5, 5] := by decide

/-- Non-vacuity of `Attained`: for `𝔾ₐ` over `ℤ`, `p = 2`, `n = 3`, `f = t³` gives
`(D³ t³)(0) = 6`, `v₂ = 1 = A(3)` (cf. Example 1.1 of [Hex]). -/
example : Attained 2 (𝔾ₐ (R := ℤ)) 3 := by
  refine ⟨PowerSeries.X ^ 3, ?_⟩
  rw [katzNumber_Ga_X_pow, show katzA 2 3 = 1 by norm_num [katzA, Int.ceil_eq_iff],
    vp, Nat.cast_one, show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) from rfl, emultiplicity_eq_coe]
  decide

/-! ### Honda logarithm -/

/-- The Honda logarithm starts with `T`. -/
example (p : ℕ) [Fact p.Prime] : coeff 1 (hondaLog2 p ℤ_[p]) = 1 := by
  classical
  have hex : ∃ k : ℕ, p ^ (2 * k) = 1 := ⟨0, by simp⟩
  rw [hondaLog2, coeff_mk, dite_eq_left hex, (Nat.find_eq_zero hex).2 (by simp), pow_zero]

/-- ... and its `T^{p²}` coefficient is `1/p`. -/
example (p : ℕ) [hp : Fact p.Prime] :
    coeff (p ^ 2) (hondaLog2 p ℤ_[p]) = IsLocalization.Away.invSelf (p : ℤ_[p]) := by
  classical
  have hex : ∃ k : ℕ, p ^ (2 * k) = p ^ 2 := ⟨1, by simp⟩
  have h1 : Nat.find hex = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by simp, fun n hn h => ?_⟩
    have := Nat.pow_right_injective hp.out.two_le h
    omega
  rw [hondaLog2, coeff_mk, dite_eq_left hex, h1, pow_one]

/-! ### ring hypotheses and the exponent -/

/-- `ℤ_p` satisfies the ring hypotheses of [Hex, §1.2]. -/
example (p : ℕ) [hp : Fact p.Prime] : IsPTorsionFreeZpAlgebra p ℤ_[p] where
  natCast_isUnit n hn := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hn
  p_nonZeroDivisor x hx := by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h (by exact_mod_cast hp.out.ne_zero)
    · exact h
/-- ... and `pℤ_p ≠ ℤ_p`. -/
example (p : ℕ) [hp : Fact p.Prime] : Ideal.span {(p : ℤ_[p])} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  exact PadicInt.p_nonunit
/-- [Hex, Prop. 3.1] at `p = 2`, `n ≤ 9`: the source's `a₂(n)` (with the floor sum) equals
`katzA` (Example 1.1, rows 3 and 2). -/
example : (List.range 9).map (fun i => a2Source 2 (i + 1)) = (List.range 9).map (fun i => katzA 2 (i + 1)) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  norm_num [a2Source, E2, katzA, Int.ceil_eq_iff, Finset.sum_range_succ]

end

end P2FidelityA
