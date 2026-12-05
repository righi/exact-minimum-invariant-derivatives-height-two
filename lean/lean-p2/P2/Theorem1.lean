import P2.HondaKatz

/-!
# Theorem 1 for TauCeti's Honda formal group law, in both normalisations

* `P2.invV_eq_of_isComm`: for a commutative formal group law, the paper's `v(t) = ∂₂F(t, 0)` equals
  TauCeti's `F_X(0, t) = ∂₁F(0, t)`, so `P2.invD F = F.invariantDerivation`.
* `P2.theorem1_hondaFormalGroup`: Theorem 1 (a), (b) for `D = (hondaFormalGroup p 2 R).invariantDerivation`.
* `P2.mainStatement_honda`: `MainStatement p (hondaFormalGroup p 2 R)` (exact minimum `A(n)`, paper
  normalisation `invD`).
-/

open MvPowerSeries

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-- For commutative `F`, `∂₂F(t, 0) = ∂₁F(0, t)`: the paper's and TauCeti's normalisations agree. -/
theorem invV_eq_of_isComm (F : FormalGroup R) [F.IsComm] :
    invV F = subst ![(0 : PowerSeries R), PowerSeries.X] (pderiv 0 F.toPowerSeries) := by
  have hsw : HasSubst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) R) := HasSubst.X_X
  have hY : pderiv 1 F.toPowerSeries = subst ![X 1, X 0] (pderiv 0 F.toPowerSeries) := by
    have := congrArg (pderiv (R := R) 1) (FormalGroup.IsComm.comm (F := F))
    rw [pderiv_subst hsw] at this
    simpa [Fin.sum_univ_two, pderiv_X_of_ne] using this
  have hb : HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) := HasSubst.X_zero
  rw [invV, hY, subst_comp_subst_apply hsw hb]
  congr 1
  funext s
  fin_cases s <;> simp [subst_X hb]

theorem invD_eq_invariantDerivation (F : FormalGroup R) [F.IsComm] :
    invD F = F.invariantDerivation := by
  rw [invD, invV_eq_of_isComm]; rfl

/-- **Theorem 1 (a), (b)** for TauCeti's `hondaFormalGroup p 2 R` and its invariant derivation. -/
theorem theorem1_hondaFormalGroup (p : ℕ) (hp : p.Prime) (R : Type) [CommRing R]
    (hloc : IsZpLocal p R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0) (hpR : ¬ IsUnit (p : R)) :
    let D : PowerSeries R → PowerSeries R :=
      haveI := Fact.mk hp; ⇑(TauCeti.hondaFormalGroup p 2 R).invariantDerivation
    ∀ n ≥ 1, (∀ f : PowerSeries R, (p : R) ^ A p n ∣ PowerSeries.constantCoeff (D^[n] f)) ∧
      ¬ (p : R) ^ (A p n + 1) ∣ PowerSeries.constantCoeff (D^[n] (PowerSeries.X ^ rWit p n)) ∧
      ∃ U : R, PowerSeries.constantCoeff (D^[n] (PowerSeries.X ^ rWit p n)) = (p : R) ^ A p n * U ∧
        (p : R) ∣ U - (-1) ^ jIdx p n * (unitConst p (rWit p n) : R) := by
  have := Fact.mk hp
  have h := theorem1Honda p hp R hloc htf hpR
  simp only at h ⊢
  rw [invariantDerivation_honda_eq p R]
  exact h

/-- **Corollary**: `MainStatement p (hondaFormalGroup p 2 R)` — the exact minimum of
`ord_p (Dⁿ f)(0)` is `A(n)` for every `n ≥ 1`, with `D = ∂₂F(t,0) d/dt` (paper normalisation). -/
theorem mainStatement_honda (p : ℕ) (hp : p.Prime) (R : Type) [CommRing R]
    (hloc : IsZpLocal p R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0) (hpR : ¬ IsUnit (p : R)) :
    haveI := Fact.mk hp; MainStatement p (TauCeti.hondaFormalGroup p 2 R) := by
  have := Fact.mk hp
  have h := theorem1Honda p hp R hloc htf hpR
  simp only at h
  intro n hn
  rw [invD_eq_invariantDerivation, invariantDerivation_honda_eq p R]
  exact ⟨(h n hn).1, _, (h n hn).2.1⟩

end P2

/-! ### Non-vacuity: the hypotheses hold for `ℤ_p` -/

namespace P2

/-- `ℤ_p` satisfies all ring hypotheses of `Theorem1HondaSpec`. -/
lemma padicInt_hyps (p : ℕ) [hp : Fact p.Prime] :
    IsZpLocal p ℤ_[p] ∧ (∀ x : ℤ_[p], (p : ℤ_[p]) * x = 0 → x = 0) ∧ ¬ IsUnit (p : ℤ_[p]) := by
  refine ⟨fun ℓ hℓ hne => ?_, fun x hx => ?_, ?_⟩
  · rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out hℓ).mpr (Ne.symm hne)
  · rcases mul_eq_zero.mp hx with h | h
    · exact absurd h (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    · exact h
  · rw [PadicInt.not_isUnit_iff, PadicInt.norm_natCast_lt_one_iff]

/-- **Theorem 1 over `ℤ_p`** (non-vacuous instance): for Honda's `G₂` over `ℤ_p`, the exact
minimum of `ord_p (Dⁿ f)(0)` is `A(n)` for every `n ≥ 1`. -/
theorem mainStatement_honda_padicInt (p : ℕ) [hp : Fact p.Prime] :
    MainStatement p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) := by
  obtain ⟨h1, h2, h3⟩ := padicInt_hyps p
  exact mainStatement_honda p hp.out ℤ_[p] h1 h2 h3

end P2
