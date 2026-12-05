import P2.HondaReduction
import TauCeti.RingTheory.FormalGroup.Honda

/-!
# The invariant differential of Honda's height-two formal group law

For TauCeti's `hondaFormalGroup p 2 R` over an arbitrary commutative ring `R`:

* `P2.invariantDifferential_honda`: its invariant differential is
  `ℓ'(t) = ∑ₖ pᵏ t^{q^k - 1}` (`P2.hondaLogDeriv`), `q = p²`;
* `P2.invariantDerivation_honda`: its invariant derivation is `ℓ'(t)⁻¹ d/dt = hondaV • d/dt`
  (paper (I2)), i.e. the operator `D` of `Theorem1HondaSpec` is TauCeti's invariant derivation.

The proof computes over `ℚ` via `TauCeti.log_hondaFormalGroup` and transports to `ℤ` (injectivity of
`ℤ → ℚ`) and then to `R` (`TauCeti.map_hondaFormalGroup`); no localisation of `R` is needed.
-/

open PowerSeries

noncomputable section

namespace P2

variable (p : ℕ) [hp : Fact p.Prime]

/-- Honda's formal group law of height two (TauCeti). -/
abbrev honda (R : Type*) [CommRing R] : FormalGroup R := TauCeti.hondaFormalGroup p 2 R

omit hp in
lemma coeff_hondaLogDeriv_intCast (S : Type*) [CommRing S] (m : ℕ) :
    coeff m (hondaLogDeriv p S) = ((coeff m (hondaLogDeriv p ℤ) : ℤ) : S) := by
  classical
  rw [coeff_hondaLogDeriv, coeff_hondaLogDeriv]
  split_ifs <;> simp

lemma invariantDifferential_honda_rat :
    (honda p ℚ).invariantDifferential = hondaLogDeriv p ℚ := by
  classical
  rw [← FormalGroup.derivative_log, TauCeti.log_hondaFormalGroup]
  ext m
  rw [coeff_derivative, coeff_hondaLogDeriv]
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  split_ifs with h
  · have hk := Nat.find_spec h
    set k := Nat.find h
    have hk' : m + 1 = p ^ (k * ((2 : ℕ+) : ℕ)) := by rw [hk, h2, ← pow_mul, mul_comm]
    rw [hk', TauCeti.coeff_hondaLog_pow_mul hp.out.one_lt]
    have hc : ((m : ℚ) + 1) = ((p : ℚ) ^ k) ^ 2 := by
      have := congrArg (Nat.cast (R := ℚ)) hk
      push_cast at this
      rw [this]; ring
    rw [hc, smul_eq_mul, mul_one]
    have hp0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    field_simp
  · rw [TauCeti.coeff_hondaLog_eq_zero hp.out.one_lt, zero_mul]
    intro k hk
    exact h ⟨k, by rw [← hk, h2, ← pow_mul, mul_comm]⟩

/-- **Honda's invariant differential** over any commutative ring is `ℓ'(t) = ∑ₖ pᵏ t^{q^k-1}`. -/
theorem invariantDifferential_honda (R : Type*) [CommRing R] :
    (honda p R).invariantDifferential = hondaLogDeriv p R := by
  ext m
  have hR : honda p R = (honda p ℤ).map (Int.castRingHom R) :=
    (TauCeti.map_hondaFormalGroup p 2 _).symm
  have hQ := (honda p ℤ).coeff_invariantDifferential_map (Int.castRingHom ℚ) m
  rw [TauCeti.map_hondaFormalGroup, invariantDifferential_honda_rat,
    coeff_hondaLogDeriv_intCast] at hQ
  have hZ : coeff m (honda p ℤ).invariantDifferential = coeff m (hondaLogDeriv p ℤ) :=
    Int.cast_injective (α := ℚ) (by simpa using hQ.symm)
  rw [hR, FormalGroup.coeff_invariantDifferential_map, hZ, coeff_hondaLogDeriv_intCast p R m]
  simp

omit hp in
lemma hondaV_mul_hondaLogDeriv (R : Type*) [CommRing R] :
    hondaV p R * hondaLogDeriv p R = 1 := by
  unfold hondaV
  exact invOfUnit_mul _ _ (by rw [constantCoeff_hondaLogDeriv]; simp)

/-- **(I2) for TauCeti's Honda law**: its invariant derivation is `D = ℓ'(t)⁻¹ d/dt`. -/
theorem invariantDerivation_honda (R : Type*) [CommRing R] (g : PowerSeries R) :
    (honda p R).invariantDerivation g = Dop (hondaV p R) g := by
  rw [FormalGroup.invariantDerivation_apply, Dop_apply]
  congr 1
  have h1 := (honda p R).invariantDifferential_mul_subst_pderiv
  rw [invariantDifferential_honda] at h1
  calc _ = (hondaV p R * hondaLogDeriv p R) *
        MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
          (MvPowerSeries.pderiv 0 (honda p R).toPowerSeries) := by
        rw [hondaV_mul_hondaLogDeriv, one_mul]
    _ = hondaV p R := by rw [mul_assoc, h1, mul_one]

/-- The same statement as an equality of derivations. -/
theorem invariantDerivation_honda_eq (R : Type*) [CommRing R] :
    (honda p R).invariantDerivation = hondaV p R • PowerSeries.derivative (R := R) := by
  exact Derivation.ext fun g => invariantDerivation_honda p R g

end P2
