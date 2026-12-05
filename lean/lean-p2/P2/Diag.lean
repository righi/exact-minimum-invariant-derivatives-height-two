import Mathlib

open PowerSeries

namespace P2

variable {R : Type*} [CommRing R]

/-- For `D = v d/dt` with `v(0) = 1`: `Dʲ tᵏ = t^(k-j) g` with `g(0) = k(k-1)⋯(k-j+1)`. -/
theorem iterate_X_pow (v : PowerSeries R) (hv : constantCoeff v = 1) (k : ℕ) :
    ∀ j ≤ k, ∃ g : PowerSeries R,
      ((v • derivative (R := R)) ^ j : Module.End R (PowerSeries R)) (X ^ k) = X ^ (k - j) * g ∧
        constantCoeff g = (k.descFactorial j : R) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨1, by simp, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨g, hg, hg0⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
    refine ⟨v * (((m : R⟦X⟧) + 1) * g + X * derivative (R := R) g), ?_, ?_⟩
    · rw [pow_succ', mul_apply_eq_comp, hg, hm, show k - (j + 1) = m by omega]
      rw [LinearMap.smul_apply, Derivation.coeFn_coe, Derivation.leibniz, derivative_X_pow]
      simp only [smul_eq_mul, map_natCast, Nat.add_sub_cancel]
      push_cast
      ring
    · have hkj : ((k - j : ℕ) : R) = (m : R) + 1 := by rw [hm]; push_cast; ring
      simp [hg0, Nat.descFactorial_succ, hv, hkj]

theorem constantCoeff_iterate_X_pow_self (v : PowerSeries R) (hv : constantCoeff v = 1) (n : ℕ) :
    constantCoeff (((v • derivative (R := R)) ^ n : Module.End R (PowerSeries R)) (X ^ n)) =
      (n.factorial : R) := by
  obtain ⟨g, hg, hg0⟩ := iterate_X_pow v hv n n le_rfl
  simp [hg, hg0, Nat.descFactorial_self]

end P2
