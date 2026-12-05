import P2.HondaInvariant
import P2.KatzGeneral

/-!
# Lemma 2.1 for Honda's `G₂` and the discharge of `HondaKatzData`

Let `F = hondaFormalGroup p 2 R`, `q = p²`, `Δⱼ = translationOp F j` (Katz's translation operators,
defined over `R`, hence integral), and `D = ℓ'⁻¹ d/dt` (= TauCeti's invariant derivation of `F`).
The translation recurrence `(j+1) Δⱼ₊₁ = ∑_{a ≤ j} ℓ'_a Δ_{j-a} D`, together with
`ℓ' = 1 + p t^{q-1} + O(t^{q²-1})`, gives directly over `R`:

* `n! Δₙ = Dⁿ` for `n < q`;
* `q! Δ_q = D^q + (q-1)! p D`, i.e. `D^q = -w p^p D + w p^{p+1} Δ_q` with `w = q!/p^{p+1}`.

This is Lemma 2.1 of the paper, multiplied out so that no division occurs; Lemma 2.2
(`w ≡ 1 mod p`) is `P2.wConst_cast_zmod`.  Commutation `D Δ_q = Δ_q D` follows by cancelling
`q! = p^{p+1} w` (`p`-torsion-freeness, and `w` is a unit in a `ℤ_(p)`-algebra).
The general argument is in `P2/KatzGeneral.lean`; here we check the shape hypothesis with `c = 1`.
-/

open PowerSeries

noncomputable section

namespace P2

variable (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R]

/-! ### Coefficients of `ℓ'` below `q` -/

omit hp in
lemma coeff_hondaLogDeriv_eq_zero {a : ℕ} (ha0 : a ≠ 0) (ha : a < p ^ 2 - 1) :
    coeff a (hondaLogDeriv p R) = 0 := by
  classical
  rw [coeff_hondaLogDeriv, dite_eq_right]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · have : p ^ 2 ≤ (p ^ 2) ^ (k + 1) :=
      Nat.le_self_pow (by omega) _
    omega

lemma coeff_hondaLogDeriv_top : coeff (p ^ 2 - 1) (hondaLogDeriv p R) = p := by
  classical
  have hq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.out.one_lt
  have h : ∃ k, p ^ 2 - 1 + 1 = (p ^ 2) ^ k := ⟨1, by rw [pow_one]; omega⟩
  rw [coeff_hondaLogDeriv, dite_eq_left h]
  have : Nat.find h = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by simp; omega, fun n hn => ?_⟩
    interval_cases n; simp; omega
  rw [this, pow_one]

/-! ### Honda's law has the height-two shape with `c = 1` -/

theorem hasShape_honda : HasShape p (honda p R) 1 := by
  rw [HasShape, invariantDifferential_honda, mul_one]
  exact ⟨fun a ha0 ha => coeff_hondaLogDeriv_eq_zero p R ha0 ha, coeff_hondaLogDeriv_top p R⟩

theorem invCoeff_honda : invCoeff (honda p R) = hondaV p R := by
  ext n
  have h := congrArg (coeff n) (invariantDerivation_honda p R PowerSeries.X)
  rwa [invariantDerivation_eq_Dop, Dop_apply, Dop_apply, derivative_X, mul_one, mul_one] at h

/-- **Stage 2 target, proved**: `HondaKatzData p R` for every `p`-torsion-free `ℤ_(p)`-algebra. -/
theorem hondaKatzData_holds' (hloc : IsZpLocal p R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0) :
    HondaKatzData p R := by
  have hq : p ^ 2 ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hs := hasShape_honda p R
  refine ⟨translationOp (honda p R) (p ^ 2), wConst p, ?_, translationOp_apply_one _ hq,
    natCast_dvd_wConst_sub_one p, fun n hn f => ⟨translationOp (honda p R) n f, ?_⟩, fun f => ?_⟩
  · rw [← invCoeff_honda]; exact commute_of_shape hs hloc htf
  · rw [← invCoeff_honda, factorial_smul_of_shape hs n hn]
  · rw [← invCoeff_honda, identity_of_shape hs, mul_one]

end P2

namespace P2

/-- `HondaKatzData` in the form used by `theorem1HondaSpec_of_katzData`. -/
theorem hondaKatzData_holds (p : ℕ) (hp : p.Prime) (R : Type) [CommRing R] (hloc : IsZpLocal p R)
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0) : HondaKatzData p R :=
  haveI := Fact.mk hp
  hondaKatzData_holds' p R hloc htf

/-- **Theorem 1 (Honda), parts (a) and (b)**, unconditionally: for `D = ℓ'(t)⁻¹ d/dt` over a
`p`-torsion-free `ℤ_(p)`-algebra with `pR ≠ R`, `min_f ord_p (Dⁿ f)(0) = A(n)`, attained at
`t^{r(n)}` with the explicit unit law. -/
theorem theorem1Honda (p : ℕ) : Theorem1HondaSpec p :=
  theorem1HondaSpec_of_katzData p fun hp R _ hloc htf => hondaKatzData_holds p hp R hloc htf

end P2
