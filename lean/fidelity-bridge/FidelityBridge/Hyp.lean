import FidelityBridge.Basic

/-!
# Fidelity bridge, part 2: the hypotheses agree

* ring hypotheses: `P2.IsZpLocal` + torsion-free + `¬ IsUnit p` vs A's `IsPTorsionFreeZpAlgebra` +
  `span {p} ≠ ⊤` vs B's `PTorsionFreeZpAlg` (for `p` prime);
* the `[p]`-series: A's `mulSeries` (`[n+1] = F(t,[n])`) vs ours/B's (`(n • t).val`, i.e.
  `[n+1] = F([n],t)`), equal for commutative `F`;
* (H₂): A's `Hh p 2` (sum decomposition) vs ours/B's coefficientwise `H2`;
* the unit condition: `P2.AqUnitModP` (`∃ b, p ∣ a b − 1`) vs A's `CoeffUnitModP p 2` / B's
  `ExactHeight2` (`IsUnit` in `R ⧸ (p)`).
-/

open PowerSeries

noncomputable section

namespace FidelityBridge

variable {R : Type*} [CommRing R]

/-! ## Ring hypotheses -/

theorem isZpLocal_iff_A (p : ℕ) (hp : p.Prime) :
    P2.IsZpLocal p R ↔ ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : R) := by
  constructor
  · intro h n hn
    induction n using Nat.recOnMul with
    | zero => exact absurd (dvd_zero p) hn
    | one => simp
    | prime ℓ hℓ =>
      exact h ℓ hℓ (fun he => hn (he ▸ dvd_refl p))
    | mul a b iha ihb =>
      rw [Nat.cast_mul]
      exact (iha fun h' => hn (h'.mul_right b)).mul (ihb fun h' => hn (h'.mul_left a))
  · intro h ℓ hℓ hne
    exact h ℓ fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 hd).symm

theorem isZpLocal_iff_B (p : ℕ) (hp : p.Prime) :
    P2.IsZpLocal p R ↔ ∀ m : ℕ, p.Coprime m → IsUnit (m : R) := by
  rw [isZpLocal_iff_A p hp]
  simp only [Nat.Prime.coprime_iff_not_dvd hp]

theorem span_ne_top_iff (p : ℕ) : Ideal.span {(p : R)} ≠ ⊤ ↔ ¬ IsUnit (p : R) := by
  rw [Ne, Ideal.span_singleton_eq_top]

/-- Our three ring hypotheses ↔ A's `IsPTorsionFreeZpAlgebra` ∧ `span {p} ≠ ⊤`. -/
theorem ringHyps_iff_A (p : ℕ) (hp : p.Prime) :
    (P2.IsZpLocal p R ∧ (∀ x : R, (p : R) * x = 0 → x = 0) ∧ ¬ IsUnit (p : R)) ↔
      (P2FidelityA.IsPTorsionFreeZpAlgebra p R ∧ Ideal.span {(p : R)} ≠ ⊤) := by
  rw [isZpLocal_iff_A p hp, span_ne_top_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Our three ring hypotheses ↔ B's `PTorsionFreeZpAlg`. -/
theorem ringHyps_iff_B (p : ℕ) (hp : p.Prime) :
    (P2.IsZpLocal p R ∧ (∀ x : R, (p : R) * x = 0 → x = 0) ∧ ¬ IsUnit (p : R)) ↔
      P2FidelityB.PTorsionFreeZpAlg p R := by
  rw [isZpLocal_iff_B p hp]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-! ## The `[p]`-series -/

theorem B_mulSeries_eq (F : FormalGroup R) (n : ℕ) :
    P2FidelityB.mulSeries F n = P2.mulSeries F n := rfl

theorem P2_mulSeries_eq_nsmulSeries (F : FormalGroup R) (n : ℕ) :
    P2.mulSeries F n = F.nsmulSeries n := rfl

theorem constantCoeff_A_mulSeries (F : FormalGroup R) (n : ℕ) :
    constantCoeff (P2FidelityA.mulSeries F n) = 0 := by
  induction n with
  | zero => simp [P2FidelityA.mulSeries]
  | succ n ih =>
    have ha : ∀ s, constantCoeff ((![PowerSeries.X, P2FidelityA.mulSeries F n] :
        Fin 2 → PowerSeries R) s) = 0 := fun s => by
      fin_cases s
      · exact PowerSeries.constantCoeff_X
      · exact ih
    rw [P2FidelityA.mulSeries]
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) ha F.zero_constantCoeff

/-- For commutative `F`, A's `[n]_F` (`[n+1] = F(t,[n])`) equals ours (`[n+1] = F([n],t)`). -/
theorem A_mulSeries_eq (F : FormalGroup R) [F.IsComm] (n : ℕ) :
    P2FidelityA.mulSeries F n = P2.mulSeries F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P2FidelityA.mulSeries, ih, P2_mulSeries_eq_nsmulSeries, P2_mulSeries_eq_nsmulSeries,
      F.nsmulSeries_succ]
    exact F.comm' PowerSeries.HasSubst.X'
      (PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries n))

/-! ## (H₂) -/

theorem Hh_iff_coeff (p : ℕ) (M : PowerSeries R) :
    (∃ a b : PowerSeries R, M = C (p : R) * a + X ^ (p ^ 2) * b) ↔
      ∀ m < p ^ 2, (p : R) ∣ coeff m M := by
  constructor
  · rintro ⟨a, b, rfl⟩ m hm
    rw [map_add, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), add_zero]
    exact dvd_mul_right _ _
  · intro h
    classical
    refine ⟨PowerSeries.mk fun m => if hm : m < p ^ 2 then (h m hm).choose else 0,
      PowerSeries.mk fun m => coeff (m + p ^ 2) M, ?_⟩
    ext m
    rw [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
    by_cases hm : m < p ^ 2
    · rw [dif_pos hm, if_neg (by omega), add_zero]
      exact (h m hm).choose_spec
    · rw [dif_neg hm, if_pos (by omega), mul_zero, zero_add, coeff_mk, Nat.sub_add_cancel (by omega)]

/-- A's (H₂) ↔ our (H₂), for commutative `F`. -/
theorem Hh_iff_H2 (p : ℕ) (F : FormalGroup R) [F.IsComm] :
    P2FidelityA.Hh p 2 F ↔ P2.H2 p F := by
  rw [P2FidelityA.Hh, A_mulSeries_eq, Hh_iff_coeff]
  rfl

/-- B's (H₂) is ours, definitionally (no commutativity needed). -/
theorem B_H2_iff (p : ℕ) (F : FormalGroup R) : P2FidelityB.H2 p F ↔ P2.H2 p F := Iff.rfl

/-! ## The unit condition -/

theorem isUnit_quot_iff (p : ℕ) (u : R) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(p : R)}) u) ↔ P2.UnitModP p u := by
  rw [isUnit_iff_exists_inv, P2.UnitModP]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨b, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hb
    exact hb
  · rintro ⟨b, hb⟩
    refine ⟨Ideal.Quotient.mk _ b, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hb

/-- A's unit condition ↔ ours, for commutative `F`. -/
theorem coeffUnitModP_iff (p : ℕ) (F : FormalGroup R) [F.IsComm] :
    P2FidelityA.CoeffUnitModP p 2 F ↔ P2.AqUnitModP p F := by
  rw [P2FidelityA.CoeffUnitModP, A_mulSeries_eq, isUnit_quot_iff]
  rfl

/-- B's unit condition ↔ ours (no commutativity needed). -/
theorem exactHeight2_iff (p : ℕ) (F : FormalGroup R) :
    P2FidelityB.ExactHeight2 p F ↔ P2.AqUnitModP p F := by
  rw [P2FidelityB.ExactHeight2, B_mulSeries_eq, isUnit_quot_iff]
  rfl

end FidelityBridge
