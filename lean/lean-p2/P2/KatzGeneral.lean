import P2.Translation
import P2.Lemma22
import P2.HondaReduction

/-!
# Lemma 2.1′ for any commutative law whose invariant differential has the height-two shape

Let `F` be a commutative formal group law over `R`, `P = F.invariantDifferential = ℓ'_F`,
`D = F.invariantDerivation = P⁻¹ d/dt`, `q = p²`, and `Δⱼ = translationOp F j`.  Assume the
**shape hypothesis**

  `P = 1 + p c t^{q-1} + O(t^q)`, i.e. `P_a = 0` for `0 < a < q - 1` and `P_{q-1} = p c`.

Then the translation recurrence gives, over `R` and without any division:

* `n! Δₙ = Dⁿ` for `n < q`;
* `q! Δ_q = D^q + (q-1)! p c D`, i.e. `D^q = p^p (-w c) D + p^{p+1} w Δ_q`, `w = q!/p^{p+1}`
  (Lemma 2.1′ of the paper, with `u₀ = -w c`).

If moreover `P ∈ 1 + pR⟦t⟧` and `c` is a unit mod `p`, the abstract operator theorem applies:
`P2.exactMin_of_shape` (exact minimum `A(n)`, attained at `t^{r(n)}`, unit law with `(-c)^{j(n)}`).
Honda's `G₂` is the case `c = 1` (`P2/HondaKatz.lean`); Theorem 2 of the paper is the case of the
"good coordinate" `z` (`P2/Theorem2.lean`, `P2.theorem2`).
-/

open PowerSeries

noncomputable section

namespace P2

variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]

/-- The coefficient `F_X(0, t)` of TauCeti's invariant derivation `D = F_X(0,t) d/dt`. -/
def invCoeff (F : FormalGroup R) : PowerSeries R :=
  MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X] (MvPowerSeries.pderiv 0 F.toPowerSeries)

omit [F.IsComm] in
lemma invariantDerivation_eq_Dop (g : PowerSeries R) :
    F.invariantDerivation g = Dop (invCoeff F) g :=
  F.invariantDerivation_apply g

omit [F.IsComm] in
lemma invariantDifferential_mul_invCoeff : F.invariantDifferential * invCoeff F = 1 :=
  F.invariantDifferential_mul_subst_pderiv

omit [F.IsComm] in
lemma constantCoeff_invCoeff : constantCoeff (invCoeff F) = 1 := by
  have h := congrArg constantCoeff (invariantDifferential_mul_invCoeff F)
  rwa [map_mul, FormalGroup.constantCoeff_invariantDifferential, one_mul, map_one] at h

omit hp [F.IsComm] in
/-- `P ∈ 1 + pR⟦t⟧ → v = P⁻¹ ∈ 1 + pR⟦t⟧`. -/
lemma pdiv_invCoeff_sub_one (hP : PDiv p 1 (F.invariantDifferential - 1)) :
    PDiv p 1 (invCoeff F - 1) := by
  obtain ⟨β, hβ⟩ := hP.exists_smul
  have hinv := invariantDifferential_mul_invCoeff F
  have : invCoeff F - 1 = ((p : R) ^ 1) • (-(invCoeff F * β)) := by
    rw [smul_neg, ← mul_smul_comm, ← hβ]; linear_combination hinv
  rw [this]; exact PDiv.of_smul _ _ _

/-- The height-two shape of the invariant differential: `P = 1 + p c t^{q-1} + O(t^q)`. -/
def HasShape (p : ℕ) (F : FormalGroup R) (c : R) : Prop :=
  (∀ a, a ≠ 0 → a < p ^ 2 - 1 → coeff a F.invariantDifferential = 0) ∧
    coeff (p ^ 2 - 1) F.invariantDifferential = p * c

local notation "Δ" => translationOp F
local notation "D" => Dop (invCoeff F)

variable {p F} {c : R}

omit hp [F.IsComm] in
lemma sum_low_of_shape (hs : HasShape p F c) (j : ℕ) (hj : j < p ^ 2 - 1)
    (G : ℕ → PowerSeries R) :
    ∑ a ∈ Finset.range (j + 1), coeff a F.invariantDifferential • G a = G 0 := by
  rw [Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff_apply, FormalGroup.constantCoeff_invariantDifferential,
      one_smul]
  · intro a ha ha0
    rw [hs.1 a ha0 (by have := Finset.mem_range.mp ha; omega), zero_smul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h

omit hp in
lemma rec_low_of_shape (hs : HasShape p F c) (j : ℕ) (hj : j + 1 < p ^ 2) (g : PowerSeries R) :
    ((j : R) + 1) • Δ (j + 1) g = Δ j (D g) := by
  rw [translationOp_succ, sum_low_of_shape hs j (by omega)
    (fun a => translationOp F (j - a) (F.invariantDerivation g)),
    Nat.sub_zero, invariantDerivation_eq_Dop]

lemma rec_top_of_shape (hs : HasShape p F c) (g : PowerSeries R) :
    ((p ^ 2 : ℕ) : R) • Δ (p ^ 2) g = Δ (p ^ 2 - 1) (D g) + ((p : R) * c) • D g := by
  have hq : 2 ≤ p ^ 2 := le_trans hp.out.two_le (Nat.le_self_pow (by norm_num) p)
  obtain ⟨j, hj⟩ : ∃ j, p ^ 2 = j + 2 := ⟨p ^ 2 - 2, by omega⟩
  have h := translationOp_succ F (j + 1) g
  rw [Finset.sum_range_succ, sum_low_of_shape hs j (by omega)
    (fun a => translationOp F (j + 1 - a) (F.invariantDerivation g))] at h
  rw [hj, show j + 2 - 1 = j + 1 by omega, show ((j + 2 : ℕ) : R) = ((j + 1 : ℕ) : R) + 1 by
    push_cast; ring, h, Nat.sub_zero, Nat.sub_self, translationOp_zero,
    invariantDerivation_eq_Dop, show j + 1 = p ^ 2 - 1 by omega, hs.2]

omit hp in
/-- **Lemma 2.1′, low range**: `n! Δₙ = Dⁿ` for `n < q`. -/
theorem factorial_smul_of_shape (hs : HasShape p F c) (n : ℕ) (hn : n < p ^ 2)
    (g : PowerSeries R) : (n.factorial : R) • Δ n g = (D ^ n) g := by
  induction n generalizing g with
  | zero => simp [translationOp_zero]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul, Nat.cast_add, Nat.cast_one,
      rec_low_of_shape hs n hn, ih (by omega), pow_succ, mul_apply_eq_comp]

/-- **Lemma 2.1′, top**: `q! Δ_q = D^q + (q-1)! p c D`. -/
theorem factorial_smul_top_of_shape (hs : HasShape p F c) (g : PowerSeries R) :
    ((p ^ 2).factorial : R) • Δ (p ^ 2) g =
      (D ^ (p ^ 2)) g + ((((p ^ 2 - 1).factorial * p : ℕ) : R) * c) • D g := by
  have hq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.out.one_lt
  have hfac : (p ^ 2).factorial = (p ^ 2 - 1).factorial * p ^ 2 := by
    conv_lhs => rw [show p ^ 2 = (p ^ 2 - 1) + 1 by omega]
    rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega), mul_comm]
  rw [hfac, Nat.cast_mul, mul_smul, rec_top_of_shape hs, smul_add,
    factorial_smul_of_shape hs _ (by omega), ← mul_apply_eq_comp, ← pow_succ,
    Nat.sub_add_cancel (by omega), Nat.cast_mul, smul_smul, mul_assoc]

/-- **Lemma 2.1′**: `D^q = (p^p · (-w c)) D + (p^{p+1} w) Δ_q`, `w = (p²)!/p^{p+1}`. -/
theorem identity_of_shape (hs : HasShape p F c) (g : PowerSeries R) :
    (D ^ (p ^ 2)) g = ((p : R) ^ p * (-((wConst p : R) * c))) • D g +
      ((p : R) ^ (p + 1) * (wConst p : R)) • Δ (p ^ 2) g := by
  have h := factorial_smul_top_of_shape hs g
  rw [factorial_sq_eq p hp.out.one_lt.le, factorial_sq_pred_mul p hp.out.one_lt.le] at h
  push_cast at h
  rw [h]
  module

/-! ### Units and cancellation -/

omit hp in
lemma isUnit_natCast_of_coprime (hloc : IsZpLocal p R) {n : ℕ} (hn : n.Coprime p)
    (hp1 : p ≠ 1) : IsUnit (n : R) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (Nat.coprime_zero_left p |>.mp hn) hp1
  | one => simp
  | prime ℓ hℓ =>
    refine hloc ℓ hℓ fun h => ?_
    subst h
    exact hp1 (Nat.coprime_self ℓ |>.mp hn)
  | mul a b ha hb =>
    rw [Nat.coprime_mul_iff_left] at hn
    rw [Nat.cast_mul]
    exact (ha hn.1).mul (hb hn.2)

lemma smul_cancel_factorial (hloc : IsZpLocal p R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    {f g : PowerSeries R} (h : ((p ^ 2).factorial : R) • f = ((p ^ 2).factorial : R) • g) :
    f = g := by
  have hw : IsUnit (wConst p : R) :=
    isUnit_natCast_of_coprime hloc (wConst_coprime p) hp.out.ne_one
  rw [factorial_sq_eq p hp.out.one_lt.le, Nat.cast_mul, Nat.cast_pow] at h
  ext m
  have hm := congrArg (coeff m) h
  simp only [coeff_smul, smul_eq_mul, mul_assoc] at hm
  exact hw.mul_left_cancel (pow_mul_cancel htf _ hm)

/-- `Δ_q` commutes with `D`. -/
theorem commute_of_shape (hs : HasShape p F c) (hloc : IsZpLocal p R)
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0) : Commute D (Δ (p ^ 2)) := by
  refine LinearMap.ext fun g => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  apply smul_cancel_factorial hloc htf
  rw [← map_smul, factorial_smul_top_of_shape hs, factorial_smul_top_of_shape hs, map_add,
    map_smul, ← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]

/-! ### Exact minimum -/

/-- **Exact minimum for laws of height-two shape.**  If `P = ℓ'_F ∈ 1 + pR⟦t⟧` has the shape
`1 + p c t^{q-1} + O(t^q)` with `c` a unit mod `p`, then for `D = F.invariantDerivation` and every
`n ≥ 1`: `p^{A(n)} ∣ (Dⁿ f)(0)` for all `f`, `p^{A(n)+1} ∤ (Dⁿ t^{r(n)})(0)`, and
`(Dⁿ t^{r(n)})(0) = p^{A(n)} U` with `U ≡ (-c)^{j(n)} r(n)!/p^{⌊r(n)/p⌋} (mod p)`. -/
theorem exactMin_of_shape (hloc : IsZpLocal p R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hpR : ¬ IsUnit (p : R)) (hs : HasShape p F c) (hc : UnitModP p c)
    (hP : PDiv p 1 (F.invariantDifferential - 1)) :
    let DF : PowerSeries R → PowerSeries R := ⇑F.invariantDerivation
    ∀ n ≥ 1, (∀ f : PowerSeries R, (p : R) ^ A p n ∣ constantCoeff (DF^[n] f)) ∧
      ¬ (p : R) ^ (A p n + 1) ∣ constantCoeff (DF^[n] (X ^ rWit p n)) ∧
      ∃ U : R, constantCoeff (DF^[n] (X ^ rWit p n)) = (p : R) ^ A p n * U ∧
        (p : R) ∣ U - (-c) ^ jIdx p n * (unitConst p (rWit p n) : R) := by
  intro DF n hn
  have hw := natCast_dvd_wConst_sub_one p (R := R)
  have hu₀ : UnitModP p (-((wConst p : R) * c)) := by
    obtain ⟨z, hz⟩ := hw
    have h1 : UnitModP p (-(wConst p : R)) := ⟨-1, z, by linear_combination hz⟩
    have := h1.mul hc
    simpa [neg_mul] using this
  have hiter : ∀ f, DF^[n] f = (Dop (invCoeff F) ^ n) f := fun f => by
    rw [pow_apply_eq_iterate]
    rfl
  have hq : p ^ 2 ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hbase : ∀ n < p ^ 2, ∀ f, ∃ g, (Dop (invCoeff F) ^ n) f = (n.factorial : R) • g :=
    fun n hn f => ⟨Δ n f, (factorial_smul_of_shape hs n hn f).symm⟩
  obtain ⟨hlow, hnot⟩ := operator_theorem p hp.out htf hpR (invCoeff F) (constantCoeff_invCoeff F)
    (pdiv_invCoeff_sub_one p F hP) (Δ (p ^ 2)) (commute_of_shape hs hloc htf)
    (translationOp_apply_one _ hq) _ (wConst p) hu₀ hbase (identity_of_shape hs) n hn
  obtain ⟨U, hU, -, hUc⟩ := attainment p hp.out (invCoeff F) (constantCoeff_invCoeff F)
    (pdiv_invCoeff_sub_one p F hP) (Δ (p ^ 2)) (commute_of_shape hs hloc htf)
    (translationOp_apply_one _ hq) _ (wConst p) hu₀ hbase (identity_of_shape hs) n hn
  refine ⟨fun f => by rw [hiter]; exact hlow f, by rw [hiter]; exact hnot,
    U, by rw [hiter]; exact hU, ?_⟩
  have h1 : (p : R) ∣ (-((wConst p : R) * c)) ^ jIdx p n - (-c) ^ jIdx p n :=
    (show (p : R) ∣ -((wConst p : R) * c) - -c from by
      obtain ⟨z, hz⟩ := hw; exact ⟨-(z * c), by linear_combination (-c) * hz⟩).trans
      (sub_dvd_pow_sub_pow _ _ _)
  have := dvd_add hUc (dvd_mul_of_dvd_left h1 (unitConst p (rWit p n) : R))
  convert this using 1; ring

end P2
