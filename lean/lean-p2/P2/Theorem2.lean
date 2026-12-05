import P2.CoordChange
import P2.KatzGeneral
import P2.Theorem1
import TauCeti.RingTheory.FormalGroup.Honda

/-!
# Theorem 2: laws with a good coordinate

Let `F` be a commutative formal group law over a `p`-torsion-free `ℤ_(p)`-algebra `R` with
`pR ≠ R`, `P = ℓ_F' = F.invariantDifferential`, `q = p²`, and assume (H2), `ā_q ∈ (R/p)^×` and
(L2) `P ∈ 1 + pR⟦t⟧`.  Write `P = 1 + p B`.

* `P2.exists_isGoodCoord`: the good coordinate `z = t + Σ_{2≤m<q} ℓ_m t^m` (`z(0) = 0`,
  `z' = P mod t^{q-1}`) lies in `R⟦t⟧`.  Integrality uses only (L2): for `m < q`, either `m` is a
  unit or `m = p k` with `k` a unit, and `P_{m-1} ∈ pR`.
* `P2.hasShape_smul_goodCoord`: in the coordinate `z` (TauCeti's law `φ_z • F`), the invariant
  differential is `1 + p c z^{q-1} + O(z^q)` with `c = B_{q-1}`, and lies in `1 + pR⟦z⟧`.
* `P2.dvd_coeff_sub_aq`: `c ≡ a_q (mod p)`.  Proved over `R` from TauCeti's
  `P([p](t)) · [p]'(t) = p P(t)` and (H2), by comparing `t^{q-1}`-coefficients modulo `p³`
  (this replaces the paper's computation with the logarithm over `K`).
* `P2.theorem2 : Theorem2Spec p`, via `P2.exactMin_of_shape` in the coordinate `z` and
  coordinate invariance (`P2/CoordChange.lean`).
-/

open PowerSeries TauCeti

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-! ### `ℓ_F' = P` -/

theorem logDeriv_eq_invariantDifferential (F : FormalGroup R) [F.IsComm] :
    logDeriv F = F.invariantDifferential := by
  have h1 : F.invariantDifferential * invV F = 1 := by
    rw [invV_eq_of_isComm]; exact F.invariantDifferential_mul_subst_pderiv
  have hc : constantCoeff (invV F) = ((1 : Rˣ) : R) := by
    have := congrArg constantCoeff h1
    rwa [map_mul, FormalGroup.constantCoeff_invariantDifferential, one_mul, map_one] at this
  have h2 : logDeriv F * invV F = 1 := invOfUnit_mul _ _ hc
  exact left_inv_eq_right_inv h2 (by rw [mul_comm]; exact h1)

/-! ### The good coordinate is integral -/

section Coord

variable (p : ℕ) [hp : Fact p.Prime]

omit [Fact p.Prime] in
lemma exists_eq_succ_mul (hloc : IsZpLocal p R) (hp' : p.Prime) (P : PowerSeries R)
    (hL : ∀ m, m ≠ 0 → (p : R) ∣ coeff m P) (m : ℕ) (hm : m + 1 < p ^ 2) :
    ∃ y : R, coeff m P = ((m + 1 : ℕ) : R) * y := by
  by_cases hcop : (m + 1).Coprime p
  · have hu := isUnit_natCast_of_coprime hloc hcop hp'.ne_one
    exact ⟨↑hu.unit⁻¹ * coeff m P, by rw [← mul_assoc, hu.mul_val_inv, one_mul]⟩
  · have hdvd : p ∣ m + 1 := by
      by_contra h
      exact hcop ((Nat.Prime.coprime_iff_not_dvd hp').2 h).symm
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hk
      · exact h
    have hkp : k < p := by
      by_contra h
      have : p * p ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [sq] at hm; omega
    have hkc : k.Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd hp').2 (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
    have hu := isUnit_natCast_of_coprime hloc hkc hp'.ne_one
    have hm0 : m ≠ 0 := by
      intro h; subst h
      have := hp'.two_le
      have : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
      omega
    obtain ⟨b, hb⟩ := hL m hm0
    refine ⟨↑hu.unit⁻¹ * b, ?_⟩
    rw [hk, hb, Nat.cast_mul]
    calc (p : R) * b = (p : R) * ((k : R) * ↑hu.unit⁻¹) * b := by rw [hu.mul_val_inv, mul_one]
      _ = _ := by ring

omit [Fact p.Prime] in
/-- **The good coordinate exists in `R⟦t⟧`** (paper §5, "z is an integral coordinate"). -/
theorem exists_isGoodCoord (hp' : p.Prime) (hloc : IsZpLocal p R) (F : FormalGroup R)
    (hL2 : L2 p F) : ∃ z, IsGoodCoord p F z := by
  classical
  choose! y hy using exists_eq_succ_mul p hloc hp' (logDeriv F) hL2
  refine ⟨X * mk fun m => if m + 1 < p ^ 2 then y m else 0, by simp, ?_⟩
  ext m
  rw [coeff_derivative, coeff_succ_X_mul, coeff_mk, Polynomial.coeff_coe, coeff_trunc]
  by_cases h : m + 1 < p ^ 2
  · rw [ite_eq_left h, ite_eq_left (by omega), hy m h]
    push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (by omega), zero_mul]

end Coord

/-- A good coordinate is strict: `z = t + O(t²)`. -/
lemma coeff_one_of_isGoodCoord {p : ℕ} (hp : 2 ≤ p) {F : FormalGroup R} [F.IsComm]
    {z : PowerSeries R} (hz : IsGoodCoord p F z) : coeff 1 z = 1 := by
  have h := congrArg (coeff 0) hz.2
  have hq : 0 < p ^ 2 - 1 := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  rw [coeff_derivative, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hq, coeff_zero_eq_constantCoeff_apply,
    logDeriv_eq_invariantDifferential, FormalGroup.constantCoeff_invariantDifferential] at h
  simpa using h

/-- The good coordinate as a TauCeti `FormalCoordinate`. -/
def goodCoord {p : ℕ} (hp : 2 ≤ p) {F : FormalGroup R} [F.IsComm] {z : PowerSeries R}
    (hz : IsGoodCoord p F z) : FormalCoordinate R where
  toPowerSeries := z
  constantCoeff_toPowerSeries := hz.1
  isUnit_coeff_one := by rw [coeff_one_of_isGoodCoord hp hz]; exact isUnit_one

/-! ### The shape of `ℓ'` in the good coordinate -/

lemma coeff_one_inv_of_strict (φ : FormalCoordinate R) (hφ : coeff 1 φ.toPowerSeries = 1) :
    coeff 1 φ⁻¹.toPowerSeries = 1 := by
  have h1 : FormalCoordinate.linearCoeff φ = 1 :=
    Units.ext (by rw [FormalCoordinate.val_linearCoeff, hφ, Units.val_one])
  have := congrArg Units.val (map_inv FormalCoordinate.linearCoeff φ)
  rw [h1, inv_one, Units.val_one, FormalCoordinate.val_linearCoeff] at this
  exact this

/-- In the good coordinate, `P^{(z)} = 1 + X^{q-1} · (p · E)` with `E(0) = B_{q-1}`. -/
theorem invariantDifferential_smul_goodCoord {p : ℕ} (hp : 2 ≤ p) (F : FormalGroup R) [F.IsComm]
    {z : PowerSeries R} (hz : IsGoodCoord p F z) (B : PowerSeries R)
    (hB : F.invariantDifferential - 1 = (p : R) • B) :
    ∃ E : PowerSeries R, (goodCoord hp hz • F).invariantDifferential =
      1 + X ^ (p ^ 2 - 1) * ((p : R) • E) ∧ constantCoeff E = coeff (p ^ 2 - 1) B := by
  set φ := goodCoord hp hz
  set k := p ^ 2 - 1
  have hk : 1 ≤ k := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  set P := F.invariantDifferential
  set T : PowerSeries R := (trunc k P : PowerSeries R)
  set S : PowerSeries R := mk fun i => coeff (i + k) B
  have hdec : P = T + X ^ k * ((p : R) • S) := by
    ext n
    rw [map_add, coeff_X_pow_mul', Polynomial.coeff_coe, coeff_trunc]
    by_cases hn : n < k
    · rw [ite_eq_left hn, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hn, ite_eq_left (by omega), zero_add, coeff_smul, coeff_mk, Nat.sub_add_cancel
        (by omega), smul_eq_mul]
      have := congrArg (coeff n) hB
      rwa [map_sub, coeff_one, ite_eq_right (by omega), coeff_smul, smul_eq_mul, sub_zero] at this
  have hφ1 : coeff 1 φ.toPowerSeries = 1 := coeff_one_of_isGoodCoord hp hz
  have hder : derivative φ.toPowerSeries = T := by
    have := hz.2; rw [logDeriv_eq_invariantDifferential] at this; exact this
  have hP := subst_invariantDifferential_smul_mul_derivative φ F
  rw [hφ1, one_smul, hder] at hP
  have hTc : constantCoeff T = ((1 : Rˣ) : R) := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc, ite_eq_left (by omega),
      coeff_zero_eq_constantCoeff_apply, FormalGroup.constantCoeff_invariantDifferential,
      Units.val_one]
  set Ti := invOfUnit T 1
  have hT : T * Ti = 1 := mul_invOfUnit _ _ hTc
  set a := subst φ.toPowerSeries (φ • F).invariantDifferential
  have ha : a = 1 + X ^ k * ((p : R) • (S * Ti)) := by
    change a * T = P at hP
    simp only [smul_eq_C_mul] at hdec ⊢
    linear_combination Ti * hP + Ti * hdec - (a - 1) * hT
  -- transport back along `φ⁻¹`
  set ψ := φ⁻¹
  have hback : (φ • F).invariantDifferential = ψ.substAlgEquiv (φ.substAlgEquiv
      (φ • F).invariantDifferential) := by
    rw [FormalCoordinate.substAlgEquiv_apply, FormalCoordinate.substAlgEquiv_apply,
      FormalCoordinate.subst_subst, mul_inv_cancel, FormalCoordinate.toPowerSeries_one, X_subst]
  rw [FormalCoordinate.substAlgEquiv_apply φ] at hback
  change _ = ψ.substAlgEquiv a at hback
  rw [ha, map_add, map_one, map_mul, map_pow, FormalCoordinate.substAlgEquiv_X,
    map_smul, ψ.toPowerSeries_eq_X_mul] at hback
  set Y : PowerSeries R := mk fun n => coeff (n + 1) ψ.toPowerSeries
  have hY : constantCoeff Y = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    exact coeff_one_inv_of_strict φ hφ1
  refine ⟨Y ^ k * ψ.substAlgEquiv (S * Ti), ?_, ?_⟩
  · rw [hback, mul_pow, mul_assoc, mul_smul_comm]
  · rw [map_mul, map_pow, hY, one_pow, one_mul, FormalCoordinate.constantCoeff_substAlgEquiv,
      map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add,
      constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one]

/-- **Lemma 2.1′ hypotheses in the good coordinate**: `φ_z • F` has the height-two shape with
`c = B_{q-1}`, and its invariant differential lies in `1 + pR⟦z⟧`. -/
theorem hasShape_smul_goodCoord {p : ℕ} (hp : 2 ≤ p) (F : FormalGroup R) [F.IsComm]
    {z : PowerSeries R} (hz : IsGoodCoord p F z) (B : PowerSeries R)
    (hB : F.invariantDifferential - 1 = (p : R) • B) :
    HasShape p (goodCoord hp hz • F) (coeff (p ^ 2 - 1) B) ∧
      PDiv p 1 ((goodCoord hp hz • F).invariantDifferential - 1) := by
  obtain ⟨E, hE, hE0⟩ := invariantDifferential_smul_goodCoord hp F hz B hB
  have hk : 1 ≤ p ^ 2 - 1 := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  refine ⟨⟨fun a ha0 ha => ?_, ?_⟩, ?_⟩
  · rw [hE, map_add, coeff_one, ite_eq_right ha0, coeff_X_pow_mul', ite_eq_right (by omega),
      add_zero]
  · rw [hE, map_add, coeff_one, ite_eq_right (by omega), coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, zero_add, coeff_smul, coeff_zero_eq_constantCoeff_apply, hE0, smul_eq_mul]
  · rw [hE, add_sub_cancel_left, mul_smul_comm, ← pow_one (p : R)]
    exact PDiv.of_smul _ _ _

/-! ### `c ≡ a_q (mod p)` -/

lemma coeff_C_pow_mul (a : R) (k m : ℕ) (g : PowerSeries R) :
    coeff m (C a ^ k * g) = a ^ k * coeff m g := by
  rw [← map_pow, coeff_C_mul]

/-- **`pb ≡ a_q`** (paper §5), in the form `B_{q-1} ≡ a_q (mod p)` where `ℓ' = 1 + pB`: from
`P([p]) · [p]' = p P` (TauCeti) and (H2), comparing `t^{q-1}`-coefficients. -/
theorem dvd_coeff_sub_aq {p : ℕ} (hp : p.Prime) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (F : FormalGroup R) [F.IsComm] (hH2 : H2 p F) (B : PowerSeries R)
    (hB : F.invariantDifferential - 1 = (p : R) • B) :
    (p : R) ∣ coeff (p ^ 2 - 1) B - coeff (p ^ 2) (mulSeries F p) := by
  have hq : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
  set q := p ^ 2 with hqdef
  set f := F.nsmulSeries p
  have hmf : mulSeries F p = f := rfl
  rw [hmf]
  have hH2' : ∀ m < q, (p : R) ∣ coeff m f := hH2
  rw [smul_eq_C_mul] at hB
  set P := F.invariantDifferential
  have hB0 : constantCoeff B = 0 := htf _ (by
    have := congrArg constantCoeff hB
    rwa [map_sub, FormalGroup.constantCoeff_invariantDifferential, map_one, sub_self, map_mul,
      constantCoeff_C, eq_comm] at this)
  set B₁ : PowerSeries R := mk fun n => coeff (n + 1) B
  have hB1 : B = X * B₁ := by
    conv_lhs => rw [eq_X_mul_shift_add_const B]
    rw [hB0, map_zero, add_zero]
  have hPeq : P = 1 + C (p : R) * (X * B₁) := by rw [← hB1]; linear_combination hB
  choose a ha using hH2'
  set A : PowerSeries R := mk fun m => if h : m < q then a m h else 0
  set H : PowerSeries R := mk fun i => coeff (i + q) f
  have hfd : f = C (p : R) * A + X ^ q * H := by
    ext n
    rw [map_add, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_mk]
    by_cases h : n < q
    · rw [dite_eq_left h, ite_eq_right (by omega), add_zero, ha n h]
    · rw [dite_eq_right h, ite_eq_left (by omega), mul_zero, zero_add, Nat.sub_add_cancel
        (by omega)]
  have hsub : HasSubst f := HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries p)
  set M := subst f B₁
  have hPf : subst f P = 1 + C (p : R) * (f * M) := by
    rw [hPeq, ← coe_substAlgHom hsub, map_add, map_one, map_mul, map_mul, coe_substAlgHom hsub,
      subst_X hsub, ← coe_substAlgHom hsub]
    congr 2
    all_goals first
      | rw [map_natCast (C (R := R)) p, map_natCast]
      | rw [coe_substAlgHom hsub]
  have hderf : derivative f = C (p : R) * derivative A + C ((p : R) ^ 2) * X ^ (q - 1) * H +
      X ^ q * derivative H := by
    conv_lhs => rw [hfd]
    rw [map_add, Derivation.leibniz, Derivation.leibniz, derivative_C, derivative_X_pow,
      smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, hqdef]
    push_cast
    ring
  have key := F.subst_nsmulSeries_invariantDifferential_mul_derivative p
  change subst f P * derivative f = (p : PowerSeries R) * P at key
  rw [hPf, hderf, ← map_natCast (C (R := R))] at key
  rw [hfd] at key
  have hexp : X ^ (q - 1) * (C ((p : R) ^ 2) * H) + C (p : R) * derivative A +
      C (p : R) ^ 3 * (A * M * derivative A) +
      C (p : R) ^ 2 * (C ((p : R) ^ 2) * (X ^ (q - 1) * (A * M * H))) +
      X ^ q * (derivative H + C (p : R) ^ 2 * (A * M * derivative H) +
        C (p : R) * (H * M * (C (p : R) * derivative A + C ((p : R) ^ 2) * X ^ (q - 1) * H +
          X ^ q * derivative H))) = C (p : R) * P := by
    rw [← key]; ring
  have hc := congrArg (coeff (q - 1)) hexp
  simp only [map_add, coeff_C_mul, coeff_C_pow_mul, coeff_X_pow_mul', le_rfl, ite_true,
    Nat.sub_self, show ¬ q ≤ q - 1 by omega, ite_false, add_zero] at hc
  rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ q), show coeff q A = 0 by simp [A],
    zero_mul, mul_zero, add_zero, show coeff 0 H = coeff q f by simp [H]] at hc
  rw [hPeq, map_add, coeff_one, ite_eq_right (by omega), zero_add, coeff_C_mul, ← hB1] at hc
  -- `hc : p² H₀ + p³ x + p² (p² y) = p (p B_{q-1})`, `H₀ = a_q`
  set x := coeff (q - 1) (A * M * derivative A)
  set y := coeff 0 (A * M * H)
  refine ⟨x + p * y, ?_⟩
  rw [← sub_eq_zero]
  apply htf; apply htf
  linear_combination -hc

/-! ### Uniqueness of the good coordinate -/

/-- In a `p`-torsion-free `ℤ_(p)`-algebra every positive integer is a non-zero-divisor. -/
lemma natCast_mul_cancel {p : ℕ} (hp : p.Prime) (hloc : IsZpLocal p R)
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0) {n : ℕ} (hn : n ≠ 0) {x : R}
    (h : (n : R) * x = 0) : x = 0 := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hunit := isUnit_natCast_of_coprime hloc ((Nat.Prime.coprime_iff_not_dvd hp).2 hu).symm
    hp.ne_one
  push_cast at h
  have h' : (p : R) ^ k * ((u : R) * x) = (p : R) ^ k * 0 := by rw [mul_zero, ← h]; ring
  exact (hunit.mul_right_eq_zero).1 (pow_mul_cancel htf k h')

/-- The good coordinate is unique (so `IsGoodCoord` pins down the paper's `z`). -/
theorem isGoodCoord_unique {p : ℕ} (hp : p.Prime) (hloc : IsZpLocal p R)
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0) {F : FormalGroup R} {z₁ z₂ : PowerSeries R}
    (h₁ : IsGoodCoord p F z₁) (h₂ : IsGoodCoord p F z₂) : z₁ = z₂ := by
  ext m
  rcases m with _ | m
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h₁.1, h₂.1]
  · have h := congrArg (coeff m) (h₁.2.trans h₂.2.symm)
    rw [coeff_derivative, coeff_derivative] at h
    rw [← sub_eq_zero]
    refine natCast_mul_cancel hp hloc htf (n := m + 1) (by omega) ?_
    push_cast
    linear_combination h

/-! ### Theorem 2 -/

/-- **Theorem 2** (paper v3.1 §5): for a commutative law with (H2), `ā_q ∈ (R/p)^×` and (L2) over
a `p`-torsion-free `ℤ_(p)`-algebra with `pR ≠ R`, the good coordinate `z` is integral, the exact
minimum of `ord_p (Dⁿ f)(0)` is `A(n)`, attained at `z^{r(n)}`, with
`U ≡ (-a_q)^{j(n)} r(n)!/p^{⌊r(n)/p⌋} (mod p)`. -/
theorem theorem2 (p : ℕ) : Theorem2Spec p := by
  intro hp R _ hloc htf hpR F _ hH2 haq hL2
  have := Fact.mk hp
  have hp2 := hp.two_le
  obtain ⟨z, hz⟩ := exists_isGoodCoord p hp hloc F hL2
  have hPd : PDiv p 1 (F.invariantDifferential - 1) := by
    intro m
    rw [pow_one, map_sub, coeff_one]
    by_cases hm : m = 0
    · subst hm
      rw [ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply,
        FormalGroup.constantCoeff_invariantDifferential, sub_self]
      exact dvd_zero _
    · rw [ite_eq_right hm, sub_zero, ← logDeriv_eq_invariantDifferential]
      exact hL2 m hm
  obtain ⟨B, hB⟩ := hPd.exists_smul
  rw [pow_one] at hB
  set φ := goodCoord hp2 hz
  obtain ⟨hs, hPG⟩ := hasShape_smul_goodCoord hp2 F hz B hB
  have hca := dvd_coeff_sub_aq hp htf F hH2 B hB
  set c := coeff (p ^ 2 - 1) B
  set aq := coeff (p ^ 2) (mulSeries F p)
  have hc : UnitModP p c := by
    obtain ⟨b, hb⟩ := haq
    refine ⟨b, ?_⟩
    have := dvd_add (dvd_mul_of_dvd_left hca b) hb
    convert this using 1; ring
  have hmain := exactMin_of_shape (p := p) (F := φ • F) hloc htf hpR hs hc hPG
  have hφ1 : coeff 1 φ.toPowerSeries = 1 := coeff_one_of_isGoodCoord hp2 hz
  have hD : invD F = F.invariantDerivation := invD_eq_invariantDerivation F
  have hwit : ∀ n r, constantCoeff ((⇑(invD F))^[n] (z ^ r)) =
      constantCoeff ((⇑(φ • F).invariantDerivation)^[n] (X ^ r)) := by
    intro n r
    rw [hD, ← constantCoeff_iterate_invariantDerivation_smul φ F hφ1]
    congr 2
    rw [← FormalCoordinate.substAlgEquiv_apply, map_pow, FormalCoordinate.substAlgEquiv_X]
    rfl
  refine ⟨z, hz, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨hlow, hnot, -⟩ := hmain n hn
    refine ⟨?_, z ^ rWit p n, by rw [hwit]; exact hnot⟩
    rw [hD]
    exact (forall_constantCoeff_iterate_smul_iff φ F hφ1 n _).2 hlow
  · obtain ⟨-, hnot, U, hU, hUc⟩ := hmain n hn
    refine ⟨by rw [hwit]; exact hnot, U, by rw [hwit]; exact hU, ?_⟩
    have h1 : (p : R) ∣ (-c) ^ jIdx p n - (-aq) ^ jIdx p n :=
      (show (p : R) ∣ -c - -aq from by
        obtain ⟨w, hw⟩ := hca; exact ⟨-w, by linear_combination -hw⟩).trans
        (sub_dvd_pow_sub_pow _ _ _)
    have := dvd_add hUc (dvd_mul_of_dvd_left h1 (unitConst p (rWit p n) : R))
    convert this using 1; ring

/-! ### Non-vacuity: Honda's `G₂` satisfies the hypotheses of Theorem 2 -/

/-- Honda's `G₂` satisfies (H2), `ā_q ∈ (R/p)^×` (indeed `a_q ≡ 1`) and (L2), over any `R`.
Uses TauCeti's `natCast_dvd_nsmulSeries_hondaFormalGroup_sub` (`p ∣ [p](X) - X^q`). -/
theorem theorem2Hyps_honda (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R] :
    H2 p (honda p R) ∧ AqUnitModP p (honda p R) ∧ L2 p (honda p R) := by
  obtain ⟨g, hg⟩ := TauCeti.natCast_dvd_nsmulSeries_hondaFormalGroup_sub p 2 (R := R)
  have hc : ∀ m, coeff m (mulSeries (honda p R) p) - coeff m (X ^ (p ^ 2) : PowerSeries R) =
      (p : R) * coeff m g := fun m => by
    have := congrArg (coeff m) hg
    rwa [map_sub, ← map_natCast (C (R := R)), coeff_C_mul] at this
  refine ⟨fun m hm => ⟨coeff m g, ?_⟩, ⟨1, coeff (p ^ 2) g, ?_⟩, fun m hm => ?_⟩
  · have := hc m
    rwa [coeff_X_pow, ite_eq_right (by omega), sub_zero] at this
  · have := hc (p ^ 2)
    rw [coeff_X_pow, ite_eq_left rfl] at this
    rw [mul_one]; exact this
  · classical
    rw [logDeriv_eq_invariantDifferential, invariantDifferential_honda, coeff_hondaLogDeriv]
    split_ifs with h
    · refine dvd_pow_self _ fun h0 => hm ?_
      have := Nat.find_spec h
      rw [h0, pow_zero] at this
      omega
    · exact dvd_zero _

/-- **Theorem 2 is non-vacuous**: its conclusion for Honda's `G₂` over `ℤ_p`. -/
theorem theorem2_honda_padicInt (p : ℕ) [hp : Fact p.Prime] :
    ∃ z : PowerSeries ℤ_[p], IsGoodCoord p (honda p ℤ_[p]) z ∧ MainStatement p (honda p ℤ_[p]) ∧
      ∀ n ≥ 1, ¬ (p : ℤ_[p]) ^ (A p n + 1) ∣
          constantCoeff ((invD (honda p ℤ_[p]))^[n] (z ^ rWit p n)) ∧
        ∃ U : ℤ_[p], constantCoeff ((invD (honda p ℤ_[p]))^[n] (z ^ rWit p n)) =
            (p : ℤ_[p]) ^ A p n * U ∧
          (p : ℤ_[p]) ∣ U - (-coeff (p ^ 2) (mulSeries (honda p ℤ_[p]) p)) ^ jIdx p n *
            (unitConst p (rWit p n) : ℤ_[p]) := by
  obtain ⟨h1, h2, h3⟩ := padicInt_hyps p
  obtain ⟨k1, k2, k3⟩ := theorem2Hyps_honda p ℤ_[p]
  exact theorem2 p hp.out ℤ_[p] h1 h2 h3 (honda p ℤ_[p]) k1 k2 k3

end P2
