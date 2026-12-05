import P2.Statements.Basic

open PowerSeries P2

namespace P2Fid

-- arithmetic: r(n), j(n), unitConst
example : (List.range' 1 10).map (rWit 2) = [1,2,3,1,2,3,1,2,3,1] := by decide
example : (List.range' 1 10).map (jIdx 2) = [0,0,0,1,1,1,2,2,2,3] := by decide
example : (List.range' 1 8).map (unitConst 3) = [1,2,1,4,20,40,280,2240].take 0 ++ [1,2,2,8,40,80,560,4480] := by decide
-- unitConst is exact division and prime to p for r < p^2 (small p)
example : ∀ r ∈ List.range' 1 8, (unitConst 3 r) * 3 ^ (r / 3) = r.factorial ∧ ¬ 3 ∣ unitConst 3 r := by decide
example : ∀ r ∈ List.range' 1 24, (unitConst 5 r) * 5 ^ (r / 5) = r.factorial ∧ ¬ 5 ∣ unitConst 5 r := by decide

variable {R : Type*} [CommRing R]


lemma natCast_cancel {p : ℕ} (hloc : IsZpLocal p R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0) :
    ∀ n : ℕ, n ≠ 0 → ∀ x : R, (n : R) * x = 0 → x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn x hx
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this; simpa using hx
    · obtain ⟨l, hl, hdiv⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      obtain ⟨k, rfl⟩ := hdiv
      have hk : k ≠ 0 := by rintro rfl; simp at hn
      have hkl : k < l * k := by
        have := hl.two_le; nlinarith [Nat.pos_of_ne_zero hk]
      have h1 : (l : R) * ((k : R) * x) = 0 := by push_cast at hx; rw [← mul_assoc]; exact hx
      have h2 : (k : R) * x = 0 := by
        by_cases hlp : l = p
        · subst hlp; exact htf _ h1
        · exact (hloc l hl hlp).mul_right_eq_zero.mp h1
      exact ih k hkl hk x h2

/-- The good coordinate in `Theorem2Spec` is unique, so `∃ z` is the paper's specific `z`. -/
theorem isGoodCoord_unique' {p : ℕ} (hloc : IsZpLocal p R)
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0) (F : FormalGroup R) {z z' : PowerSeries R}
    (hz : IsGoodCoord p F z) (hz' : IsGoodCoord p F z') : z = z' := by
  ext m
  rcases m with _ | m
  · simpa [hz'.1] using hz.1
  · have h := congrArg (coeff m) (hz.2.trans hz'.2.symm)
    simp only [coeff_derivative] at h
    have : ((m + 1 : ℕ) : R) * (coeff (m + 1) z - coeff (m + 1) z') = 0 := by
      push_cast; rw [mul_sub, mul_comm, h, mul_comm]; ring
    exact sub_eq_zero.mp (natCast_cancel hloc htf (m + 1) (by omega) _ this)

/-- Coefficientwise reading of `IsGoodCoord`: `m · z_m = [t^{m-1}] ℓ'` for `1 ≤ m < q`, and
`m · z_m = 0` for `m ≥ q`. -/
theorem isGoodCoord_coeff {p : ℕ} (F : FormalGroup R) {z : PowerSeries R}
    (hz : IsGoodCoord p F z) (m : ℕ) :
    coeff (m + 1) z * (m + 1) = if m < p ^ 2 - 1 then coeff m (logDeriv F) else 0 := by
  have h := congrArg (coeff m) hz.2
  rw [coeff_derivative, Polynomial.coeff_coe, coeff_trunc] at h
  exact h

/-- Converse: those coefficient conditions plus `z(0) = 0` imply `IsGoodCoord`. -/
theorem isGoodCoord_of_coeff {p : ℕ} (F : FormalGroup R) {z : PowerSeries R}
    (h0 : constantCoeff z = 0)
    (h : ∀ m, coeff (m + 1) z * (m + 1) = if m < p ^ 2 - 1 then coeff m (logDeriv F) else 0) :
    IsGoodCoord p F z := by
  refine ⟨h0, ?_⟩
  ext m
  rw [coeff_derivative, Polynomial.coeff_coe, coeff_trunc]; exact h m

/-- `v(0) = 1` (so `logDeriv` really is `1/v`). -/
example (F : FormalGroup R) : invV F * P2.logDeriv F = 1 := by
  unfold P2.logDeriv
  apply PowerSeries.mul_invOfUnit
  have ha : MvPowerSeries.HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun s => by
      fin_cases s
      · exact ⟨1, by rw [pow_one]; exact PowerSeries.constantCoeff_X⟩
      · simp)
  have hc : ∀ s, MvPowerSeries.constantCoeff ((![PowerSeries.X, 0] : Fin 2 → PowerSeries R) s) = 0 := by
    intro s; fin_cases s
    · exact PowerSeries.constantCoeff_X
    · simp
  unfold invV
  show MvPowerSeries.constantCoeff _ = _
  rw [MvPowerSeries.constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp only [Finsupp.prod_zero_index, map_one, smul_eq_mul, mul_one, Units.val_one]
    rw [MvPowerSeries.coeff_pderiv]
    simp [F.lin_coeff_Y]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! h; exact hd (Finsupp.ext h)
    have : MvPowerSeries.constantCoeff (d.prod fun s e => ((![PowerSeries.X, 0] : Fin 2 → PowerSeries R) s) ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      apply Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.mpr hi)
      rw [map_pow, hc i, zero_pow hi]
    rw [this, smul_zero]

example : P2.invV (FormalGroup.𝔾ₘ (R := R)) = 1 + PowerSeries.X := by
  unfold P2.invV
  have ha : MvPowerSeries.HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun s => by
      fin_cases s
      · exact ⟨1, by rw [pow_one]; exact PowerSeries.constantCoeff_X⟩
      · simp)
  simp [MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha]
  rw [← MvPowerSeries.coe_substAlgHom ha, map_one]


/-- `[n+1]_F(t) = F([n]_F(t), t)`, `[0]_F = 0`: `mulSeries` is the `n`-series. -/
example (F : FormalGroup R) (n : ℕ) :
    mulSeries F (n + 1) = F.toPowerSeries.subst ![mulSeries F n, PowerSeries.X] := rfl
example (F : FormalGroup R) : mulSeries F 0 = 0 := rfl

example : mulSeries (FormalGroup.𝔾ₘ (R := R)) 2 = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  have ha : ∀ f : PowerSeries R, PowerSeries.HasSubst f →
      MvPowerSeries.HasSubst (![f, PowerSeries.X] : Fin 2 → PowerSeries R) := fun f hf =>
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun s => by
      fin_cases s
      · exact hf
      · exact ⟨1, by rw [pow_one]; exact PowerSeries.constantCoeff_X⟩)
  have h1 : mulSeries (FormalGroup.𝔾ₘ (R := R)) 1 = PowerSeries.X := by
    show (FormalGroup.𝔾ₘ (R := R)).toPowerSeries.subst ![mulSeries _ 0, PowerSeries.X] = _
    have := ha 0 PowerSeries.HasSubst.zero
    simp only [show mulSeries (FormalGroup.𝔾ₘ (R := R)) 0 = 0 from rfl] at this ⊢
    simp [MvPowerSeries.subst_add this, MvPowerSeries.subst_mul this, MvPowerSeries.subst_X this]
  show (FormalGroup.𝔾ₘ (R := R)).toPowerSeries.subst ![mulSeries _ 1, PowerSeries.X] = _
  rw [h1]
  have := ha PowerSeries.X PowerSeries.HasSubst.X'
  simp [MvPowerSeries.subst_add this, MvPowerSeries.subst_mul this, MvPowerSeries.subst_X this]
  ring

end P2Fid
