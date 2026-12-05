import FidelityBridge.Hyp
import P2FidelityA.Sanity
import P2FidelityB.Sanity

/-!
# Fidelity bridge, part 4: the Honda statements

* A characterises the Honda law by `IsHondaLaw2 p F` (`L(F(X,Y)) = L(X) + L(Y)` over
  `R[1/p] = Localization.Away (p : R)`), B by `IsHonda2 p F` (the same over `ℚ_[p]`, along
  `ℤ_[p] → ℚ_[p]`).  We prove that, over `ℤ_[p]`, **each characterisation holds exactly for
  `F = TauCeti.hondaFormalGroup p 2 ℤ_[p]`** (`A_isHondaLaw2_iff`, `B_isHonda2_iff`).  In
  particular both hypotheses are satisfiable (machine-checked non-vacuity) and pin `F` down.
* From `P2.mainStatement_honda_padicInt` we derive A's `KatzMinQuestion_Honda_Zp` and B's
  `Q_Honda`.
* `TauCeti.hondaFormalGroup p 2 R` satisfies (H₂) and the unit condition over every `R`, so the
  hypotheses of `Theorem3Spec`, A's `KatzMinQuestion_general` (`HeightTwoSetting`) and B's
  `Q_general` / `Q_Zp` are jointly satisfiable (over `ℤ_[p]`).
-/

open PowerSeries

noncomputable section

namespace FidelityBridge

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Coefficients of the three Honda logarithms -/

section coeffs

theorem pow_two_mul_inj {k n : ℕ} (h : p ^ (2 * k) = p ^ (2 * n)) : k = n := by
  have := Nat.pow_right_injective hp.out.two_le h
  omega

theorem coeff_tc_log_pow (K : Type*) [CommRing K] [Algebra ℚ K] (k : ℕ) :
    coeff (p ^ (2 * k)) (TauCeti.hondaLog p 2 K).toPowerSeries = ((p : ℚ) ^ k)⁻¹ • (1 : K) := by
  have := TauCeti.coeff_hondaLog_pow_mul (K := K) hp.out.one_lt 2 k
  rw [mul_comm] at this
  exact this

theorem coeff_tc_log_zero (K : Type*) [CommRing K] [Algebra ℚ K] {m : ℕ}
    (hm : ∀ k, p ^ (2 * k) ≠ m) :
    coeff m (TauCeti.hondaLog p 2 K).toPowerSeries = 0 :=
  TauCeti.coeff_hondaLog_eq_zero hp.out.one_lt 2 fun k hk => hm k (by rw [mul_comm]; exact hk)

theorem coeff_B_log_pow (k : ℕ) :
    coeff (p ^ (2 * k)) (P2FidelityB.hondaLog p) = ((p : ℚ_[p]) ^ k)⁻¹ := by
  have h : ∃ n, p ^ (2 * k) = (p ^ 2) ^ n := ⟨k, by rw [pow_mul]⟩
  rw [P2FidelityB.hondaLog, coeff_mk, dif_pos h]
  have hs := Nat.find_spec h
  rw [← pow_mul] at hs
  rw [pow_two_mul_inj p hs.symm]

theorem coeff_B_log_zero {m : ℕ} (hm : ∀ k, p ^ (2 * k) ≠ m) :
    coeff m (P2FidelityB.hondaLog p) = 0 := by
  rw [P2FidelityB.hondaLog, coeff_mk, dif_neg]
  rintro ⟨n, hn⟩
  exact hm n (by rw [hn, pow_mul])

theorem coeff_A_log_pow (R : Type*) [CommRing R] (k : ℕ) :
    coeff (p ^ (2 * k)) (P2FidelityA.hondaLog2 p R) =
      (IsLocalization.Away.invSelf (p : R) : Localization.Away (p : R)) ^ k := by
  have h : ∃ n, p ^ (2 * n) = p ^ (2 * k) := ⟨k, rfl⟩
  rw [P2FidelityA.hondaLog2, coeff_mk, dif_pos h]
  rw [pow_two_mul_inj p (Nat.find_spec h)]

theorem coeff_A_log_zero (R : Type*) [CommRing R] {m : ℕ} (hm : ∀ k, p ^ (2 * k) ≠ m) :
    coeff m (P2FidelityA.hondaLog2 p R) = 0 := by
  rw [P2FidelityA.hondaLog2, coeff_mk, dif_neg]
  rintro ⟨n, hn⟩
  exact hm n hn

/-- B's Honda logarithm is TauCeti's (hence the logarithm of `hondaFormalGroup p 2 ℚ_[p]`). -/
theorem B_hondaLog_eq : P2FidelityB.hondaLog p = (TauCeti.hondaLog p 2 ℚ_[p]).toPowerSeries := by
  ext m
  by_cases hm : ∃ k, p ^ (2 * k) = m
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_B_log_pow, coeff_tc_log_pow, Rat.smul_def, mul_one]
    push_cast
    rfl
  · push Not at hm
    rw [coeff_B_log_zero p hm, coeff_tc_log_zero p _ hm]

end coeffs

/-! ## Generic transfer: `R[1/p]` → a `ℚ`-algebra `K` along an injective `ι : R → K` -/

section transfer

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra ℚ K] (ι : R →+* K)

theorem isUnit_ι_p : IsUnit (ι (p : R)) := by
  rw [map_natCast]
  rw [← map_natCast (algebraMap ℚ K)]
  exact (IsUnit.mk0 _ (by exact_mod_cast hp.out.ne_zero)).map _

/-- The induced map `R[1/p] → K`. -/
abbrev ψ : Localization.Away (p : R) →+* K := IsLocalization.Away.lift (p : R) (isUnit_ι_p p ι)

theorem ψ_comp : (ψ p ι).comp (algebraMap R (Localization.Away (p : R))) = ι :=
  IsLocalization.Away.lift_comp _ _

theorem ψ_injective (hι : Function.Injective ι) : Function.Injective (ψ p ι) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (p : R))]
  intro x y
  simp only [IsLocalization.Away.lift_eq]
  exact ⟨fun h => by simpa using congrArg (ψ p ι) h, fun h => by rw [hι h]⟩

theorem ψ_invSelf : ψ p ι (IsLocalization.Away.invSelf (p : R)) = algebraMap ℚ K (p : ℚ)⁻¹ := by
  have h1 : (p : K) * ψ p ι (IsLocalization.Away.invSelf (p : R)) = 1 := by
    rw [← map_natCast (ψ p ι), ← map_mul,
      ← map_natCast (algebraMap R (Localization.Away (p : R))), IsLocalization.Away.mul_invSelf,
      map_one]
  have h2 : (p : K) * algebraMap ℚ K (p : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast
      hp.out.ne_zero), map_one]
  calc _ = algebraMap ℚ K (p : ℚ)⁻¹ * ((p : K) * ψ p ι (IsLocalization.Away.invSelf (p : R))) := by
          rw [← mul_assoc, mul_comm _ (p : K), h2, one_mul]
    _ = _ := by rw [h1, mul_one]

/-- A's logarithm maps to TauCeti's along `R[1/p] → K`. -/
theorem map_A_hondaLog2 :
    (P2FidelityA.hondaLog2 p R).map (ψ p ι) = (TauCeti.hondaLog p 2 K).toPowerSeries := by
  ext m
  rw [coeff_map]
  by_cases hm : ∃ k, p ^ (2 * k) = m
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_A_log_pow, coeff_tc_log_pow, map_pow, ψ_invSelf, Algebra.smul_def, mul_one,
      ← map_pow, inv_pow]
  · push Not at hm
    rw [coeff_A_log_zero p R hm, coeff_tc_log_zero p _ hm, map_zero]

theorem mvMap_injective {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := Fin 2) f) := by
  intro a b h
  ext d
  apply hf
  simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff d) h

/-- Additivity is transported by a coefficient map. -/
theorem map_additive_eq {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (G : FormalGroup S) (g : PowerSeries S) :
    MvPowerSeries.map f (PowerSeries.subst G.toPowerSeries g -
        (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) g +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) g)) =
      PowerSeries.subst (G.map f).toPowerSeries (g.map f) -
        (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (g.map f) +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (g.map f)) := by
  rw [map_sub, map_add, PowerSeries.map_subst (.of_constantCoeff_zero G.zero_constantCoeff),
    PowerSeries.map_subst (.X 0), PowerSeries.map_subst (.X 1), MvPowerSeries.map_X,
    MvPowerSeries.map_X, ← FormalGroup.map_toPowerSeries]

theorem additive_iff_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (hf : Function.Injective f) (G : FormalGroup S) (g : PowerSeries S) :
    (PowerSeries.subst G.toPowerSeries g =
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) g +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) g) ↔
      (PowerSeries.subst (G.map f).toPowerSeries (g.map f) =
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (g.map f) +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (g.map f)) := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := PowerSeries.subst (G.map f).toPowerSeries _),
    ← map_additive_eq]
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact mvMap_injective f hf (by rw [h, map_zero])

/-- A's `IsHondaLaw2` over `R` ↔ additivity of TauCeti's Honda log along `F.map ι` over `K`. -/
theorem A_isHondaLaw2_iff_K (hι : Function.Injective ι) (F : FormalGroup R) :
    P2FidelityA.IsHondaLaw2 p F ↔
      PowerSeries.subst (F.map ι).toPowerSeries (TauCeti.hondaLog p 2 K).toPowerSeries =
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (TauCeti.hondaLog p 2 K).toPowerSeries +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (TauCeti.hondaLog p 2 K).toPowerSeries := by
  show (PowerSeries.subst (F.map (algebraMap R (Localization.Away (p : R)))).toPowerSeries
      (P2FidelityA.hondaLog2 p R) = _) ↔ _
  rw [additive_iff_map _ (ψ_injective p ι hι), FormalGroup.map_comp, ψ_comp, map_A_hondaLog2]

/-- Over a `ℚ`-algebra, the only formal group law along which TauCeti's Honda log is additive is
`hondaFormalGroup p 2 K`. -/
theorem additive_K_iff (G : FormalGroup K) :
    (PowerSeries.subst G.toPowerSeries (TauCeti.hondaLog p 2 K).toPowerSeries =
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (TauCeti.hondaLog p 2 K).toPowerSeries +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (TauCeti.hondaLog p 2 K).toPowerSeries) ↔
      G = TauCeti.hondaFormalGroup p 2 K := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := G.subst_toPowerSeries_eq_add_iff.1 h
    have h1 : coeff 1 (TauCeti.hondaLog p 2 K).toPowerSeries = 1 := by
      have := coeff_tc_log_pow p K 0
      simpa using this
    have hc1 : c = 1 := by
      have := congrArg (coeff 1) hc
      rw [h1, coeff_smul, FormalGroup.coeff_one_log, smul_eq_mul, mul_one] at this
      exact this.symm
    rw [hc1, one_smul] at hc
    apply FormalGroup.invariantDifferential_injective
    rw [← FormalGroup.derivative_log, ← FormalGroup.derivative_log, TauCeti.log_hondaFormalGroup,
      hc]
  · rintro rfl
    have := (TauCeti.hondaFormalGroup p 2 K).subst_toPowerSeries_log
    rwa [TauCeti.log_hondaFormalGroup] at this

/-- Pulled back to `R`: additivity along `F.map ι` holds iff `F` is TauCeti's Honda law. -/
theorem additive_map_iff (hι : Function.Injective ι) (F : FormalGroup R) :
    (PowerSeries.subst (F.map ι).toPowerSeries (TauCeti.hondaLog p 2 K).toPowerSeries =
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (TauCeti.hondaLog p 2 K).toPowerSeries +
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (TauCeti.hondaLog p 2 K).toPowerSeries) ↔
      F = TauCeti.hondaFormalGroup p 2 R := by
  rw [additive_K_iff, ← TauCeti.map_hondaFormalGroup p 2 ι]
  exact ⟨fun h => FormalGroup.map_injective hι h, fun h => h ▸ rfl⟩

theorem A_isHondaLaw2_iff_of (hι : Function.Injective ι) (F : FormalGroup R) :
    P2FidelityA.IsHondaLaw2 p F ↔ F = TauCeti.hondaFormalGroup p 2 R := by
  rw [A_isHondaLaw2_iff_K p ι hι, additive_map_iff p ι hι]

end transfer

/-! ## Over `ℤ_[p]` -/

theorem padic_injective : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
  IsFractionRing.injective ℤ_[p] ℚ_[p]

/-- **A's Honda hypothesis over `ℤ_[p]` holds exactly for TauCeti's Honda law.** -/
theorem A_isHondaLaw2_iff (F : FormalGroup ℤ_[p]) :
    P2FidelityA.IsHondaLaw2 p F ↔ F = TauCeti.hondaFormalGroup p 2 ℤ_[p] :=
  A_isHondaLaw2_iff_of p (algebraMap ℤ_[p] ℚ_[p]) (padic_injective p) F

/-- **B's Honda hypothesis holds exactly for TauCeti's Honda law.** -/
theorem B_isHonda2_iff (F : FormalGroup ℤ_[p]) :
    P2FidelityB.IsHonda2 p F ↔ F = TauCeti.hondaFormalGroup p 2 ℤ_[p] := by
  rw [P2FidelityB.IsHonda2, B_hondaLog_eq]
  exact additive_map_iff p (algebraMap ℤ_[p] ℚ_[p]) (padic_injective p) F

/-- Machine-checked non-vacuity of A's Honda hypothesis. -/
theorem A_isHondaLaw2_honda : P2FidelityA.IsHondaLaw2 p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) :=
  (A_isHondaLaw2_iff p _).2 rfl

/-- Machine-checked non-vacuity of B's Honda hypothesis. -/
theorem B_isHonda2_honda : P2FidelityB.IsHonda2 p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) :=
  (B_isHonda2_iff p _).2 rfl

/-- A's and B's Honda characterisations agree over `ℤ_[p]`. -/
theorem A_isHondaLaw2_iff_B (F : FormalGroup ℤ_[p]) :
    P2FidelityA.IsHondaLaw2 p F ↔ P2FidelityB.IsHonda2 p F :=
  (A_isHondaLaw2_iff p F).trans (B_isHonda2_iff p F).symm

/-- **A's Honda statement, derived from ours.** -/
theorem A_katzMinQuestion_Honda_Zp : P2FidelityA.KatzMinQuestion_Honda_Zp p := by
  intro F hF n hn
  rw [(A_isHondaLaw2_iff p F).1 hF]
  exact (mainStatement_iff_A p hp.out.two_le _).1 (P2.mainStatement_honda_padicInt p) n hn

/-- **B's Honda statement, derived from ours.** -/
theorem B_Q_Honda : P2FidelityB.Q_Honda p := by
  intro F hF n
  rw [(B_isHonda2_iff p F).1 hF]
  exact (mainStatement_iff_B p hp.out.two_le (P2.padicInt_hyps p).2.2 _).1
    (P2.mainStatement_honda_padicInt p) n

/-- Conversely, each of A's and B's Honda statements gives back ours over `ℤ_[p]`. -/
theorem mainStatement_honda_padicInt_of_A (h : P2FidelityA.KatzMinQuestion_Honda_Zp p) :
    P2.MainStatement p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) :=
  (mainStatement_iff_A p hp.out.two_le _).2 (h _ (A_isHondaLaw2_honda p))

theorem mainStatement_honda_padicInt_of_B (h : P2FidelityB.Q_Honda p) :
    P2.MainStatement p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) :=
  (mainStatement_iff_B p hp.out.two_le (P2.padicInt_hyps p).2.2 _).2 (h _ (B_isHonda2_honda p))

/-! ## The Honda law satisfies (H₂) and the unit condition: the general hypotheses are
jointly satisfiable -/

section hyps

variable (R : Type*) [CommRing R]

theorem honda_mulSeries_eq :
    ∃ g : PowerSeries R, P2.mulSeries (TauCeti.hondaFormalGroup p 2 R) p =
      X ^ (p ^ 2) + C (p : R) * g := by
  obtain ⟨g, hg⟩ := TauCeti.natCast_dvd_nsmulSeries_hondaFormalGroup_sub (R := R) p 2
  refine ⟨g, ?_⟩
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  rw [P2_mulSeries_eq_nsmulSeries, map_natCast (C (R := R)) p]
  rw [sub_eq_iff_eq_add, h2] at hg
  rw [hg, add_comm]

theorem H2_honda : P2.H2 p (TauCeti.hondaFormalGroup p 2 R) := by
  intro m hm
  obtain ⟨g, hg⟩ := honda_mulSeries_eq p R
  rw [hg, map_add, coeff_X_pow, if_neg (by omega), zero_add, coeff_C_mul]
  exact dvd_mul_right _ _

theorem aqUnitModP_honda : P2.AqUnitModP p (TauCeti.hondaFormalGroup p 2 R) := by
  obtain ⟨g, hg⟩ := honda_mulSeries_eq p R
  refine ⟨1, ?_⟩
  rw [hg, map_add, coeff_X_pow, if_pos rfl, coeff_C_mul, mul_one, add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- The hypotheses of `P2.Theorem3Spec` hold for Honda's law over `ℤ_[p]`. -/
theorem theorem3Spec_hyps_padicInt :
    P2.IsZpLocal p ℤ_[p] ∧ (∀ x : ℤ_[p], (p : ℤ_[p]) * x = 0 → x = 0) ∧
      ¬ IsUnit (p : ℤ_[p]) ∧ P2.H2 p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) ∧
        P2.AqUnitModP p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) :=
  ⟨(P2.padicInt_hyps p).1, (P2.padicInt_hyps p).2.1, (P2.padicInt_hyps p).2.2, H2_honda p _,
    aqUnitModP_honda p _⟩

/-- A's `HeightTwoSetting` is satisfiable (by Honda's law over `ℤ_[p]`). -/
theorem heightTwoSetting_honda :
    P2FidelityA.HeightTwoSetting p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem3Spec_hyps_padicInt p
  exact ⟨hp.out, ⟨(isZpLocal_iff_A p hp.out).1 h1, h2⟩, (span_ne_top_iff p).2 h3, inferInstance,
    (Hh_iff_H2 p _).2 h4, (coeffUnitModP_iff p _).2 h5⟩

/-- B's hypotheses of `Q_general` / `Q_Zp` are satisfiable (by Honda's law over `ℤ_[p]`). -/
theorem B_hyps_honda :
    P2FidelityB.PTorsionFreeZpAlg p ℤ_[p] ∧
      P2FidelityB.H2 p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) ∧
        P2FidelityB.ExactHeight2 p (TauCeti.hondaFormalGroup p 2 ℤ_[p]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem3Spec_hyps_padicInt p
  exact ⟨(ringHyps_iff_B p hp.out).1 ⟨h1, h2, h3⟩, h4, (exactHeight2_iff p _).2 h5⟩

end hyps

end FidelityBridge
