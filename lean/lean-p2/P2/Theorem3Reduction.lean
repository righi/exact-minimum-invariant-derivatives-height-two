import P2.HazewinkelDiff
import TauCeti.RingTheory.FormalGroup.Height.Basic
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange

/-!
# Theorem 3 reduced to Cartier–Quillen typicalization (paper v3.1 §6, Steps B, E, F, G)

* `P2.H2_smul_of_strict` (**Step B**): (H2) and `a_q mod p` survive a strict change of coordinate.
  Proved modulo `p`: `[p]` has order `≥ q` over `R/p` (TauCeti `order_nsmulSeries_smul`), and the
  strict isomorphism relates the `t^q`-coefficients (TauCeti
  `coeff_nsmulSeries_mul_coeff_one_pow_of_le_order`).
* `P2.mainStatement_of_smul` (**Step G**): `MainStatement` transports back along a strict
  coordinate change (via `P2.forall_constantCoeff_iterate_smul_iff`).
* `P2.TypicalizationHyp p`: every commutative law over a `ℤ_(p)`-algebra is strictly isomorphic to
  Hazewinkel's integral `p`-typical law `F_v` for some `v` (paper Lemma 6.2 + Step C; in TauCeti,
  `pTypicalCoordinate` + `IsPTypical.exists_eq_hazewinkelIntegralFormalGroup`).
* `P2.theorem3_of_typicalization`: `TypicalizationHyp p → Theorem3Spec p` (Steps B, D, E, F, G),
  using `P2.L2_hazewinkelIntegral` (Steps D–E) and `P2.theorem2` (Step F).
-/

open PowerSeries TauCeti

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-- **Step B**: for a strict coordinate `φ`, (H2) for `F` implies (H2) for `φ • F`, and
`a_q(φ • F) ≡ a_q(F) (mod p)`. -/
theorem H2_smul_of_strict {p : ℕ} (φ : FormalCoordinate R) (hφ : coeff 1 φ.toPowerSeries = 1)
    (F : FormalGroup R) (hH2 : H2 p F) :
    H2 p (φ • F) ∧
      (p : R) ∣ coeff (p ^ 2) (mulSeries (φ • F) p) - coeff (p ^ 2) (mulSeries F p) := by
  set π := Ideal.Quotient.mk (Ideal.span {(p : R)})
  have hmk : ∀ x : R, π x = 0 ↔ (p : R) ∣ x := fun x => Ideal.Quotient.eq_zero_iff_dvd _ _
  have hF : ((p ^ 2 : ℕ) : ℕ∞) ≤ ((F.map π).nsmulSeries p).order := by
    refine PowerSeries.nat_le_order _ _ fun i hi => ?_
    rw [FormalGroup.coeff_nsmulSeries_map, hmk]
    exact hH2 i hi
  have hmapG : (φ • F).map π = FormalCoordinate.map π φ • F.map π := FormalGroup.map_smul π φ F
  have hG : ((p ^ 2 : ℕ) : ℕ∞) ≤ ((FormalCoordinate.map π φ • F.map π).nsmulSeries p).order := by
    rw [FormalGroup.order_nsmulSeries_smul]
    exact hF
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [← hmk]
    change π (coeff m ((φ • F).nsmulSeries p)) = 0
    rw [← FormalGroup.coeff_nsmulSeries_map, hmapG]
    exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hm) hG)
  · rw [← hmk, map_sub, sub_eq_zero]
    change π (coeff (p ^ 2) ((φ • F).nsmulSeries p)) = π (coeff (p ^ 2) (F.nsmulSeries p))
    rw [← FormalGroup.coeff_nsmulSeries_map, ← FormalGroup.coeff_nsmulSeries_map, hmapG]
    have h := FormalGroupHom.coeff_nsmulSeries_mul_coeff_one_pow_of_le_order
      (FormalGroup.smulIso (FormalCoordinate.map π φ) (F.map π)).toHom p hF hG
    rw [FormalGroup.smulIso_toHom_toPowerSeries, FormalCoordinate.toPowerSeries_map, coeff_map,
      hφ, map_one, one_pow, mul_one, one_mul] at h
    exact h

/-- **Step G**: `MainStatement` transports back along a strict coordinate change. -/
theorem mainStatement_of_smul {p : ℕ} (φ : FormalCoordinate R)
    (hφ : coeff 1 φ.toPowerSeries = 1) (F : FormalGroup R) [F.IsComm]
    (h : MainStatement p (φ • F)) : MainStatement p F := by
  intro n hn
  obtain ⟨hlow, g, hg⟩ := h n hn
  rw [invD_eq_invariantDerivation] at hlow hg ⊢
  refine ⟨(forall_constantCoeff_iterate_smul_iff φ F hφ n _).2 hlow, subst φ.toPowerSeries g, ?_⟩
  rwa [constantCoeff_iterate_invariantDerivation_smul φ F hφ]

/-- **Typicalization hypothesis** (paper Lemma 6.2 + Step C): every commutative formal group law
over a `ℤ_(p)`-algebra is strictly isomorphic, via a strict coordinate `φ`, to Hazewinkel's integral
`p`-typical law `F_v` for some `v`.  Discharged in `P2/Theorem3.lean` by TauCeti's
`FormalGroup.pTypicalCoordinate` and `IsPTypical.exists_eq_hazewinkelIntegralFormalGroup`. -/
def TypicalizationHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type) [CommRing R], IsZpLocal p R → ∀ (F : FormalGroup R) [F.IsComm],
    ∃ (φ : FormalCoordinate R) (v : ℕ+ → R),
      coeff 1 φ.toPowerSeries = 1 ∧ φ • F = hazewinkelIntegralFormalGroup p v

/-- **Theorem 3 from typicalization**: Steps B, D, E, F, G. -/
theorem theorem3_of_typicalization (p : ℕ) [hp : Fact p.Prime] (hT : TypicalizationHyp p) :
    Theorem3Spec p := by
  intro _ R _ hloc htf hpR F _ hH2 haq
  obtain ⟨φ, v, hφ, hv⟩ := hT R hloc F
  obtain ⟨hH2G, hdiff⟩ := H2_smul_of_strict φ hφ F hH2
  have haqG : AqUnitModP p (φ • F) := by
    obtain ⟨y, hy⟩ := hdiff
    have := haq.add_mul y
    unfold AqUnitModP
    convert this using 1
    rw [← hy]; ring
  have hL2G : L2 p (φ • F) := by
    rw [hv] at hH2G ⊢
    exact L2_hazewinkelIntegral p v hH2G
  obtain ⟨-, -, hmainG, -⟩ := theorem2 p hp.out R hloc htf hpR (φ • F) hH2G haqG hL2G
  exact mainStatement_of_smul φ hφ F hmainG

end P2
