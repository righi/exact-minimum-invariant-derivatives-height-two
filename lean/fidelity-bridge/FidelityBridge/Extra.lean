import FidelityBridge.General
import FidelityBridge.Honda

/-!
# Fidelity bridge, part 5: the Witt-vector and `ℤ_(p)` variants

* `A_W_iff_B_Q`: A's `KatzMinQuestion_W.{0}` ↔ B's `Q` (both over `W(k)`, `k` perfect of char `p`).
* `theorem3Spec_imp_A_W`, `theorem3Spec_imp_B_Q`: our general statement implies both Witt-vector
  questions (`W(k)` satisfies our ring hypotheses).
* `honda_W_A`, `honda_W_B`: the Honda instance of the Witt-vector questions is proved (from
  `P2.mainStatement_honda`), and Honda's law over `W(k)` satisfies their hypotheses.
* `A_katzMinQuestion_Honda_Zloc`: A's Honda question over `ℤ_(p)` (`Localization.AtPrime`),
  derived from `P2.mainStatement_honda`; `A_isHondaLaw2_Zloc_iff`: A's Honda hypothesis over
  `ℤ_(p)` holds exactly for TauCeti's Honda law.
-/

open PowerSeries

noncomputable section

namespace FidelityBridge

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Witt vectors -/

section Witt

variable (k : Type) [Field k] [CharP k p] [PerfectRing k p]

theorem witt_hyps :
    P2.IsZpLocal p (WittVector p k) ∧ (∀ x : WittVector p k, (p : WittVector p k) * x = 0 → x = 0) ∧
      ¬ IsUnit (p : WittVector p k) := by
  have hirr := WittVector.irreducible p (k := k)
  refine ⟨fun ℓ hℓ hne => ?_, fun x hx => ?_, hirr.not_isUnit⟩
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, map_natCast, Ne, CharP.cast_eq_zero_iff k p]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).1 hd).symm
  · rcases mul_eq_zero.mp hx with h | h
    · exact absurd h hirr.ne_zero
    · exact h

/-- Per-law conclusions over `W(k)` agree. -/
theorem witt_concl_iff (F : FormalGroup (WittVector p k)) :
    (∀ n : ℕ, 1 ≤ n → P2FidelityA.MinIsKatzA p F n) ↔ ∀ n, P2FidelityB.ExactMinAt p F n := by
  rw [← mainStatement_iff_A p hp.out.two_le F,
    mainStatement_iff_B p hp.out.two_le (witt_hyps p k).2.2 F]

theorem A_W_iff_B_Q : P2FidelityA.KatzMinQuestion_W.{0} p ↔ P2FidelityB.Q p := by
  constructor
  · intro h k _ _ _ F _ hH2 hE
    exact (witt_concl_iff p k F).1
      (h k F inferInstance ((Hh_iff_H2 p F).2 hH2)
        ((coeffUnitModP_iff p F).2 ((exactHeight2_iff p F).1 hE)))
  · intro h k _ _ _ F hc hH hU
    haveI := hc
    exact (witt_concl_iff p k F).2
      (h k F ((Hh_iff_H2 p F).1 hH) ((exactHeight2_iff p F).2 ((coeffUnitModP_iff p F).1 hU)))

theorem theorem3Spec_imp_A_W : P2.Theorem3Spec p → P2FidelityA.KatzMinQuestion_W.{0} p := by
  intro h k _ _ _ F hc hH hU
  haveI := hc
  obtain ⟨h1, h2, h3⟩ := witt_hyps p k
  exact (mainStatement_iff_A p hp.out.two_le F).1
    (h hp.out _ h1 h2 h3 F ((Hh_iff_H2 p F).1 hH) ((coeffUnitModP_iff p F).1 hU))

theorem theorem3Spec_imp_B_Q : P2.Theorem3Spec p → P2FidelityB.Q p :=
  fun h => (A_W_iff_B_Q p).1 (theorem3Spec_imp_A_W p h)

/-- Honda's law over `W(k)`: A's hypotheses hold and A's conclusion is proved. -/
theorem honda_W_A :
    (TauCeti.hondaFormalGroup p 2 (WittVector p k)).IsComm ∧
      P2FidelityA.Hh p 2 (TauCeti.hondaFormalGroup p 2 (WittVector p k)) ∧
      P2FidelityA.CoeffUnitModP p 2 (TauCeti.hondaFormalGroup p 2 (WittVector p k)) ∧
      ∀ n : ℕ, 1 ≤ n → P2FidelityA.MinIsKatzA p (TauCeti.hondaFormalGroup p 2 (WittVector p k)) n := by
  obtain ⟨h1, h2, h3⟩ := witt_hyps p k
  exact ⟨inferInstance, (Hh_iff_H2 p _).2 (H2_honda p _), (coeffUnitModP_iff p _).2
    (aqUnitModP_honda p _), (mainStatement_iff_A p hp.out.two_le _).1
      (P2.mainStatement_honda p hp.out _ h1 h2 h3)⟩

/-- Honda's law over `W(k)`: B's hypotheses hold and B's conclusion is proved. -/
theorem honda_W_B :
    P2FidelityB.H2 p (TauCeti.hondaFormalGroup p 2 (WittVector p k)) ∧
      P2FidelityB.ExactHeight2 p (TauCeti.hondaFormalGroup p 2 (WittVector p k)) ∧
      ∀ n, P2FidelityB.ExactMinAt p (TauCeti.hondaFormalGroup p 2 (WittVector p k)) n := by
  obtain ⟨h1, h2, h3⟩ := witt_hyps p k
  exact ⟨H2_honda p _, (exactHeight2_iff p _).2 (aqUnitModP_honda p _),
    (mainStatement_iff_B p hp.out.two_le h3 _).1 (P2.mainStatement_honda p hp.out _ h1 h2 h3)⟩

end Witt

/-! ## `ℤ_(p)` -/

section Zloc

open P2FidelityA in
/-- `ℤ_(p) → ℚ`. -/
abbrev ιloc : Zloc p →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom ℚ)
    (fun y => by
      have hy : (y : ℤ) ≠ 0 := fun h => y.2 (by rw [h]; exact Ideal.zero_mem _)
      exact IsUnit.mk0 _ (by rw [eq_intCast]; exact_mod_cast hy))

theorem ιloc_injective : Function.Injective (ιloc p) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Ideal.span {(p : ℤ)}).primeCompl]
  intro x y
  rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
  constructor
  · intro h
    have := congrArg (ιloc p) h
    rwa [IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  · intro h
    simp only [eq_intCast, Int.cast_inj] at h
    rw [h]

theorem Zloc_hyps :
    P2.IsZpLocal p (P2FidelityA.Zloc p) ∧
      (∀ x : P2FidelityA.Zloc p, (p : P2FidelityA.Zloc p) * x = 0 → x = 0) ∧
      ¬ IsUnit (p : P2FidelityA.Zloc p) := by
  have hmap (n : ℕ) : (n : P2FidelityA.Zloc p) =
      algebraMap ℤ (P2FidelityA.Zloc p) (n : ℤ) := by simp
  have hmem (n : ℕ) : (n : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl ↔ ¬ p ∣ n := by
    simp [Ideal.primeCompl, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  refine ⟨fun ℓ hℓ hne => ?_, fun x hx => ?_, ?_⟩
  · rw [hmap, IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {(p : ℤ)}), hmem]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).1 hd).symm
  · apply ιloc_injective p
    have := congrArg (ιloc p) hx
    rw [map_mul, map_natCast, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hp.out.ne_zero)
  · rw [hmap, IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {(p : ℤ)}), hmem]
    exact fun h => h (dvd_refl p)

/-- A's Honda hypothesis over `ℤ_(p)` holds exactly for TauCeti's Honda law. -/
theorem A_isHondaLaw2_Zloc_iff (F : FormalGroup (P2FidelityA.Zloc p)) :
    P2FidelityA.IsHondaLaw2 p F ↔ F = TauCeti.hondaFormalGroup p 2 (P2FidelityA.Zloc p) :=
  A_isHondaLaw2_iff_of p (ιloc p) (ιloc_injective p) F

/-- **A's Honda statement over `ℤ_(p)`, derived from ours.** -/
theorem A_katzMinQuestion_Honda_Zloc : P2FidelityA.KatzMinQuestion_Honda_Zloc p := by
  intro F hF n hn
  obtain ⟨h1, h2, h3⟩ := Zloc_hyps p
  rw [(A_isHondaLaw2_Zloc_iff p F).1 hF]
  exact (mainStatement_iff_A p hp.out.two_le _).1 (P2.mainStatement_honda p hp.out _ h1 h2 h3) n hn

theorem A_isHondaLaw2_Zloc_honda :
    P2FidelityA.IsHondaLaw2 p (TauCeti.hondaFormalGroup p 2 (P2FidelityA.Zloc p)) :=
  (A_isHondaLaw2_Zloc_iff p _).2 rfl

end Zloc

end FidelityBridge
