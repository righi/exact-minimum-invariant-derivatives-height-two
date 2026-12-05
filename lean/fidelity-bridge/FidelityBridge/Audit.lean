import FidelityBridge.Extra

/-!
# Fidelity bridge, part 6: "no hidden conclusion" audit (machine-checked parts)

* The hypotheses of `P2.Theorem3Spec` (equivalently A's `HeightTwoSetting`, B's `Q_general`
  hypotheses) are jointly satisfiable: `theorem3Spec_hyps_padicInt` (Honda over `ℤ_[p]`).
* They do not trivially imply the conclusion: dropping the unit condition only, the statement is
  **false** (`theorem3Spec_without_unit_false`, witness `𝔾ₐ` over `ℤ_[2]` at `n = 4`, which
  satisfies all ring hypotheses, commutativity and (H₂)). So the conclusion is not a consequence
  of the ring hypotheses + (H₂), and the unit hypothesis carries real content.
* Our general statement implies B's `Q_Zp` and both Witt-vector questions.
-/

open PowerSeries

noncomputable section

namespace FidelityBridge

/-- `𝔾ₐ` over `ℤ_[2]` violates our conclusion at `n = 4`. -/
theorem not_mainStatement_Ga : ¬ P2.MainStatement 2 (FormalGroup.𝔾ₐ (R := ℤ_[2])) := by
  intro h
  exact P2FidelityB.not_exactMinAt_Ga ((exactMinAt_iff 2 le_rfl _ 4).2 (h 4 (by norm_num)))

/-- `Theorem3Spec 2` with the unit hypothesis `AqUnitModP` removed is false. -/
theorem theorem3Spec_without_unit_false :
    ¬ (∀ (R : Type) [CommRing R], P2.IsZpLocal 2 R → (∀ x : R, (2 : R) * x = 0 → x = 0) →
        ¬ IsUnit (2 : R) → ∀ (F : FormalGroup R) [F.IsComm], P2.H2 2 F → P2.MainStatement 2 F) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := P2.padicInt_hyps 2
  exact not_mainStatement_Ga
    (h ℤ_[2] h1 (by exact_mod_cast h2) (by exact_mod_cast h3) _ (P2FidelityB.H2_Ga 2))

/-- Our general statement implies B's `Q_Zp`. -/
theorem theorem3Spec_imp_B_Q_Zp (p : ℕ) [hp : Fact p.Prime] :
    P2.Theorem3Spec p → P2FidelityB.Q_Zp p :=
  fun h => P2FidelityB.Q_general_imp_Q_Zp p (imp_B_general p hp.out h)

end FidelityBridge
