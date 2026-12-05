import P2.Theorem3Reduction
import TauCeti.RingTheory.FormalGroup.Typical
import TauCeti.RingTheory.FormalGroup.Typical.Universal

/-!
# Theorem 3 (paper v3.1 §6)

* `P2.typicalizationHyp` (**Steps A + C**): Cartier–Quillen typicalization over a `ℤ_(p)`-algebra
  (TauCeti `FormalGroup.pTypicalCoordinate`, a strict coordinate with `p`-typical
  `pTypicalFormalGroup`), and the universality of Hazewinkel's integral law among `p`-typical laws
  over `ℤ_(p)`-algebras (TauCeti `IsPTypical.exists_eq_hazewinkelIntegralFormalGroup`).
* **`P2.theorem3 : Theorem3Spec p`**, from `P2.theorem3_of_typicalization`.
-/

namespace P2

/-- **Steps A + C**: every commutative law over a `ℤ_(p)`-algebra is strictly isomorphic to
Hazewinkel's integral `p`-typical law `F_v` for some `v`. -/
theorem typicalizationHyp (p : ℕ) [Fact p.Prime] : TypicalizationHyp p := by
  intro R _ hloc F _
  have : (F.pTypicalFormalGroup p hloc).IsComm := FormalGroup.instIsCommSMul _ _
  obtain ⟨v, hv⟩ :=
    (F.isPTypical_pTypicalFormalGroup p hloc).exists_eq_hazewinkelIntegralFormalGroup hloc
  exact ⟨F.pTypicalCoordinate p hloc, v, F.coeff_one_pTypicalCoordinate p hloc, hv⟩

/-- **Theorem 3 (a)** (paper v3.1 §6): every commutative formal group law with (H2) and
`ā_q ∈ (R/p)^×` over a `p`-torsion-free `ℤ_(p)`-algebra with `pR ≠ R` has exact minimum `A(n)`. -/
theorem theorem3 (p : ℕ) : Theorem3Spec p := fun hp => by
  have := Fact.mk hp
  exact theorem3_of_typicalization p (typicalizationHyp p) hp

end P2
