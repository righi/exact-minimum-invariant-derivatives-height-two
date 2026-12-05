/- Negative-control scratch module; NOT part of any library.
   A `sorry` or an axiom mentioned in a comment, like this one, must not be reported. -/
import P2.Statements.Basic
import P2FidelityB.Question
axiom bogus : False
namespace NegControl
/-- `P2.Theorem3Spec 2` "proved" from the bogus axiom. -/
theorem uses_bogus : P2.Theorem3Spec 2 := bogus.elim
/-- B's `Q_general` at the composite `p = 4` (not covered by the formalization), by `sorry`. -/
theorem uses_sorry : P2FidelityB.Q_general 4 := sorry
end NegControl
