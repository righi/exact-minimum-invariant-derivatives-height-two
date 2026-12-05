import FidelityBridge.General
import FidelityBridge.Extra
import FidelityBridge.Audit
import P2.Theorem3

/-!
# Fidelity bridge, part 7: the general questions of A and B, proved

New file (2026-12-03, verification pass `lean-verify/`); no existing file was changed.
From `P2.theorem3 : ∀ p, P2.Theorem3Spec p` and the existing bridge lemmas:

* `A_katzMinQuestion_general_proved`: A's `KatzMinQuestion_general.{0} p`, for every `p`
  (via `A_general_iff`).
* `B_Q_general_proved`: B's `Q_general p`, for prime `p` (via `B_general_iff`; B's statement has
  no primality hypothesis, and for composite `p` it is not covered, see `B_ringHyp_four`).
* `A_katzMinQuestion_W_proved`, `B_Q_proved`: the Witt-vector versions over `W(k)`, `k` perfect of
  characteristic `p` (via `theorem3Spec_imp_A_W`, `theorem3Spec_imp_B_Q`).
* `B_Q_Zp_proved`: B's `Q_Zp` (via `theorem3Spec_imp_B_Q_Zp`).
-/

namespace FidelityBridge

/-- Formalizer A's general question (universe `0`), for every `p`. -/
theorem A_katzMinQuestion_general_proved (p : ℕ) :
    P2FidelityA.KatzMinQuestion_general.{0} p :=
  (A_general_iff p).2 (P2.theorem3 p)

/-- Formalizer B's general question, for prime `p`. -/
theorem B_Q_general_proved (p : ℕ) (hp : p.Prime) : P2FidelityB.Q_general p :=
  (B_general_iff p hp).2 (P2.theorem3 p)

/-- Formalizer A's Witt-vector question (universe `0`). -/
theorem A_katzMinQuestion_W_proved (p : ℕ) [Fact p.Prime] :
    P2FidelityA.KatzMinQuestion_W.{0} p :=
  theorem3Spec_imp_A_W p (P2.theorem3 p)

/-- Formalizer B's Witt-vector question `Q`. -/
theorem B_Q_proved (p : ℕ) [Fact p.Prime] : P2FidelityB.Q p :=
  theorem3Spec_imp_B_Q p (P2.theorem3 p)

/-- Formalizer B's question over `ℤ_[p]`. -/
theorem B_Q_Zp_proved (p : ℕ) [Fact p.Prime] : P2FidelityB.Q_Zp p :=
  theorem3Spec_imp_B_Q_Zp p (P2.theorem3 p)

end FidelityBridge
