import FidelityBridge.Hyp
import P2FidelityB.Sanity

/-!
# Fidelity bridge, part 3: the general statements

* `A_general_iff`: `P2FidelityA.KatzMinQuestion_general.{0} p ↔ P2.Theorem3Spec p`, for **every**
  `p` (both are vacuous for non-prime `p`: A puts `p.Prime` inside `HeightTwoSetting`, we put it
  in front).
* `B_general_imp`: `P2FidelityB.Q_general p → P2.Theorem3Spec p`, for every `p`;
  `imp_B_general`: the converse for prime `p`. B's `Q_general` has **no primality hypothesis**, so
  for composite `p` it is a different statement (its ring hypotheses are satisfiable, e.g. by
  `ℤ_[2]` at `p = 4`, see `B_ringHyp_four`), while ours and A's are vacuously true.
* `A_general_iff_B_general`: the two agree for prime `p`.
-/

open PowerSeries

noncomputable section

namespace FidelityBridge

theorem A_general_iff (p : ℕ) :
    P2FidelityA.KatzMinQuestion_general.{0} p ↔ P2.Theorem3Spec p := by
  constructor
  · intro h hp R _ hloc htf hpR F _ hH2 hAq
    have hS : P2FidelityA.HeightTwoSetting p F :=
      ⟨hp, ⟨(isZpLocal_iff_A p hp).1 hloc, htf⟩, (span_ne_top_iff p).2 hpR, inferInstance,
        (Hh_iff_H2 p F).2 hH2, (coeffUnitModP_iff p F).2 hAq⟩
    exact (mainStatement_iff_A p hp.two_le F).2 (h R F hS)
  · intro h R _ F hS n hn
    haveI := hS.comm
    have hp := hS.prime
    exact (mainStatement_iff_A p hp.two_le F).1
      (h hp R ((isZpLocal_iff_A p hp).2 hS.ring.natCast_isUnit) hS.ring.p_nonZeroDivisor
        ((span_ne_top_iff p).1 hS.pR_ne_top) F ((Hh_iff_H2 p F).1 hS.H2)
        ((coeffUnitModP_iff p F).1 hS.exactHeight)) n hn

theorem B_general_imp (p : ℕ) : P2FidelityB.Q_general p → P2.Theorem3Spec p := by
  intro h hp R _ hloc htf hpR F _ hH2 hAq
  exact (mainStatement_iff_B p hp.two_le hpR F).2
    (h R ((ringHyps_iff_B p hp).1 ⟨hloc, htf, hpR⟩) F ((B_H2_iff p F).2 hH2)
      ((exactHeight2_iff p F).2 hAq))

theorem imp_B_general (p : ℕ) (hp : p.Prime) : P2.Theorem3Spec p → P2FidelityB.Q_general p := by
  intro h R _ hR F _ hH2 hE
  obtain ⟨hloc, htf, hpR⟩ := (ringHyps_iff_B p hp).2 hR
  exact (mainStatement_iff_B p hp.two_le hpR F).1
    (h hp R hloc htf hpR F ((B_H2_iff p F).1 hH2) ((exactHeight2_iff p F).1 hE))

theorem B_general_iff (p : ℕ) (hp : p.Prime) : P2FidelityB.Q_general p ↔ P2.Theorem3Spec p :=
  ⟨B_general_imp p, imp_B_general p hp⟩

theorem A_general_iff_B_general (p : ℕ) (hp : p.Prime) :
    P2FidelityA.KatzMinQuestion_general.{0} p ↔ P2FidelityB.Q_general p :=
  (A_general_iff p).trans (B_general_iff p hp).symm

/-- The quantified families agree: `∀ p` of each. -/
theorem forall_general_iff :
    ((∀ p, P2FidelityA.KatzMinQuestion_general.{0} p) ↔ ∀ p, P2.Theorem3Spec p) ∧
      ((∀ p, p.Prime → P2FidelityB.Q_general p) ↔ ∀ p, P2.Theorem3Spec p) :=
  ⟨forall_congr' A_general_iff,
    ⟨fun h p hp => B_general_imp p (h p hp) hp,
     fun h p hp => imp_B_general p hp (h p)⟩⟩

/-- Our and A's general statements are vacuous at non-prime `p`. -/
theorem theorem3Spec_of_not_prime (p : ℕ) (hp : ¬ p.Prime) : P2.Theorem3Spec p :=
  fun h => absurd h hp

/-- B's `Q_general` has no primality hypothesis, and its ring hypotheses are satisfiable at the
composite `p = 4` (by `ℤ_[2]`): so `Q_general 4` is not vacuous at the level of rings, whereas
`P2.Theorem3Spec 4` and `KatzMinQuestion_general 4` are trivially true. -/
theorem B_ringHyp_four : P2FidelityB.PTorsionFreeZpAlg 4 ℤ_[2] where
  inv_coprime m hm := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 4) hm
  nzd x hx := by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h (by norm_num)
    · exact h
  not_unit h := by
    have hd : ((2 : ℕ) : ℤ_[2]) ∣ ((4 : ℕ) : ℤ_[2]) := ⟨2, by push_cast; norm_num⟩
    exact (P2FidelityB.ptf_padicInt 2).not_unit (isUnit_of_dvd_unit hd h)

end FidelityBridge
