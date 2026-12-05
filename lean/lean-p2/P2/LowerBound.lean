import P2.Arith
import P2.Valuation

open PowerSeries

namespace P2

variable {R : Type*} [CommRing R]

/-- Abstract Lemma 2.3 (Alderliefste Prop. 3.1 at height 2): from the base range and the
operator identity `D^q = p^p u₀ D + p^{p+1} w Δ`, `Dⁿ R⟦t⟧ ⊆ p^{A(n)} R⟦t⟧`. -/
theorem lower_bound (p : ℕ) (hp : 2 ≤ p) (D Δ : Module.End R (PowerSeries R))
    (hcomm : Commute D Δ) (u₀ w : R)
    (hbase : ∀ n < p ^ 2, ∀ f, PDiv p (A p n) ((D ^ n) f))
    (hid : ∀ f, (D ^ (p ^ 2)) f = ((p : R) ^ p * u₀) • D f + ((p : R) ^ (p + 1) * w) • Δ f) :
    ∀ n f, PDiv p (A p n) ((D ^ n) f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f
    by_cases hn : n < p ^ 2
    · exact hbase n hn f
    obtain ⟨k, rfl⟩ : ∃ k, n = k + p ^ 2 := ⟨n - p ^ 2, by omega⟩
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    have hsplit : (D ^ (k + p ^ 2)) f =
        ((p : R) ^ p * u₀) • (D ^ (k + 1)) f + ((p : R) ^ (p + 1) * w) • (D ^ k) (Δ f) := by
      have e1 : (D ^ (k + p ^ 2)) f = (D ^ (p ^ 2)) ((D ^ k) f) := by
        rw [add_comm, pow_add, mul_apply_eq_comp]
      have e2 : D ((D ^ k) f) = (D ^ (k + 1)) f := by
        rw [pow_succ', mul_apply_eq_comp]
      have e3 : Δ ((D ^ k) f) = (D ^ k) (Δ f) := by
        rw [← mul_apply_eq_comp, ← (hcomm.pow_left k).eq, mul_apply_eq_comp]
      rw [e1, hid, e2, e3]
    rw [hsplit]
    refine PDiv.add ?_ ?_
    · have h := (ih (k + 1) (by omega) f).smul_pow (j := p) u₀
      have hA : A p (k + p ^ 2) = p + A p (k + 1) := by
        have := A_shift p (k + 1) hp (by omega)
        rw [show k + 1 + (p ^ 2 - 1) = k + p ^ 2 by omega] at this
        omega
      rw [hA]; exact h
    · have h := (ih k (by omega) (Δ f)).smul_pow (j := p + 1) w
      exact h.mono (by have := A_le_tie p k hp; omega)

end P2
