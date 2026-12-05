import P2FidelityA.Defs
import P2FidelityB.Question
import P2

/-!
# Fidelity bridge, part 1: the normalisations agree

Three independent formalizations of the same question:
* ours, `P2.*` (lean-p2: `invV`, `invD`, `ExactMin`, `MainStatement`, `H2`, `AqUnitModP`,
  `IsZpLocal`, `Theorem3Spec`);
* formalizer A, `P2FidelityA.*` (`invDeriv`, `vp`, `LowerBound`, `Attained`, `MinIsKatzA`,
  `Hh`, `CoeffUnitModP`, `HeightTwoSetting`, `katzA`);
* formalizer B, `P2FidelityB.*` (`invDer`, `minVal`, `ExactMinAt`, `H2`, `ExactHeight2`,
  `PTorsionFreeZpAlg`, `a2`).

This file proves that the three normalisations of each ingredient agree.
-/

open PowerSeries

noncomputable section

namespace FidelityBridge

variable {R : Type*} [CommRing R]

/-! ## The invariant derivation `D = ∂₂F(t,0) d/dt` -/

theorem A_invVec_eq (F : FormalGroup R) : P2FidelityA.invVec F = P2.invV F := rfl

theorem B_invVec_eq (F : FormalGroup R) : P2FidelityB.invVec F = P2.invV F := rfl

theorem A_invDeriv_eq (F : FormalGroup R) : P2FidelityA.invDeriv F = ⇑(P2.invD F) := by
  funext g
  simp [P2FidelityA.invDeriv, P2.invD, A_invVec_eq]

theorem B_invDer_eq (F : FormalGroup R) : P2FidelityB.invDer F = ⇑(P2.invD F) := by
  funext g
  simp [P2FidelityB.invDer, P2.invD, B_invVec_eq]

theorem A_invDeriv_eq_B (F : FormalGroup R) : P2FidelityA.invDeriv F = P2FidelityB.invDer F :=
  rfl

theorem A_katzNumber_eq (F : FormalGroup R) (n : ℕ) (f : PowerSeries R) :
    P2FidelityA.katzNumber F n f = constantCoeff ((⇑(P2.invD F))^[n] f) := by
  rw [P2FidelityA.katzNumber, A_invDeriv_eq]

theorem B_derivAtZero_eq (F : FormalGroup R) (n : ℕ) (f : PowerSeries R) :
    P2FidelityB.derivAtZero F n f = constantCoeff ((⇑(P2.invD F))^[n] f) := by
  rw [P2FidelityB.derivAtZero, B_invDer_eq]

/-! ## The valuation: `emultiplicity` vs divisibility

These hold in every commutative ring: no torsion-freeness or non-unit hypothesis is needed. -/

theorem A_vp_eq_B (p : ℕ) (x : R) : P2FidelityA.vp p x = P2FidelityB.vp p x := rfl

theorem A_vp_eq_ordP (p : ℕ) (x : R) : P2FidelityA.vp p x = P2.ordP p x := rfl

theorem le_vp_iff (p m : ℕ) (x : R) : (m : ℕ∞) ≤ P2FidelityA.vp p x ↔ (p : R) ^ m ∣ x :=
  pow_dvd_iff_le_emultiplicity.symm

theorem vp_eq_iff (p m : ℕ) (x : R) :
    P2FidelityA.vp p x = m ↔ (p : R) ^ m ∣ x ∧ ¬ (p : R) ^ (m + 1) ∣ x :=
  emultiplicity_eq_coe

/-! ## The exponent: `katzA` (A), `a2` (B), `P2.A` (ours) -/

/-- The truncated floor sum `Σ_{r<N} ⌊n/p^{2r+1}⌋`. -/
def floorSum (p N n : ℕ) : ℕ := ∑ r ∈ Finset.range N, n / p ^ (2 * r + 1)

theorem floorSum_succ (p N n : ℕ) :
    floorSum p (N + 1) n = n / p + floorSum p N (n / p ^ 2) := by
  simp only [floorSum]
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    ring

theorem floorSum_zero_right (p N : ℕ) : floorSum p N 0 = 0 := by simp [floorSum]

/-- `Σ_{r<N} ⌊n/p^{2r+1}⌋ · (p² − 1) < n p` for `n ≥ 1`. -/
theorem floorSum_mul_lt (p : ℕ) (hp : 2 ≤ p) :
    ∀ N n, 1 ≤ n → floorSum p N n * (p ^ 2 - 1) < n * p := by
  intro N
  induction N with
  | zero =>
    intro n hn
    simp only [floorSum, Finset.range_zero, Finset.sum_empty, zero_mul]
    exact Nat.mul_pos (by omega) (by omega)
  | succ N ih =>
    intro n hn
    rw [floorSum_succ]
    set a := n / p with ha
    set m := n / p ^ 2 with hm
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    set Q := p ^ 2 - 1 with hQ
    have hQp : Q + 1 = p ^ 2 := by omega
    have hap : a * p ≤ n := Nat.div_mul_le_self n p
    have hma : m = a / p := by rw [hm, ha, Nat.div_div_eq_div_mul, sq]
    have hmp : m * p ≤ a := by rw [hma]; exact Nat.div_mul_le_self a p
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, floorSum_zero_right, add_zero]
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · rw [ha0, zero_mul]; exact Nat.mul_pos (by omega) (by omega)
      · have : a * Q < a * (Q + 1) := by nlinarith
        calc a * Q < a * (Q + 1) := this
          _ = a * p * p := by rw [hQp]; ring
          _ ≤ n * p := Nat.mul_le_mul_right _ hap
    · have h := ih m hpos
      calc (a + floorSum p N m) * Q = a * Q + floorSum p N m * Q := by ring
        _ < a * Q + m * p := by omega
        _ ≤ a * Q + a := by omega
        _ = a * p * p := by rw [← mul_add_one, hQp]; ring
        _ ≤ n * p := Nat.mul_le_mul_right _ hap

theorem E2_le_A (p n : ℕ) (hp : 2 ≤ p) : P2FidelityB.E2 p n ≤ P2.A p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P2FidelityB.E2]
  have h := floorSum_mul_lt p hp (n + 1) n hn
  change P2FidelityB.E2 p n * (p ^ 2 - 1) < n * p at h
  rw [P2.A, Nat.le_div_iff_mul_le (by have := P2.Q_ge p hp; omega)]
  omega

theorem A_eq_B_E2 (p : ℕ) : P2FidelityA.E2 p = P2FidelityB.E2 p := rfl

/-- The rational ceiling expression of A and B equals our `P2.A` (as an integer), for `n ≥ 1`. -/
theorem ceil_sub_one_eq_A (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ⌈((n : ℚ) * p) / ((p : ℚ) ^ 2 - 1)⌉ - 1 = (P2.A p n : ℤ) := by
  rw [P2.A_eq_ceil p n hp hn]
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub hp2]
  rfl

/-- `katzA = P2.A` at every `n` (for `p ≥ 2`). -/
theorem katzA_eq_A (p n : ℕ) (hp : 2 ≤ p) : P2FidelityA.katzA p n = P2.A p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P2FidelityA.katzA, P2.A_zero]
  · rw [P2FidelityA.katzA, ceil_sub_one_eq_A p n hp hn, Int.toNat_natCast]

/-- `a2 = P2.A` at every `n` (for `p ≥ 2`): the floor-sum term of Theorem B is dominated. -/
theorem a2_eq_A (p n : ℕ) (hp : 2 ≤ p) : P2FidelityB.a2 p n = P2.A p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [P2FidelityB.a2, P2FidelityB.E2, P2.A_zero]
  · rw [P2FidelityB.a2, ceil_sub_one_eq_A p n hp hn]
    have := E2_le_A p n hp
    rw [max_eq_right (a := ((P2FidelityB.E2 p n : ℕ) : ℤ)) (b := ((P2.A p n : ℕ) : ℤ))
      (by exact_mod_cast this), max_eq_left (a := ((P2.A p n : ℕ) : ℤ)) (b := 0) (by positivity),
      Int.toNat_natCast]

theorem a2Source_eq_A (p n : ℕ) (hp : 2 ≤ p) : P2FidelityA.a2Source p n = P2.A p n := by
  rw [P2FidelityA.a2Source, katzA_eq_A p n hp, A_eq_B_E2]
  exact max_eq_right (E2_le_A p n hp)

/-! ## The exact-minimum predicates -/

/-- Our divisibility formulation at a single order `n` (the body of `P2.ExactMin`). -/
def DivExact (p : ℕ) (F : FormalGroup R) (n : ℕ) : Prop :=
  (∀ f : PowerSeries R, (p : R) ^ P2.A p n ∣ constantCoeff ((⇑(P2.invD F))^[n] f)) ∧
    ∃ f : PowerSeries R, ¬ (p : R) ^ (P2.A p n + 1) ∣ constantCoeff ((⇑(P2.invD F))^[n] f)

theorem mainStatement_iff_divExact (p : ℕ) (F : FormalGroup R) :
    P2.MainStatement p F ↔ ∀ n ≥ 1, DivExact p F n := Iff.rfl

/-- A's `MinIsKatzA` (lower bound ∧ attainment, `emultiplicity`-valued) is our divisibility
formulation at order `n`. -/
theorem minIsKatzA_iff (p : ℕ) (hp : 2 ≤ p) (F : FormalGroup R) (n : ℕ) :
    P2FidelityA.MinIsKatzA p F n ↔ DivExact p F n := by
  simp only [P2FidelityA.MinIsKatzA, P2FidelityA.LowerBound, P2FidelityA.Attained, DivExact,
    katzA_eq_A p n hp, A_katzNumber_eq, le_vp_iff, vp_eq_iff]
  constructor
  · rintro ⟨h1, f, -, hf⟩; exact ⟨h1, f, hf⟩
  · rintro ⟨h1, f, hf⟩; exact ⟨h1, f, h1 f, hf⟩

/-- B's `ExactMinAt` (`minVal = a2`, an infimum in `ℕ∞`) is our divisibility formulation at
order `n`. -/
theorem exactMinAt_iff (p : ℕ) (hp : 2 ≤ p) (F : FormalGroup R) (n : ℕ) :
    P2FidelityB.ExactMinAt p F n ↔ DivExact p F n := by
  rw [P2FidelityB.exactMinAt_iff]
  simp only [P2FidelityB.ExactMinAt', DivExact, a2_eq_A p n hp, B_derivAtZero_eq]
  simp only [← A_vp_eq_B, le_vp_iff, vp_eq_iff]
  constructor
  · rintro ⟨h1, f, -, hf⟩; exact ⟨h1, f, hf⟩
  · rintro ⟨h1, f, hf⟩; exact ⟨h1, f, h1 f, hf⟩

/-- B's `minVal` is the infimum; at order `0` it is `0` exactly when `p` is not a unit. -/
theorem divExact_zero_iff (p : ℕ) (F : FormalGroup R) :
    DivExact p F 0 ↔ ¬ IsUnit (p : R) := by
  simp only [DivExact, P2.A_zero, pow_zero, one_dvd, implies_true, true_and, zero_add, pow_one,
    Function.iterate_zero, id]
  constructor
  · rintro ⟨f, hf⟩ hu
    exact hf (hu.dvd)
  · intro h
    exact ⟨1, by simpa using fun hd => h (isUnit_of_dvd_one hd)⟩

/-- Our `MainStatement` is A's per-law conclusion `∀ n ≥ 1, MinIsKatzA`. -/
theorem mainStatement_iff_A (p : ℕ) (hp : 2 ≤ p) (F : FormalGroup R) :
    P2.MainStatement p F ↔ ∀ n ≥ 1, P2FidelityA.MinIsKatzA p F n := by
  simp only [mainStatement_iff_divExact, minIsKatzA_iff p hp]

/-- Our `MainStatement` is B's per-law conclusion `∀ n, ExactMinAt`, given `¬ IsUnit p`
(B also quantifies over `n = 0`, where the statement is exactly `¬ IsUnit p`). -/
theorem mainStatement_iff_B (p : ℕ) (hp : 2 ≤ p) (hpR : ¬ IsUnit (p : R)) (F : FormalGroup R) :
    P2.MainStatement p F ↔ ∀ n, P2FidelityB.ExactMinAt p F n := by
  simp only [mainStatement_iff_divExact, exactMinAt_iff p hp]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (divExact_zero_iff p F).2 hpR
    · exact h n hn
  · intro h n _; exact h n

end FidelityBridge
