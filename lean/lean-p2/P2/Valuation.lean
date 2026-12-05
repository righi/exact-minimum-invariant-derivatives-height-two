import Mathlib

open PowerSeries

/-!
# Valuation layer

`PDiv p k g` (all coefficients in `p^k R`), units modulo `p`, cancellation of powers of `p` in a
`p`-torsion-free ring, `ordP` via `emultiplicity`, and Legendre's formula below `p²`.
-/

namespace P2

variable {R : Type*} [CommRing R]

/-- Every coefficient of `g` is divisible by `p^k`, i.e. `g ∈ p^k R⟦t⟧`. -/
def PDiv (p : ℕ) (k : ℕ) (g : PowerSeries R) : Prop := ∀ m, (p : R) ^ k ∣ coeff m g

lemma PDiv.add {p k : ℕ} {f g : PowerSeries R} (hf : PDiv p k f) (hg : PDiv p k g) :
    PDiv p k (f + g) := fun m => by simpa using dvd_add (hf m) (hg m)

lemma PDiv.smul_pow {p k j : ℕ} {f : PowerSeries R} (c : R) (hf : PDiv p k f) :
    PDiv p (j + k) (((p : R) ^ j * c) • f) := fun m => by
  rw [coeff_smul, smul_eq_mul, pow_add]
  obtain ⟨a, ha⟩ := hf m
  exact ⟨c * a, by rw [ha]; ring⟩

lemma PDiv.mono {p k k' : ℕ} {f : PowerSeries R} (h : k' ≤ k) (hf : PDiv p k f) : PDiv p k' f :=
  fun m => (pow_dvd_pow _ h).trans (hf m)


lemma PDiv.exists_smul {p k : ℕ} {g : PowerSeries R} (h : PDiv p k g) :
    ∃ g' : PowerSeries R, g = ((p : R) ^ k) • g' := by
  choose c hc using h
  exact ⟨PowerSeries.mk c, by ext m; simp [hc m]⟩

lemma PDiv.of_smul (p k : ℕ) (g : PowerSeries R) : PDiv p k (((p : R) ^ k) • g) := fun m => by
  simp

lemma PDiv.constantCoeff {p k : ℕ} {g : PowerSeries R} (h : PDiv p k g) :
    (p : R) ^ k ∣ PowerSeries.constantCoeff g := by
  simpa using h 0

/-- `u` is a unit modulo `p`. -/
def UnitModP (p : ℕ) (u : R) : Prop := ∃ b : R, (p : R) ∣ u * b - 1

lemma UnitModP.mul {p : ℕ} {u u' : R} (hu : UnitModP p u) (hu' : UnitModP p u') :
    UnitModP p (u * u') := by
  obtain ⟨b, x, hx⟩ := hu
  obtain ⟨b', x', hx'⟩ := hu'
  exact ⟨b * b', x * (u' * b') + x', by linear_combination (u' * b') * hx + hx'⟩

lemma UnitModP.add_mul {p : ℕ} {u : R} (hu : UnitModP p u) (y : R) :
    UnitModP p (u + p * y) := by
  obtain ⟨b, x, hx⟩ := hu
  exact ⟨b, x + y * b, by linear_combination hx⟩

lemma UnitModP.not_dvd {p : ℕ} (hpR : ¬ IsUnit (p : R)) {u : R} (hu : UnitModP p u) :
    ¬ (p : R) ∣ u := by
  rintro ⟨y, rfl⟩
  obtain ⟨b, x, hx⟩ := hu
  exact hpR (IsUnit.of_mul_eq_one (y * b - x) (by linear_combination hx))

lemma pow_mul_cancel {p : ℕ} (htf : ∀ x : R, (p : R) * x = 0 → x = 0) (k : ℕ) {a b : R}
    (h : (p : R) ^ k * a = (p : R) ^ k * b) : a = b := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    have : (p : R) * ((p : R) ^ k * a - (p : R) ^ k * b) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp (htf _ this)

lemma not_pow_succ_dvd {p : ℕ} (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hpR : ¬ IsUnit (p : R)) {u : R} (hu : UnitModP p u) (k : ℕ) :
    ¬ (p : R) ^ (k + 1) ∣ (p : R) ^ k * u := by
  rintro ⟨y, hy⟩
  apply hu.not_dvd hpR
  exact ⟨y, pow_mul_cancel htf k (by rw [hy]; ring)⟩

/-- ord_p of an element of R: `sup {k | x ∈ p^k R}` (as `emultiplicity`, valued in `ℕ∞`). -/
noncomputable def ordP (p : ℕ) (x : R) : ℕ∞ := emultiplicity (p : R) x

lemma le_ordP_iff {p : ℕ} {x : R} {k : ℕ} : (k : ℕ∞) ≤ ordP p x ↔ (p : R) ^ k ∣ x :=
  pow_dvd_iff_le_emultiplicity.symm

lemma ordP_eq_iff {p : ℕ} {x : R} {k : ℕ} :
    ordP p x = k ↔ (p : R) ^ k ∣ x ∧ ¬ (p : R) ^ (k + 1) ∣ x :=
  emultiplicity_eq_coe

lemma ordP_pow_mul {p : ℕ} (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hpR : ¬ IsUnit (p : R)) {u : R} (hu : UnitModP p u) (k : ℕ) :
    ordP p ((p : R) ^ k * u) = k :=
  ordP_eq_iff.mpr ⟨dvd_mul_right _ _, not_pow_succ_dvd htf hpR hu k⟩

/-- An integer prime to `p` is a unit modulo `p` in any ring. -/
lemma natCast_unitModP {p : ℕ} (hp : p.Prime) {c : ℕ} (hc : ¬ p ∣ c) : UnitModP p (c : R) := by
  have hcop : IsCoprime (c : ℤ) (p : ℤ) :=
    Nat.Coprime.isCoprime ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc)))
  obtain ⟨x, y, hxy⟩ := hcop
  refine ⟨(x : R), -(y : R), ?_⟩
  have := congrArg (Int.cast : ℤ → R) hxy
  push_cast at this
  linear_combination this

/-- Legendre below `p²`: `n! = p^⌊n/p⌋ · c` with `p ∤ c`. -/
lemma factorial_small {p n : ℕ} (hp : p.Prime) (hn : n < p ^ 2) :
    ∃ c : ℕ, n.factorial = p ^ (n / p) * c ∧ ¬ p ∣ c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨1, by simp, hp.not_dvd_one⟩
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hn
  have h := hp.emultiplicity_factorial hlog
  rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, pow_one] at h
  obtain ⟨⟨c, hc⟩, hnot⟩ := emultiplicity_eq_coe.mp h
  refine ⟨c, hc, fun ⟨d, hd⟩ => hnot ⟨d, by rw [hc, hd, pow_succ]; ring⟩⟩

end P2
