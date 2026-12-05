import Mathlib

namespace P2

/-- A(n) = ⌈np/(p²-1)⌉ - 1 for n ≥ 1, as a natural-number quotient (see `A_eq_ceil`). -/
def A (p n : ℕ) : ℕ := (n * p - 1) / (p ^ 2 - 1)

/-- The witness exponent `r(n) ∈ [1, q-1]`, `r(n) ≡ n (mod q-1)`. -/
def rWit (p n : ℕ) : ℕ := (n - 1) % (p ^ 2 - 1) + 1

/-- `j(n) = (n - r(n)) / (q - 1)`. -/
def jIdx (p n : ℕ) : ℕ := (n - rWit p n) / (p ^ 2 - 1)

/-- The unit-law constant `r! / p^{⌊r/p⌋}` (an integer prime to `p` for `r < p²`). -/
def unitConst (p r : ℕ) : ℕ := r.factorial / p ^ (r / p)

/-- Claim 2.4(i): p + A(n - q + 1) = A(n) for n ≥ q, phrased with m = n - q + 1 ≥ 1. -/
theorem A_shift (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    A p (m + (p ^ 2 - 1)) = A p m + p := by
  unfold A
  have hq : 0 < p ^ 2 - 1 := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have h1 : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have : (m + (p ^ 2 - 1)) * p - 1 = (m * p - 1) + p * (p ^ 2 - 1) := by
    rw [add_mul]; rw [mul_comm (p^2-1) p]; omega
  rw [this, Nat.add_mul_div_right _ _ hq]

/-- Claim 2.4(ii), inequality part: A(n) ≤ p + 1 + A(n - q), phrased with n = k + q. -/
theorem A_le_tie (p k : ℕ) (hp : 2 ≤ p) :
    A p (k + p ^ 2) ≤ A p k + p + 1 := by
  unfold A
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  set Q := p ^ 2 - 1 with hQ
  have hQpos : 0 < Q := by omega
  have hp2 : p ^ 2 = Q + 1 := by omega
  rw [hp2]
  -- (k+Q+1)p - 1 = (k p - 1) + pQ + p  (when k p ≥ 1), and p ≤ Q
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, zero_mul, Nat.zero_sub, Nat.zero_div]
    have : (Q + 1) * p - 1 = (p - 1) + p * Q := by
      have : 1 ≤ p := by omega
      rw [add_mul, one_mul, mul_comm]; omega
    rw [this, Nat.add_mul_div_right _ _ hQpos]
    have hpQ : p ≤ Q := by nlinarith
    have : (p - 1) / Q ≤ 1 := by
      apply Nat.div_le_of_le_mul; omega
    omega
  · have h1 : 1 ≤ k * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : (k + (Q + 1)) * p - 1 = ((k * p - 1) + p) + p * Q := by
      rw [add_mul, add_mul, one_mul, mul_comm Q p]; omega
    rw [this, Nat.add_mul_div_right _ _ hQpos]
    have hpQ : p ≤ Q := by nlinarith
    have : (k * p - 1 + p) / Q ≤ (k * p - 1) / Q + 1 := by
      calc (k * p - 1 + p) / Q ≤ (k * p - 1 + Q) / Q := Nat.div_le_div_right (by omega)
        _ = (k * p - 1) / Q + 1 := Nat.add_div_right _ hQpos
    omega

/-! ### Further arithmetic of `A` (Claim 2.4, Key Lemma Step 2) -/

lemma A_zero (p : ℕ) : A p 0 = 0 := by simp [A]

lemma Q_ge (p : ℕ) (hp : 2 ≤ p) : 3 ≤ p ^ 2 - 1 := by
  have : 4 ≤ p ^ 2 := by nlinarith
  omega

lemma A_one (p : ℕ) (hp : 2 ≤ p) : A p 1 = 0 := by
  unfold A
  apply Nat.div_eq_of_lt
  have : p + 1 ≤ p ^ 2 := by nlinarith
  omega

/-- Below `q = p²`, `A(n) = ⌊n/p⌋`. -/
lemma A_lt_q (p n : ℕ) (hp : 2 ≤ p) (hn : n < p ^ 2) : A p n = n / p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [A]
  unfold A
  have hp0 : 0 < p := by omega
  obtain ⟨a, c, hc, rfl⟩ : ∃ a c, c < p ∧ n = a * p + c :=
    ⟨n / p, n % p, Nat.mod_lt _ hp0, (Nat.div_add_mod' n p).symm⟩
  have hdiv : (a * p + c) / p = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hc, zero_add]
  rw [hdiv]
  have ha : a < p := by nlinarith
  have h1 : 1 ≤ (a * p + c) * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsq : 1 ≤ p ^ 2 := by nlinarith
  apply Nat.div_eq_of_lt_le
  · zify [h1, hsq]
    have : (1 : ℤ) ≤ a + c * p := by
      rcases Nat.eq_zero_or_pos a with h | h
      · have : c ≠ 0 := by rintro rfl; simp [h] at hn0
        have : 1 ≤ c * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have : (1 : ℤ) ≤ c * p := by exact_mod_cast this
        omega
      · have : (0 : ℤ) ≤ c * p := by positivity
        omega
    nlinarith
  · zify [h1, hsq]
    have hc' : (c : ℤ) ≤ p - 1 := by omega
    have ha' : (a : ℤ) ≤ p - 1 := by omega
    nlinarith

lemma A_succ_le (p k : ℕ) (hp : 2 ≤ p) : A p (k + 1) ≤ A p k + 1 := by
  unfold A
  have hQ := Q_ge p hp
  have hpQ : p ≤ p ^ 2 - 1 := by
    have : p + 1 ≤ p ^ 2 := by nlinarith
    omega
  calc ((k + 1) * p - 1) / (p ^ 2 - 1) ≤ (k * p - 1 + (p ^ 2 - 1)) / (p ^ 2 - 1) :=
        Nat.div_le_div_right (by rw [add_mul, one_mul]; omega)
    _ = (k * p - 1) / (p ^ 2 - 1) + 1 := Nat.add_div_right _ (by omega)

lemma A_mono (p : ℕ) {k l : ℕ} (h : k ≤ l) : A p k ≤ A p l := by
  unfold A
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _)

lemma A_two_step (p k : ℕ) (hp : 3 ≤ p) : A p (k + 2) ≤ A p k + 1 := by
  unfold A
  have h2p : 2 * p ≤ p ^ 2 - 1 := by
    have : 3 * p ≤ p ^ 2 := by nlinarith
    omega
  calc ((k + 2) * p - 1) / (p ^ 2 - 1) ≤ (k * p - 1 + (p ^ 2 - 1)) / (p ^ 2 - 1) :=
        Nat.div_le_div_right (by rw [add_mul]; omega)
    _ = (k * p - 1) / (p ^ 2 - 1) + 1 := Nat.add_div_right _ (by omega)

/-- Tie characterisation: if `A(m+1) = A(m) + 1` then `r := m % (q-1) + 1` is `1` or divisible
by `p` (equivalently `(m+1) mod (q-1) ∈ T`). -/
lemma tie_r (p m : ℕ) (hp : 2 ≤ p) (htie : A p (m + 1) = A p m + 1) :
    m % (p ^ 2 - 1) = 0 ∨ p ∣ m % (p ^ 2 - 1) + 1 := by
  set Q := p ^ 2 - 1 with hQdef
  have hQ3 : 3 ≤ Q := Q_ge p hp
  have hp2 : p ^ 2 = Q + 1 := by omega
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [zero_add, A_one p hp, A_zero] at htie; omega
    · exact h
  unfold A at htie
  rw [← hQdef] at htie
  have h1 : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set a := m * p - 1 with ha
  have hsucc : (m + 1) * p - 1 = a + p := by rw [add_mul, one_mul]; omega
  rw [hsucc] at htie
  set s := a / Q
  set ρ := a % Q
  have has : a = Q * s + ρ := (Nat.div_add_mod a Q).symm
  have hρ : ρ < Q := Nat.mod_lt _ (by omega)
  have hsplit : (a + p) / Q = s + (ρ + p) / Q := by
    rw [has, add_assoc, Nat.mul_add_div (by omega)]
  rw [hsplit] at htie
  have hρp : Q ≤ ρ + p := by
    by_contra h
    rw [not_le] at h
    rw [Nat.div_eq_of_lt h] at htie; omega
  -- e := Q - ρ - 1 ∈ [0, p-1];  m p + e = Q (s+1)
  set e := Q - ρ - 1 with he
  have hep : e + 1 ≤ p := by omega
  have hmpe : m * p + e = Q * (s + 1) := by
    rw [mul_add, mul_one]; omega
  -- multiply by p: m (Q+1) + e p = Q (s+1) p  ⇒  m + e p = Q ((s+1) p - m)
  have hmul : m * p * p + e * p = Q * (s + 1) * p := by rw [← hmpe]; ring
  have hpp : m * p * p = m * Q + m := by
    rw [mul_assoc, ← sq, hp2]; ring
  set M := (s + 1) * p with hM
  have hM' : m + e * p + m * Q = Q * M := by
    rw [hM, ← mul_assoc]; linarith
  have hmM : m ≤ M := by
    by_contra h; rw [not_le] at h
    have : Q * M < Q * m := Nat.mul_lt_mul_of_pos_left h (by omega)
    nlinarith
  have hfin : m + e * p = Q * (M - m) := by
    rw [Nat.mul_sub]; have := hM'; rw [mul_comm m Q] at this; omega
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · left
    rw [he0, zero_mul, add_zero] at hfin
    rw [hfin, Nat.mul_mod_right]
  · right
    -- m + 1 = Q (M - m - 1) + p (p - e)
    have hMm : 1 ≤ M - m := by
      rcases Nat.eq_zero_or_pos (M - m) with h | h
      · rw [h, mul_zero] at hfin; omega
      · exact h
    have hlt : p * (p - e) < Q := by
      have : p * (p - e) ≤ p * (p - 1) := Nat.mul_le_mul_left _ (by omega)
      have : p * (p - 1) = p ^ 2 - p := by rw [Nat.mul_sub, mul_one, sq]
      omega
    have hpe1 : 1 ≤ p * (p - e) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    have hpe : p * (p - e) + e * p = Q + 1 := by
      rw [Nat.mul_sub, ← sq, hp2, mul_comm e p]
      have : p * e ≤ Q + 1 := by rw [← hp2, sq]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨K, hK⟩ : ∃ K, M - m = K + 1 := ⟨M - m - 1, by omega⟩
    have hQK : Q * (M - m) = Q * K + Q := by rw [hK]; ring
    have hm1 : m = (p * (p - e) - 1) + Q * (M - m - 1) := by
      rw [show M - m - 1 = K by omega]; omega
    rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.sub_add_cancel hpe1]
    exact Dvd.intro _ rfl

end P2
