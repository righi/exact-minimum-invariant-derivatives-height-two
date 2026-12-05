import P2.Statements.Basic
import P2.Operator

/-!
# Theorem 1 (Honda) reduced to the Stage 2 data

`HondaKatzData p R` packages exactly what Stage 2 must construct for Honda's `G₂` over `R`:
the Katz operator `Δ = Δ_q` (an `R`-linear operator on `R⟦t⟧` commuting with `D`, killing `1`),
`Δ_n = Dⁿ/n!` integrality for `n < q`, and Lemma 2.1 in the form `D^q = -w p^p D + w p^{p+1} Δ_q`
with `w = q!/p^{p+1} ≡ 1 (mod p)` (Lemma 2.2).

Here we prove the Mathlib-only part (I5) — `v = 1/ℓ'` has `v(0) = 1` and `v ≡ 1 mod p` — and the
implication `HondaKatzData → Theorem 1`.  **`HondaKatzData` itself is not proved here.**
-/

open PowerSeries

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

open scoped Classical in
lemma coeff_hondaLogDeriv (p m : ℕ) :
    coeff m (hondaLogDeriv p R) =
      if h : ∃ k, m + 1 = (p ^ 2) ^ k then (p : R) ^ Nat.find h else 0 := by
  unfold hondaLogDeriv; rw [coeff_mk]

lemma constantCoeff_hondaLogDeriv (p : ℕ) : constantCoeff (hondaLogDeriv p R) = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hondaLogDeriv]
  split_ifs with h
  · rw [(Nat.find_eq_zero h).mpr (by simp), pow_zero]
  · exact absurd ⟨0, by simp⟩ h

/-- (I5), first half: `ℓ' ∈ 1 + pR⟦t⟧`. -/
lemma pdiv_hondaLogDeriv_sub_one (p : ℕ) : PDiv p 1 (hondaLogDeriv p R - 1) := by
  classical
  intro m
  rw [map_sub, coeff_hondaLogDeriv, coeff_one, pow_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : ∃ k, 0 + 1 = (p ^ 2) ^ k := ⟨0, by simp⟩
    have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by simp)
    simp [h, h0]
  · rw [show (if m = 0 then (1 : R) else 0) = 0 by simp [show m ≠ 0 by omega], sub_zero]
    split_ifs with h
    · have hk : Nat.find h ≠ 0 := by
        intro h0
        have := Nat.find_spec h
        rw [h0, pow_zero] at this; omega
      exact dvd_pow_self _ hk
    · exact dvd_zero _

lemma constantCoeff_hondaV (p : ℕ) : constantCoeff (hondaV p R) = 1 := by
  simp [hondaV]

/-- (I5): `v = 1/ℓ' ∈ 1 + pR⟦t⟧`. -/
lemma pdiv_hondaV_sub_one (p : ℕ) : PDiv p 1 (hondaV p R - 1) := by
  obtain ⟨β, hβ⟩ := (pdiv_hondaLogDeriv_sub_one (R := R) p).exists_smul
  have hinv : hondaV p R * hondaLogDeriv p R = 1 := by
    unfold hondaV
    rw [mul_comm]
    exact mul_invOfUnit _ _ (by rw [constantCoeff_hondaLogDeriv]; simp)
  have : hondaV p R - 1 = ((p : R) ^ 1) • (-(hondaV p R * β)) := by
    rw [smul_neg, ← mul_smul_comm, ← hβ]; linear_combination hinv
  rw [this]; exact PDiv.of_smul _ _ _

/-- The data Stage 2 must supply for Honda's `G₂` over `R` (Katz's `Δ_q`, Lemmas 2.1–2.2). -/
def HondaKatzData (p : ℕ) (R : Type*) [CommRing R] : Prop :=
  ∃ (Δ : Module.End R (PowerSeries R)) (w : R),
    Commute (Dop (hondaV p R)) Δ ∧ Δ 1 = 0 ∧ (p : R) ∣ w - 1 ∧
    (∀ n < p ^ 2, ∀ f, ∃ g, (Dop (hondaV p R) ^ n) f = (n.factorial : R) • g) ∧
    (∀ f, (Dop (hondaV p R) ^ (p ^ 2)) f =
      ((p : R) ^ p * (-w)) • Dop (hondaV p R) f + ((p : R) ^ (p + 1) * w) • Δ f)

/-- **Theorem 1 from the Stage 2 data.** -/
theorem theorem1Honda_of_katzData (p : ℕ) (hp : p.Prime) (R : Type) [CommRing R]
    (htf : ∀ x : R, (p : R) * x = 0 → x = 0) (hpR : ¬ IsUnit (p : R))
    (hK : HondaKatzData p R) :
    let D : PowerSeries R → PowerSeries R := ⇑(hondaV p R • PowerSeries.derivative (R := R))
    ∀ n ≥ 1, (∀ f : PowerSeries R, (p : R) ^ A p n ∣ constantCoeff (D^[n] f)) ∧
      ¬ (p : R) ^ (A p n + 1) ∣ constantCoeff (D^[n] (X ^ rWit p n)) ∧
      ∃ U : R, constantCoeff (D^[n] (X ^ rWit p n)) = (p : R) ^ A p n * U ∧
        (p : R) ∣ U - (-1) ^ jIdx p n * (unitConst p (rWit p n) : R) := by
  intro D n hn
  obtain ⟨Δ, w, hcomm, hΔ1, hw, hbase, hid⟩ := hK
  have hu₀ : UnitModP p (-w) := by
    obtain ⟨z, hz⟩ := hw
    exact ⟨-1, z, by linear_combination hz⟩
  have hiter : ∀ f, D^[n] f = (Dop (hondaV p R) ^ n) f := fun f => by
    rw [pow_apply_eq_iterate]; rfl
  obtain ⟨hlow, hnot⟩ := operator_theorem p hp htf hpR (hondaV p R) (constantCoeff_hondaV p)
    (pdiv_hondaV_sub_one p) Δ hcomm hΔ1 (-w) w hu₀ hbase hid n hn
  obtain ⟨U, hU, -, hUc⟩ := attainment p hp (hondaV p R) (constantCoeff_hondaV p)
    (pdiv_hondaV_sub_one p) Δ hcomm hΔ1 (-w) w hu₀ hbase hid n hn
  refine ⟨fun f => by rw [hiter]; exact hlow f, by rw [hiter]; exact hnot,
    U, by rw [hiter]; exact hU, ?_⟩
  have h1 : (p : R) ∣ (-w) ^ jIdx p n - (-1) ^ jIdx p n :=
    (show (p : R) ∣ -w - -1 from by
      obtain ⟨z, hz⟩ := hw; exact ⟨-z, by linear_combination -hz⟩).trans
      (sub_dvd_pow_sub_pow _ _ _)
  have := dvd_add hUc (dvd_mul_of_dvd_left h1 (unitConst p (rWit p n) : R))
  convert this using 1; ring

/-- `Theorem1HondaSpec` follows from the Stage 2 data for every `R`. -/
theorem theorem1HondaSpec_of_katzData (p : ℕ)
    (hK : p.Prime → ∀ (R : Type) [CommRing R], IsZpLocal p R → (∀ x : R, (p : R) * x = 0 → x = 0) →
      HondaKatzData p R) :
    Theorem1HondaSpec p := by
  intro hp R _ hloc htf hpR
  exact theorem1Honda_of_katzData p hp R htf hpR (hK hp R hloc htf)

end P2
