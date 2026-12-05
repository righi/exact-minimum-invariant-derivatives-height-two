import P2.LowerBound
import P2.Diag

/-!
# Abstract operator theorem ("Theorem O")

**This is an abstract lemma, not the paper's theorem.**  The hypotheses (an `R`-linear `Δ`
commuting with `D = v·d/dt`, `Δ 1 = 0`, the base range, and the operator identity
`D^q = p^p u₀ D + p^{p+1} w Δ`) carry all of the formal-group input (Katz translation operators,
integrality of the formal group law).  Instantiating them for an actual formal group is Stage 2.

Given those hypotheses we prove, for every `n ≥ 1`:
* lower bound: `p^{A(n)} ∣ (Dⁿ f)(0)` for every `f ∈ R⟦t⟧` (Lemma 2.3);
* attainment: `(Dⁿ t^{r(n)})(0) = p^{A(n)} U(n)` with `U(n)` a unit mod `p`
  (Key Lemma 3.1 + the induction of §4), hence `¬ p^{A(n)+1} ∣ (Dⁿ t^{r(n)})(0)`;
* consequently `⨅ f, ord_p (Dⁿ f)(0) = A(n)`.
-/

open PowerSeries

noncomputable section

namespace P2

variable {R : Type*} [CommRing R]

/-- `D = v · d/dt` as an `R`-linear endomorphism of `R⟦t⟧`. -/
abbrev Dop (v : PowerSeries R) : Module.End R (PowerSeries R) :=
  (v • derivative (R := R) : Module.End R (PowerSeries R))

lemma Dop_apply (v f : PowerSeries R) : Dop v f = v * derivative (R := R) f := rfl

lemma natCast_smul_eq_mul (p : ℕ) (f : PowerSeries R) : (p : R) • f = (p : PowerSeries R) * f := by
  rw [smul_eq_C_mul, map_natCast]

lemma constantCoeff_smul' (a : R) (f : PowerSeries R) :
    constantCoeff (a • f) = a * constantCoeff f := by
  simp

section KeyLemma

variable (p : ℕ) (hp : p.Prime) (v : PowerSeries R) (hv : PDiv p 1 (v - 1))
  (Δ : Module.End R (PowerSeries R)) (hcomm : Commute (Dop v) Δ) (hΔ1 : Δ 1 = 0)
  (hLB : ∀ n f, PDiv p (A p n) ((Dop v ^ n) f))
include hp hv hcomm hΔ1 hLB

omit hp hcomm hLB in
/-- Step 1 of the Key Lemma: for `r = 1` or `p ∣ r`, `Δ (D t^r) ∈ p R⟦t⟧`. -/
lemma keyLemma_step1 (r : ℕ) (hr : r = 1 ∨ p ∣ r) :
    ∃ g : PowerSeries R, Δ (Dop v (X ^ r)) = (p : R) • g := by
  rcases hr with rfl | ⟨i, rfl⟩
  · obtain ⟨β, hβ⟩ := hv.exists_smul
    refine ⟨Δ β, ?_⟩
    have hvβ : v = 1 + ((p : R) ^ 1) • β := by rw [← hβ]; ring
    rw [Dop_apply, pow_one, derivative_X, mul_one, hvβ, map_add, hΔ1, zero_add, map_smul,
      pow_one]
  · refine ⟨Δ ((i : PowerSeries R) * v * X ^ (p * i - 1)), ?_⟩
    rw [← map_smul]
    congr 1
    rw [Dop_apply, derivative_X_pow, natCast_smul_eq_mul]
    simp only [map_natCast]
    push_cast
    ring

/-- **Key Lemma 3.1** (in the form used by the induction): for every `m`,
`p^{A(m+1)} ∣ (D^m Δ t^{r})(0)` where `r = m mod (q-1) + 1`. -/
theorem keyLemma (m : ℕ) :
    (p : R) ^ A p (m + 1) ∣
      constantCoeff ((Dop v ^ m) (Δ (X ^ (m % (p ^ 2 - 1) + 1)))) := by
  have hp2 := hp.two_le
  set r := m % (p ^ 2 - 1) + 1 with hr
  by_cases hle : A p (m + 1) ≤ A p m
  · exact (pow_dvd_pow _ hle).trans (hLB m _).constantCoeff
  have htie : A p (m + 1) = A p m + 1 := by have := A_succ_le p m hp2; omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [zero_add, A_one p hp2, A_zero] at htie; omega
    · exact h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hY : (Dop v ^ (m' + 1)) (Δ (X ^ r)) = (Dop v ^ m') (Δ (Dop v (X ^ r))) := by
    rw [pow_succ, mul_apply_eq_comp, ← mul_apply_eq_comp (Dop v) Δ, hcomm.eq,
      mul_apply_eq_comp]
  have hTie := tie_r p (m' + 1) hp2 htie
  have hr' : r = 1 ∨ p ∣ r := by
    rcases hTie with h | h
    · left; rw [hr, h]
    · right; exact h
  -- Step 1 bound: `p^{A(m')+1} ∣ Y`.
  obtain ⟨g₁, hg₁⟩ := keyLemma_step1 p v hv Δ hΔ1 r hr'
  have hstep1 : (p : R) ^ (A p m' + 1) ∣
      constantCoeff ((Dop v ^ (m' + 1)) (Δ (X ^ r))) := by
    rw [hY, hg₁, map_smul, constantCoeff_smul', pow_succ, mul_comm _ (p : R)]
    exact mul_dvd_mul_left _ (hLB m' g₁).constantCoeff
  by_cases hle2 : A p (m' + 1 + 1) ≤ A p m' + 1
  · exact (pow_dvd_pow _ hle2).trans hstep1
  -- Remaining case: `p = 2`, `r = 2`, `m ≥ 4` (Key Lemma Step 3).
  have hp2' : p = 2 := by
    by_contra hne
    exact hle2 (by have := A_two_step p m' (by omega); omega)
  subst hp2'
  have hA : ∀ k, A 2 k = (k * 2 - 1) / 3 := fun k => by simp [A]
  rw [hA, hA] at hle2
  have hmod : (m' + 1) % 3 = 1 := by
    rcases hTie with h | h
    · exfalso; apply hle2; norm_num at h; omega
    · norm_num at h; omega
  obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
  have hr2 : r = 2 := by rw [hr]; norm_num; omega
  obtain ⟨β, hβ⟩ := hv.exists_smul
  have hvβ : v = 1 + (2 : PowerSeries R) * β := by
    rw [← sub_add_cancel v 1, hβ, pow_one, natCast_smul_eq_mul]; push_cast; ring
  -- `D (D t²) = 2 • (1 + 2 • g₂)`
  set g₂ : PowerSeries R := 2 * β + X * derivative (R := R) β + 2 * β * β +
    2 * β * X * derivative (R := R) β with hg₂
  have hDD : Dop v (Dop v (X ^ 2)) = ((2 : ℕ) : R) • (1 + ((2 : ℕ) : R) • g₂) := by
    simp only [Dop_apply, natCast_smul_eq_mul, hvβ, hg₂, derivative_X_pow, map_add,
      Derivation.leibniz, smul_eq_mul]
    have hd1 : derivative (R := R) (1 : PowerSeries R) = 0 := Derivation.map_one_eq_zero _
    have hC2 : (C (2 : R) : PowerSeries R) = 2 := map_ofNat C 2
    have hd2 : derivative (R := R) (2 : PowerSeries R) = 0 := by rw [← hC2]; exact derivative_C
    push_cast
    ring_nf
    simp only [hd1, hd2, map_one, hC2]
    ring
  have hY2 : (Dop v ^ (m'' + 1 + 1)) (Δ (X ^ 2)) =
      ((2 : ℕ) : R) • (((2 : ℕ) : R) • (Dop v ^ m'') (Δ g₂)) := by
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
      ← mul_apply_eq_comp (Dop v) Δ, hcomm.eq, mul_apply_eq_comp,
      ← mul_apply_eq_comp (Dop v) Δ, hcomm.eq, mul_apply_eq_comp, hDD, map_smul, map_add,
      hΔ1, zero_add, map_smul, map_smul, map_smul]
  rw [hr2, hY2, constantCoeff_smul', constantCoeff_smul', ← mul_assoc]
  have h22 : ((2 : ℕ) : R) * ((2 : ℕ) : R) = ((2 : ℕ) : R) ^ 2 := by ring
  rw [h22]
  have hle3 : A 2 (m'' + 1 + 1 + 1) ≤ 2 + A 2 m'' := by rw [hA, hA]; omega
  rw [show A 2 (m'' + 1 + 1 + 1) = A 2 (m'' + 1 + 1 + 1) from rfl]
  refine (pow_dvd_pow _ hle3).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (hLB m'' _).constantCoeff

end KeyLemma

/-! ### Base range and the lower bound for all `n` -/

/-- Base range from `Dⁿ = n! Δₙ` (`n < q`): `Dⁿ R⟦t⟧ ⊆ n! R⟦t⟧ ⊆ p^{A(n)} R⟦t⟧`. -/
lemma pdiv_of_factorial (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : n < p ^ 2) (g : PowerSeries R) :
    PDiv p (A p n) ((n.factorial : R) • g) := by
  obtain ⟨c, hc, -⟩ := factorial_small hp hn
  rw [A_lt_q p n hp.two_le hn]
  intro m
  rw [coeff_smul, smul_eq_mul, hc]
  push_cast
  exact ⟨c * coeff m g, by ring⟩

theorem lowerBound_all (p : ℕ) (hp : p.Prime) (v : PowerSeries R)
    (Δ : Module.End R (PowerSeries R)) (hcomm : Commute (Dop v) Δ) (u₀ w : R)
    (hbase : ∀ n < p ^ 2, ∀ f, ∃ g, (Dop v ^ n) f = (n.factorial : R) • g)
    (hid : ∀ f, (Dop v ^ (p ^ 2)) f =
      ((p : R) ^ p * u₀) • Dop v f + ((p : R) ^ (p + 1) * w) • Δ f) :
    ∀ n f, PDiv p (A p n) ((Dop v ^ n) f) :=
  lower_bound p hp.two_le (Dop v) Δ hcomm u₀ w
    (fun n hn f => by
      obtain ⟨g, hg⟩ := hbase n hn f
      rw [hg]; exact pdiv_of_factorial p hp hn g) hid

/-! ### Attainment: the unit-law induction of §4 -/

theorem attainment (p : ℕ) (hp : p.Prime) (v : PowerSeries R) (hv0 : constantCoeff v = 1)
    (hv : PDiv p 1 (v - 1)) (Δ : Module.End R (PowerSeries R)) (hcomm : Commute (Dop v) Δ)
    (hΔ1 : Δ 1 = 0) (u₀ w : R) (hu₀ : UnitModP p u₀)
    (hbase : ∀ n < p ^ 2, ∀ f, ∃ g, (Dop v ^ n) f = (n.factorial : R) • g)
    (hid : ∀ f, (Dop v ^ (p ^ 2)) f =
      ((p : R) ^ p * u₀) • Dop v f + ((p : R) ^ (p + 1) * w) • Δ f) :
    ∀ n, 1 ≤ n → ∃ U : R, constantCoeff ((Dop v ^ n) (X ^ rWit p n)) = (p : R) ^ A p n * U ∧
      UnitModP p U ∧ (p : R) ∣ U - u₀ ^ jIdx p n * (unitConst p (rWit p n) : R) := by
  have hp2 := hp.two_le
  have hQ := Q_ge p hp2
  have hLB := lowerBound_all p hp v Δ hcomm u₀ w hbase hid
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    by_cases hnq : n < p ^ 2
    · -- base: `r(n) = n` and `(Dⁿ tⁿ)(0) = n!`
      have hr : rWit p n = n := by
        unfold rWit; rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨c, hc, hpc⟩ := factorial_small hp hnq
      have hj : jIdx p n = 0 := by unfold jIdx; rw [hr, Nat.sub_self, Nat.zero_div]
      have hcu : unitConst p n = c := by
        unfold unitConst; rw [hc, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
      refine ⟨c, ?_, natCast_unitModP hp hpc, by rw [hj, hr, hcu]; simp⟩
      rw [hr, A_lt_q p n hp2 hnq]
      have := constantCoeff_iterate_X_pow_self v hv0 n
      rw [this, hc]; push_cast; ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + p ^ 2 := ⟨n - p ^ 2, by omega⟩
      have hr : rWit p (m + p ^ 2) = m % (p ^ 2 - 1) + 1 := by
        unfold rWit
        rw [show m + p ^ 2 - 1 = m + (p ^ 2 - 1) by omega, Nat.add_mod_right]
      have hr1 : rWit p (m + 1) = m % (p ^ 2 - 1) + 1 := by unfold rWit; simp
      obtain ⟨U', hU', hU'u, hU'c⟩ := ih (m + 1) (by omega) (by omega)
      have hj : jIdx p (m + p ^ 2) = jIdx p (m + 1) + 1 := by
        unfold jIdx
        rw [hr, hr1, ← Nat.add_div_right _ (by omega : 0 < p ^ 2 - 1)]
        congr 1
        have := Nat.mod_le m (p ^ 2 - 1)
        omega
      rw [hr1] at hU' hU'c
      obtain ⟨y, hy⟩ := keyLemma p hp v hv Δ hcomm hΔ1 hLB m
      have hsplit : (Dop v ^ (m + p ^ 2)) (X ^ (m % (p ^ 2 - 1) + 1)) =
          ((p : R) ^ p * u₀) • (Dop v ^ (m + 1)) (X ^ (m % (p ^ 2 - 1) + 1)) +
          ((p : R) ^ (p + 1) * w) • (Dop v ^ m) (Δ (X ^ (m % (p ^ 2 - 1) + 1))) := by
        rw [add_comm, pow_add, mul_apply_eq_comp, hid, ← mul_apply_eq_comp (Dop v),
          ← pow_succ', ← mul_apply_eq_comp Δ, ← (hcomm.pow_left m).eq, mul_apply_eq_comp]
      have hA : A p (m + p ^ 2) = A p (m + 1) + p := by
        have := A_shift p (m + 1) hp2 (by omega)
        rwa [show m + 1 + (p ^ 2 - 1) = m + p ^ 2 by omega] at this
      refine ⟨u₀ * U' + p * (w * y), ?_, (hu₀.mul hU'u).add_mul _, ?_⟩
      swap
      · rw [hj, hr]
        obtain ⟨z, hz⟩ := hU'c
        exact ⟨u₀ * z + w * y, by rw [pow_succ]; linear_combination u₀ * hz⟩
      rw [hr, hsplit, map_add, constantCoeff_smul', constantCoeff_smul', hU', hy, hA]
      ring

/-- **Abstract operator theorem** (Stage 1 milestone; *an abstract lemma, not the theorem*).

Let `R` be `p`-torsion-free with `p` not a unit, `D = v·d/dt` with `v(0) = 1`, `v ≡ 1 mod p`,
and `Δ` an `R`-linear operator on `R⟦t⟧` commuting with `D`, with `Δ 1 = 0`, such that
`Dⁿ R⟦t⟧ ⊆ n! R⟦t⟧` for `n < q = p²` and `D^q = p^p u₀ D + p^{p+1} w Δ` with `u₀` a unit mod `p`.
Then for every `n ≥ 1`: `p^{A(n)} ∣ (Dⁿ f)(0)` for all `f`, and `p^{A(n)+1} ∤ (Dⁿ t^{r(n)})(0)`. -/
theorem operator_theorem (p : ℕ) (hp : p.Prime) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hpR : ¬ IsUnit (p : R)) (v : PowerSeries R) (hv0 : constantCoeff v = 1)
    (hv : PDiv p 1 (v - 1)) (Δ : Module.End R (PowerSeries R)) (hcomm : Commute (Dop v) Δ)
    (hΔ1 : Δ 1 = 0) (u₀ w : R) (hu₀ : UnitModP p u₀)
    (hbase : ∀ n < p ^ 2, ∀ f, ∃ g, (Dop v ^ n) f = (n.factorial : R) • g)
    (hid : ∀ f, (Dop v ^ (p ^ 2)) f =
      ((p : R) ^ p * u₀) • Dop v f + ((p : R) ^ (p + 1) * w) • Δ f) :
    ∀ n ≥ 1, (∀ f, (p : R) ^ A p n ∣ constantCoeff ((Dop v ^ n) f)) ∧
      ¬ (p : R) ^ (A p n + 1) ∣ constantCoeff ((Dop v ^ n) (X ^ rWit p n)) := by
  intro n hn
  refine ⟨fun f => (lowerBound_all p hp v Δ hcomm u₀ w hbase hid n f).constantCoeff, ?_⟩
  obtain ⟨U, hU, hUu, -⟩ := attainment p hp v hv0 hv Δ hcomm hΔ1 u₀ w hu₀ hbase hid n hn
  rw [hU]
  exact not_pow_succ_dvd htf hpR hUu _

/-- The same conclusion phrased with `ord_p`: the minimum over `f ∈ R⟦t⟧` of
`ord_p (Dⁿ f)(0)` equals `A(n)`, attained at `t^{r(n)}`. -/
theorem operator_theorem_ordP (p : ℕ) (hp : p.Prime) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hpR : ¬ IsUnit (p : R)) (v : PowerSeries R) (hv0 : constantCoeff v = 1)
    (hv : PDiv p 1 (v - 1)) (Δ : Module.End R (PowerSeries R)) (hcomm : Commute (Dop v) Δ)
    (hΔ1 : Δ 1 = 0) (u₀ w : R) (hu₀ : UnitModP p u₀)
    (hbase : ∀ n < p ^ 2, ∀ f, ∃ g, (Dop v ^ n) f = (n.factorial : R) • g)
    (hid : ∀ f, (Dop v ^ (p ^ 2)) f =
      ((p : R) ^ p * u₀) • Dop v f + ((p : R) ^ (p + 1) * w) • Δ f) (n : ℕ) (hn : 1 ≤ n) :
    ordP p (constantCoeff ((Dop v ^ n) (X ^ rWit p n))) = A p n ∧
      (⨅ f : PowerSeries R, ordP p (constantCoeff ((Dop v ^ n) f))) = A p n := by
  obtain ⟨hlow, hnot⟩ :=
    operator_theorem p hp htf hpR v hv0 hv Δ hcomm hΔ1 u₀ w hu₀ hbase hid n hn
  have hatt : ordP p (constantCoeff ((Dop v ^ n) (X ^ rWit p n))) = A p n :=
    ordP_eq_iff.mpr ⟨hlow _, hnot⟩
  refine ⟨hatt, le_antisymm (hatt ▸ iInf_le _ _) (le_iInf fun f => le_ordP_iff.mpr (hlow f))⟩

end P2
