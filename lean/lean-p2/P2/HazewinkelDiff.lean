import P2.Theorem2
import TauCeti.RingTheory.FormalGroup.Hazewinkel.Integral
import TauCeti.RingTheory.FormalGroup.Hazewinkel.NSMul

/-!
# The invariant differential of Hazewinkel's integral `p`-typical law (Theorem 3, Step E)

For TauCeti's `hazewinkelIntegralFormalGroup p v` (`F_v`, Hazewinkel generators `v : ℕ+ → R`) over
an arbitrary commutative ring `R`:

* `P2.coeff_invariantDifferential_hazewinkelIntegral`: its invariant differential is
  `P_{F_v} = ∑ₖ μₖ(v) t^{pᵏ - 1}`, where `μₖ = pᵏ mₖ(v)` is given by the *integral* recursion
  `μ₀ = 1`, `μₙ₊₁ = ∑_{i ≤ n} p^{n-i} μᵢ v_{n+1-i}^{pⁱ}` (`P2.hzMu`);
* `P2.dvd_hzMu`: if `p ∣ v₁` then `p ∣ μₖ(v)` for every `k ≥ 1`;
* `P2.dvd_v_one_of_H2`: (H2) for `F_v` forces `p ∣ v₁` (since `a_p = (1 - p^{p-1}) v₁`);
* `P2.L2_hazewinkelIntegral`: hence (H2) implies (L2) for `F_v`.

The invariant differential is computed over `ℚ[v]` via `TauCeti.log_hazewinkelFormalGroup` and
transported to `ℤ[v]` (injectivity of `ℤ[v] → ℚ[v]`) and then to `R` by specialisation; no
localisation of `R` is needed. Only `p ∣ μₖ` is proved, which is what (L2) needs (the paper's
sharper `μₖ ∈ p^{⌈k/2⌉}R`, Theorem 3 part 1, is not formalised).
-/

open PowerSeries

noncomputable section

namespace P2

/-- `μₙ(v) = pⁿ mₙ(v)`, the coefficient of `t^{pⁿ-1}` in the invariant differential of Hazewinkel's
law, by its integral recursion `μ₀ = 1`, `μₙ₊₁ = ∑_{i ≤ n} p^{n-i} μᵢ v_{n+1-i}^{pⁱ}`. -/
def hzMu (p : ℕ) {S : Type*} [CommRing S] (v : ℕ+ → S) : ℕ → S
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1),
      (p : S) ^ (n - i) * hzMu p v i * v (n - i).succPNat ^ p ^ (i : ℕ)

section Mu

variable (p : ℕ) {S T : Type*} [CommRing S] [CommRing T] (v : ℕ+ → S)

@[simp] lemma hzMu_zero : hzMu p v 0 = 1 := by rw [hzMu]

lemma hzMu_succ (n : ℕ) : hzMu p v (n + 1) = ∑ i ∈ Finset.range (n + 1),
    (p : S) ^ (n - i) * hzMu p v i * v (n - i).succPNat ^ p ^ i := by
  rw [hzMu, Fin.sum_univ_eq_sum_range
    (fun i => (p : S) ^ (n - i) * hzMu p v i * v (n - i).succPNat ^ p ^ i)]

lemma map_hzMu (φ : S →+* T) (n : ℕ) : φ (hzMu p v n) = hzMu p (φ ∘ v) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [hzMu_succ, hzMu_succ, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, ih i (by simp at hi; omega),
        Function.comp_apply]

/-- Over a `ℚ`-algebra, `μₙ = pⁿ mₙ(v)` (Hazewinkel's logarithm coefficients). -/
lemma hzMu_eq {K : Type*} [CommRing K] [Algebra ℚ K] (hp : p ≠ 0) (v : ℕ+ → K) (n : ℕ) :
    hzMu p v n = (p : K) ^ n * TauCeti.hazewinkelLogCoeff p v n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [hzMu_succ, pow_succ, mul_assoc, TauCeti.natCast_mul_hazewinkelLogCoeff_succ v hp,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := by simp at hi; omega
      rw [ih i (by omega), ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

/-- If `p ∣ v₁` then `p ∣ μₖ(v)` for all `k ≥ 1`. -/
lemma dvd_hzMu (hp : p ≠ 0) (hv : (p : S) ∣ v 1) : ∀ n, 1 ≤ n → (p : S) ∣ hzMu p v n := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hzMu_succ]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i ≤ n := by simp at hi; omega
  rcases hi'.lt_or_eq with h | rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  · rw [Nat.sub_self, show (Nat.succPNat 0) = 1 from rfl]
    exact dvd_mul_of_dvd_right (dvd_pow hv (pow_ne_zero _ hp)) _

end Mu

/-- The candidate invariant differential `∑ₖ μₖ(v) t^{pᵏ - 1}`. -/
def hzLogDeriv (p : ℕ) {S : Type*} [CommRing S] (v : ℕ+ → S) : PowerSeries S :=
  PowerSeries.mk fun m => if p ^ Nat.log p (m + 1) = m + 1 then hzMu p v (Nat.log p (m + 1)) else 0

section Diff

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
lemma hzLogDeriv_map {S T : Type*} [CommRing S] [CommRing T] (v : ℕ+ → S) (φ : S →+* T) :
    PowerSeries.map φ (hzLogDeriv p v) = hzLogDeriv p (φ ∘ v) := by
  ext m
  simp only [hzLogDeriv, coeff_map, coeff_mk]
  split_ifs <;> simp [map_hzMu]

lemma invariantDifferential_hazewinkel_rat {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ+ → K) :
    (TauCeti.hazewinkelFormalGroup p v).invariantDifferential = hzLogDeriv p v := by
  rw [← FormalGroup.derivative_log, TauCeti.log_hazewinkelFormalGroup]
  ext m
  rw [coeff_derivative, hzLogDeriv, coeff_mk]
  simp only [TauCeti.hazewinkelLog, coeff_mk]
  split_ifs with h
  · rw [hzMu_eq p hp.out.ne_zero, mul_comm]
    congr 1
    exact_mod_cast congrArg (Nat.cast (R := K)) h.symm
  · exact zero_mul _

lemma invariantDifferential_universalHazewinkel :
    (TauCeti.universalHazewinkelIntegralFormalGroup p).invariantDifferential =
      hzLogDeriv p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℤ) := by
  refine PowerSeries.ext fun m => ?_
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← FormalGroup.coeff_invariantDifferential_map,
    TauCeti.map_intCast_universalHazewinkelIntegralFormalGroup,
    invariantDifferential_hazewinkel_rat, ← coeff_map, hzLogDeriv_map]
  congr 2
  funext i
  simp

/-- **Step E (computation)**: the invariant differential of `F_v` over any commutative ring is
`∑ₖ μₖ(v) t^{pᵏ - 1}`. -/
theorem invariantDifferential_hazewinkelIntegral {R : Type*} [CommRing R] (v : ℕ+ → R) :
    (TauCeti.hazewinkelIntegralFormalGroup p v).invariantDifferential = hzLogDeriv p v := by
  refine PowerSeries.ext fun m => ?_
  rw [TauCeti.hazewinkelIntegralFormalGroup_def, FormalGroup.coeff_invariantDifferential_map,
    invariantDifferential_universalHazewinkel, ← coeff_map, hzLogDeriv_map]
  congr 2
  funext i
  simp

/-- (H2) for `F_v` forces `p ∣ v₁`: the coefficient of `t^p` in `[p]_{F_v}` is `(1 - p^{p-1}) v₁`
(TauCeti), and `1 - p^{p-1} ≡ 1 (mod p)`. -/
theorem dvd_v_one_of_H2 {R : Type*} [CommRing R] (v : ℕ+ → R)
    (hH2 : H2 p (TauCeti.hazewinkelIntegralFormalGroup p v)) : (p : R) ∣ v 1 := by
  have hp2 := hp.out.two_le
  have hc := TauCeti.coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_of_forall_lt p (v := v) 1
    (fun i hi => absurd hi (by simp))
  have hd : (p : R) ∣ coeff p (mulSeries (TauCeti.hazewinkelIntegralFormalGroup p v) p) :=
    hH2 p (by nlinarith)
  change (p : R) ∣ coeff p ((TauCeti.hazewinkelIntegralFormalGroup p v).nsmulSeries p) at hd
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one] at hc
  rw [hc] at hd
  have hpp : (p : R) ∣ (p : R) ^ (p - 1) := dvd_pow_self _ (by omega)
  have := dvd_add hd (dvd_mul_of_dvd_left hpp (v 1))
  convert this using 1
  ring

/-- **Step E**: (H2) implies (L2) for Hazewinkel's law `F_v`, over any commutative ring. -/
theorem L2_hazewinkelIntegral {R : Type*} [CommRing R] (v : ℕ+ → R)
    (hH2 : H2 p (TauCeti.hazewinkelIntegralFormalGroup p v)) :
    L2 p (TauCeti.hazewinkelIntegralFormalGroup p v) := by
  intro m hm
  rw [logDeriv_eq_invariantDifferential, invariantDifferential_hazewinkelIntegral, hzLogDeriv,
    coeff_mk]
  split_ifs with h
  · refine dvd_hzMu p v hp.out.ne_zero (dvd_v_one_of_H2 p v hH2) _ ?_
    by_contra h0
    push Not at h0
    rw [Nat.lt_one_iff.mp h0, pow_zero] at h
    omega
  · exact dvd_zero _

end Diff

end P2
