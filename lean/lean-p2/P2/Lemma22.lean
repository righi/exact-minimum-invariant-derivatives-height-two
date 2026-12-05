import Mathlib

/-!
# Lemma 2.2: `(p²)! = p^{p+1} w` with `w ≡ 1 (mod p)`

Write `Nₖ = ∏_{b=1}^{p-1} (pk + b)`.  Then `(pm)! = p^m · m! · ∏_{k<m} Nₖ`, so
`(p²)! = p^{p+1} · w` with `w = (p-1)! · ∏_{k<p} Nₖ ≡ (-1)·(-1)^p = (-1)^{p+1} ≡ 1 (mod p)` by
Wilson's theorem.
-/

namespace P2

open Finset

/-- `Nₖ = ∏_{b=1}^{p-1} (pk + b)`. -/
def blockProd (p k : ℕ) : ℕ := ∏ b ∈ range (p - 1), (p * k + b + 1)

/-- `w = (p-1)! · ∏_{k<p} Nₖ`; equals `(p²)!/p^{p+1}`. -/
def wConst (p : ℕ) : ℕ := (p - 1).factorial * ∏ k ∈ range p, blockProd p k

lemma factorial_mul_block (p : ℕ) (hp : 1 ≤ p) (m : ℕ) :
    (p * m).factorial = p ^ m * m.factorial * ∏ k ∈ range m, blockProd p k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (p * (m + 1)).factorial =
        (p * m).factorial * ∏ i ∈ range p, (p * m + i + 1) := by
      rw [← prod_range_add_one_eq_factorial, ← prod_range_add_one_eq_factorial,
        show p * (m + 1) = p * m + p by ring, prod_range_add]
    have hlast : ∏ i ∈ range p, (p * m + i + 1) = blockProd p m * (p * (m + 1)) := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      rw [prod_range_succ, blockProd, show r + 1 - 1 = r by omega]
      ring
    rw [hsplit, ih, hlast, prod_range_succ, Nat.factorial_succ]
    ring

/-- `(p²)! = p^{p+1} · w`. -/
lemma factorial_sq_eq (p : ℕ) (hp : 1 ≤ p) :
    (p ^ 2).factorial = p ^ (p + 1) * wConst p := by
  rw [sq, factorial_mul_block p hp, wConst]
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  rw [Nat.factorial_succ, show r + 1 - 1 = r by omega]
  ring

/-- `(p² - 1)! · p = p^p · w`. -/
lemma factorial_sq_pred_mul (p : ℕ) (hp : 1 ≤ p) :
    (p ^ 2 - 1).factorial * p = p ^ p * wConst p := by
  have h := factorial_sq_eq p hp
  have hq : p ^ 2 = (p ^ 2 - 1) + 1 := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp; omega
  rw [hq, Nat.factorial_succ, ← hq] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
  calc p * ((p ^ 2 - 1).factorial * p) = p ^ 2 * (p ^ 2 - 1).factorial := by ring
    _ = p ^ (p + 1) * wConst p := h
    _ = p * (p ^ p * wConst p) := by ring

/-- **Lemma 2.2**: `w ≡ 1 (mod p)`. -/
lemma wConst_cast_zmod (p : ℕ) [hp : Fact p.Prime] : (wConst p : ZMod p) = 1 := by
  have hW : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma (p := p)
  have hN : ∀ k, (blockProd p k : ZMod p) = -1 := fun k => by
    rw [← hW, blockProd, Nat.cast_prod, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl fun b _ => ?_
    push_cast
    rw [ZMod.natCast_self]; ring
  rw [wConst, Nat.cast_mul, Nat.cast_prod, hW]
  simp_rw [hN]
  rw [prod_const, card_range, ← pow_succ']
  rcases hp.out.eq_two_or_odd' with h2 | hodd
  · subst h2; rfl
  · exact (hodd.add_one).neg_one_pow

lemma natCast_dvd_wConst_sub_one (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] :
    (p : R) ∣ (wConst p : R) - 1 := by
  have h : ((wConst p : ℤ) - 1 : ℤ) = ((wConst p - 1 : ℤ) : ℤ) := rfl
  have hz : (p : ℤ) ∣ (wConst p : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [wConst_cast_zmod, sub_self]
  have := map_dvd (Int.castRingHom R) hz
  simpa using this

lemma wConst_coprime (p : ℕ) [hp : Fact p.Prime] : Nat.Coprime (wConst p) p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro h
  have := wConst_cast_zmod p
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h] at this
  exact zero_ne_one this

end P2
