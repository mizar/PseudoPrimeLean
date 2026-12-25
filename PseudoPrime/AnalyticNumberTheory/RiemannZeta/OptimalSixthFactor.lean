/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSixthBounds

/-! # Integer upper bounds for the local correction product -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Numerator of the upper bound on the p-th Euler factor.
An upper endpoint is used for each of the three inverse powers. -/
@[expose]
def sixthFactorNum (a b c p : ℕ) : ℕ :=
  (p - 1) ^ 2 * 100000000 + p ^ 2 * (sixthLower a p + 16 + (sixthLower b p + 16)) +
    p * (p - 1) * (sixthLower c p + 16)

/-- A geometric factor 1-p^(-k/6) is nonnegative and bounded by
subtracting the lower endpoint from one. -/
private theorem sixth_removed {k p : ℕ} (h : SixthCheck k) (hp : p.Prime) (hu : p ∈ Finset.Icc 1 64)
    (hk : 0 < k) :
    1 - (p : ℝ) ^ (-((k : ℝ) / 6)) ∈
      Set.Icc 0 (↑(100000000 - sixthLower k p : ℕ) / (100000000 : ℝ)) := by
  have he := (sixth_interval h hu).1
  have ht :=
    (sieve_prime_power hp (div_pos (Nat.cast_pos.mpr hk) (by norm_num only : (0 : ℝ) < 6))).2
  have hl : sixthLower k p ≤ 100000000 := by
    have hs := (div_lt_iff₀ (by norm_num only : (0 : ℝ) < 100000000)).mp (he.trans_lt ht)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    linarith only [hs]
  rw [Nat.cast_sub hl, Nat.cast_ofNat]
  exact ⟨sub_nonneg.mpr ht.le, by linarith only [he]⟩

/-- Clearing the square of p-1 converts the upper-rounded local
Euler factor to an integer ratio. All comparison signs are preserved. -/
private theorem sixth_factor_bound {a b c p : ℕ} (ha : SixthCheck a) (hb : SixthCheck b)
    (hc : SixthCheck c) (hp : p.Prime) (hu : p ∈ Finset.Icc 1 64) :
    sieveEulerFactor (a / 6 : ℝ) (b / 6 : ℝ) (c / 6 : ℝ) p ≤
      (sixthFactorNum a b c p : ℝ) / ((↑(p - 1 : ℕ) : ℝ) ^ 2 * 100000000) := by
  have h₁ := add_le_add (sixth_interval ha hu).2 (sixth_interval hb hu).2
  have h₂ := (sixth_interval hc hu).2
  have ht : 0 < (↑(p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)
  apply
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (sieveBeta p))) 1)
        (mul_le_mul_of_nonneg_left h₂ (sieve_beta_nonneg p))).trans
  rw [sieveBeta, ite_eq_left (Nat.prime_iff.mp hp).squarefree, Nat.totient_prime hp]
  simp only [sixthFactorNum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, ← add_div, div_mul_div_comm, div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos (pow_pos ht 2) (by norm_num only))).mpr
  rw [add_mul, add_mul,
    div_mul_cancel₀ _ (mul_pos (pow_pos ht 2) (by norm_num only : (0 : ℝ) < 100000000)).ne']
  rw [one_mul, sq, mul_assoc (↑(p - 1 : ℕ) : ℝ), mul_left_comm (_ / _),
    div_mul_cancel₀ _ (mul_pos ht (by norm_num only : (0 : ℝ) < 100000000)).ne',
    mul_left_comm (↑(p - 1 : ℕ) : ℝ) (↑p : ℝ), ← mul_assoc (↑p : ℝ) (↑(p - 1 : ℕ) : ℝ)]

/-- Integer numerator after multiplying by the three upper bounds
on the removed geometric factors. -/
@[expose]
def sixthNumerator (a b c p : ℕ) : ℕ :=
  sixthFactorNum a b c p *
    ((100000000 - sixthLower a p) * (100000000 - sixthLower b p) * (100000000 - sixthLower c p))

/-- Common positive denominator for the correction at a prime p. -/
@[expose]
def sixthDenominator (p : ℕ) : ℕ :=
  (p - 1) ^ 2 * 100000000 ^ 4

/-- Multiply the four upper bounds at a prime up to 64.
The quotient is evaluated by integer arithmetic in the finite product. -/
theorem sixth_correction_bound {a b c p : ℕ} (ha : SixthCheck a) (hb : SixthCheck b)
    (hc : SixthCheck c) (ha' : 0 < a) (hb' : 0 < b) (hc' : 0 < c) (hp : p.Prime)
    (hu : p ∈ Finset.Icc 1 64) :
    sieveCorrection (a / 6 : ℝ) (b / 6 : ℝ) (c / 6 : ℝ) p ≤
      (sixthNumerator a b c p : ℝ) / ↑(sixthDenominator p) := by
  obtain ⟨la, ua⟩ := sixth_removed ha hp hu ha'
  obtain ⟨lb, ub⟩ := sixth_removed hb hp hu hb'
  obtain ⟨lc, uc⟩ := sixth_removed hc hp hu hc'
  have hd : (0 : ℝ) ≤ ↑(p - 1 : ℕ) ^ 2 * 100000000 := mul_nonneg (sq_nonneg _) (by norm_num only)
  apply
    (mul_le_mul (sixth_factor_bound ha hb hc hp hu)
        (mul_le_mul (mul_le_mul ua ub lb (la.trans ua)) uc lc
          (mul_nonneg (la.trans ua) (lb.trans ub)))
        (mul_nonneg (mul_nonneg la lb) lc) (div_nonneg (Nat.cast_nonneg _) hd)).trans
  simp only [sixthNumerator, sixthDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_mul_div_comm]
  rw [mul_assoc ((↑(p - 1 : ℕ) : ℝ) ^ 2)]
  norm_num only [le_refl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
