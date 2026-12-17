/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandScore

/-! # A summable bound for the signed correction tail -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem band_term_abs {m r a c d x y : ℝ} (hm : 0 ≤ m) (hr : 24 ≤ r) (hc : |c| ≤ 0.1)
    (hd : |d| ≤ 0.25) (hx : |x| ≤ 1) (hy : |y| ≤ 3) :
    let h := (m + 2 * x / r) / (r ^ 2 + a ^ 2)
    let k := (h + 2 * y / r) / (r ^ 2 + a ^ 2)
    |c * k + (-d) * h| ≤ m / 1000 + 2 / r ^ 3 := by
  intro h k
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num only) hr
  have hr2 : 576 ≤ r ^ 2 := by
    exact le_trans (by norm_num only) (pow_le_pow_left₀ (by norm_num only) hr 2)
  have ht (b z : ℝ) : |(b + 2 * z / r) / (r ^ 2 + a ^ 2)| * r ^ 2 ≤ |b| + 2 * |z| / r := by
    have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr0) (sq_nonneg a)
    have hu := abs_add_le b (2 * z / r)
    rw [abs_div, abs_mul, abs_of_pos hr0, abs_of_pos (by norm_num only : (0 : ℝ) < 2)] at hu
    rw [abs_div, abs_of_pos hp]
    exact
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg a))
            (div_nonneg (abs_nonneg _) hp.le)).trans
        ((div_mul_cancel₀ _ hp.ne').le.trans hu)
  have hh : |h| * r ^ 2 ≤ m + 2 / r := by
    have hh' := ht m x
    rw [abs_of_nonneg hm] at hh'
    exact hh'.trans (add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hx]) hr0.le) _)
  have hk : |k| * r ^ 2 ≤ |h| + 6 / r :=
    (ht h y).trans (add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hy]) hr0.le) _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_neg]
  apply
    le_trans
      (add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr0)
  rw [add_mul (m / 1000),
    show 2 / r ^ 3 * r ^ 2 = 2 / r by
      rw [pow_succ, mul_comm (r ^ 2), ← div_div, div_mul_cancel₀ _ (sq_pos_of_pos hr0).ne']]
  rw [div_eq_mul_inv 2] at hh ⊢
  rw [div_eq_mul_inv 6] at hk
  linarith only [hh, hk, hm, mul_le_mul_of_nonneg_left hr2 hm,
    mul_le_mul_of_nonneg_left hr2 (abs_nonneg h), abs_nonneg h, (inv_pos.mpr hr0).le]

/-- At rates at least 24, the signed gamma error is controlled
by one thousandth of the main term and a cubic reciprocal. -/
theorem band_gamma_abs {w : ShortRow} {a c d : ℝ} {j : ℕ}
    (hm : 0 ≤ gridGammaTerm (w.s * w.n) w.fine j) (hr : 24 ≤ gridGammaRate j) (hc : |c| ≤ 0.1)
    (hd : |d| ≤ 0.25) (hx : |(w.bandAt a 0).u - 1| ≤ 1)
    (hy : |(w.bandAt a 0).v - (w.bandAt a 0).u| ≤ 3 * a ^ 2) (ha : 0 < a) :
    |bandGammaTerm w a c d j| ≤
      gridGammaTerm (w.s * w.n) w.fine j / 1000 + 2 / gridGammaRate j ^ 3 := by
  let u := bandSolve w.mainTest a 16
  have h : |a ^ 2 * bandSolve u a 16 0 - u 0| ≤ 3 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    rw [← abs_of_pos (sq_pos_of_pos ha), ← abs_mul, abs_of_pos (sq_pos_of_pos ha)]
    simp only [ShortRow.bandAt, bandState, Nat.cast_zero, zero_div] at hy
    convert! hy using 2
    dsimp only [u]
    ring
  simp only [ShortRow.bandAt, bandState, Nat.cast_zero, zero_div] at hx
  exact band_term_abs (a := a) hm hr hc hd hx h

end PseudoPrime.PrimeTestBounds.MillerRabin
