/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailTick
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailSegment
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailProduct

/-! # Corrected integer lower sums through log height 21 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The lower reciprocal stays positive through the last knot at 21.
Monotonicity reduces the check to the final rounded value. -/
theorem mid_ratio_pos {k : ℕ} (hk : k ≤ 2100) : 0 < (tailRatio k).1 := by
  have h : Antitone (fun i ↦ (tailRatio i).1) := by
    apply antitone_nat_of_succ_le
    intro i
    change (tailRatio i).1 * gammaUnit.1 / gammaScale ≤ (tailRatio i).1
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm gammaScale]
    exact Nat.mul_le_mul_left _ (by decide +kernel : gammaUnit.1 ≤ gammaScale)
  exact lt_of_lt_of_le (by decide +kernel : 0 < (tailRatio 2100).1) (h hk)

/-- Integer lower sum for a single affine segment with numerator slope m
and endpoint numerators x and y. The error rate is 0.049 over length 0.01. -/
def midTick (k : ℕ) (m x y : ℤ) : ℤ :=
  4 * (tailProduct (k + 1) (y - 2 * m) + tailProduct k (2 * m - x)) -
    24500000000000000 * (2 * |m| + max |2 * m - x| |2 * m - y|)

/-- Divide the rounded sum by the positive row weight and the common
scale to recover a lower bound on the main term less the integral error. -/
theorem mid_tick_le {k : ℕ} (hk : k < 2100) {w : ℝ} (hw : 0 < w) (m x y : ℤ) :
    (midTick k m x y : ℝ) / gammaScale / w ≤
      cellMain (m / w) (((k : ℝ) + 1) / 100) (y / w) -
        cellMain (m / w) (k / 100) (x / w) -
        0.049 * cellRate (m / w) (x / w) (y / w) * (1 / 100) := by
  have h := tail_product_le (k + 1) (y - 2 * m) (mid_ratio_pos hk)
  have g := tail_product_le k (2 * m - x) (mid_ratio_pos hk.le)
  rw [rate_scale hw, div_le_iff₀ hw, div_le_iff₀ (by norm_num only [gammaScale] :
    (0 : ℝ) < gammaScale)]
  unfold cellMain midTick
  push_cast at h g ⊢
  rw [show ((k : ℝ) + 1) / 100 / 2 = (k + 1) / 200 by ring,
    show (k : ℝ) / 100 / 2 = k / 200 by ring]
  rw [sub_mul _ _ w, mul_right_comm _ (1 / 100 : ℝ) w, mul_assoc (0.049 : ℝ) _ w,
    div_mul_eq_mul_div, div_mul_cancel₀ _ hw.ne']
  simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hw.ne']
  norm_num only [gammaScale] at h g ⊢
  linarith only [h, g]

end PseudoPrime.PrimeTestBounds.MillerRabin
