/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailProduct

/-! # Integer lower sums on the hundredth grid -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The lower reciprocal stays positive through the last knot at 16.
Monotonicity reduces the check to the final rounded value. -/
theorem tail_ratio_pos {k : ℕ} (hk : k ≤ 1600) : 0 < (tailRatio k).1 := by
  have h : Antitone (fun i ↦ (tailRatio i).1) := by
    apply antitone_nat_of_succ_le
    intro i
    change (tailRatio i).1 * gammaUnit.1 / gammaScale ≤ (tailRatio i).1
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm gammaScale]
    exact Nat.mul_le_mul_left _ (by decide +kernel : gammaUnit.1 ≤ gammaScale)
  exact lt_of_lt_of_le (by decide +kernel : 0 < (tailRatio 1600).1) (h hk)

/-- Integer lower sum for a single affine segment with numerator slope m
and endpoint numerators x and y. The error rate is 0.104 over length 0.01. -/
def tailTick (k : ℕ) (m x y : ℤ) : ℤ :=
  4 * (tailProduct (k + 1) (y - 2 * m) + tailProduct k (2 * m - x)) -
    52000000000000000 * (2 * |m| + max |2 * m - x| |2 * m - y|)

private theorem rate_scale {w : ℝ} (hw : 0 < w) (m x y : ℝ) :
    cellRate (m / w) (x / w) (y / w) =
      (2 * |m| + max |2 * m - x| |2 * m - y|) / w / 2 := by
  unfold cellRate
  rw [← mul_div_assoc, ← sub_div, ← sub_div, abs_div, abs_div, abs_div,
    abs_of_pos hw, max_div_div_right hw.le]
  ring

/-- Divide the rounded sum by the positive row weight and the common
scale to recover a lower bound on the main term less the integral error. -/
theorem tail_tick_le {k : ℕ} (hk : k < 1600) {w : ℝ} (hw : 0 < w) (m x y : ℤ) :
    (tailTick k m x y : ℝ) / gammaScale / w ≤
      cellMain (m / w) (((k : ℝ) + 1) / 100) (y / w) -
        cellMain (m / w) (k / 100) (x / w) -
        0.104 * cellRate (m / w) (x / w) (y / w) * (1 / 100) := by
  have h := tail_product_le (k + 1) (y - 2 * m) (tail_ratio_pos hk)
  have g := tail_product_le k (2 * m - x) (tail_ratio_pos hk.le)
  rw [rate_scale hw, div_le_iff₀ hw, div_le_iff₀ (by norm_num only [gammaScale] :
    (0 : ℝ) < gammaScale)]
  unfold cellMain tailTick
  push_cast at h g ⊢
  rw [show ((k : ℝ) + 1) / 100 / 2 = (k + 1) / 200 by ring,
    show (k : ℝ) / 100 / 2 = k / 200 by ring]
  rw [sub_mul _ _ w, mul_right_comm _ (1 / 100 : ℝ) w, mul_assoc (0.104 : ℝ) _ w,
    div_mul_eq_mul_div, div_mul_cancel₀ _ hw.ne']
  simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hw.ne']
  norm_num only [gammaScale] at h g ⊢
  linarith only [h, g]

end PseudoPrime.PrimeTestBounds.MillerRabin
