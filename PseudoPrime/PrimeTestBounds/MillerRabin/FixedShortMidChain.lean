/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidSegment

/-! # Corrected integrated estimates for a consecutive run of knots -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- Lower sum for the j + 1 full segments starting at k. Each interior
slope jump costs twice the bound 0.049, in units of the scaled weight. -/
def midSum (a : ShortRow) (r : Bool) (k : ℕ) : ℕ → ℤ
  | 0 => midTick k (a.midSlope r k) (a.midNode r k) (a.midNode r (k + 1))
  | j + 1 =>
    let i := k + j + 1
    a.midSum r k j + midTick i (a.midSlope r i) (a.midNode r i) (a.midNode r (i + 1)) -
      9800000000000000000 * |a.midSlope r i - a.midSlope r (k + j)|

private theorem mid_jump (w : ℝ) (hw : 0 < w) (x y p q : ℤ) :
    ((x + y - 9800000000000000000 * |p - q| : ℤ) : ℝ) / gammaScale / w =
      x / (gammaScale : ℝ) / w + y / (gammaScale : ℝ) / w -
        0.049 * |2 * (p / w - q / w)| := by
  push_cast
  rw [← sub_div, abs_mul, abs_div, abs_of_pos hw]
  norm_num only [gammaScale, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
  ring

/-- On a middle row of support 21 the corrected lower sum applies to
any nonempty run starting at or above 12.1. Joining the cells charges
the slope changes while retaining the two outer slopes. -/
theorem Valid.mid_sum {a : ShortRow} (ha : a.Valid) (hl : a.s * a.n = 2100)
    (hrh : RiemannHypothesis) (r : Bool) (k j : ℕ) (hk : 1210 ≤ k) (hj : k + j < 2100) :
    LogCellLower (a.midSpline r) (Real.log (2 * Real.pi)) (k / 100)
      ((((k + j : ℕ) : ℝ) + 1) / 100)
      (a.midSlope r k / (a.W : ℝ)) (a.midSlope r (k + j) / (a.W : ℝ))
      ((a.midSum r k j : ℝ) / gammaScale / a.W) := by
  induction j with
  | zero => exact ha.mid_segment hl hrh r k hk hj
  | succ j ih =>
    have ht : 1210 ≤ k + j + 1 := hk.trans (Nat.le_add_right k (j + 1))
    have hb : (k : ℝ) / 100 ≤ (((k + j : ℕ) : ℝ) + 1) / 100 := by
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    have ha0 : (12.1 : ℝ) ≤ k / 100 := by
      have hc : (1210 : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hc]
    have hc : (((k + j : ℕ) : ℝ) + 1) / 100 ≤ (((k + j : ℕ) : ℝ) + 1 + 1) / 100 := by
      linarith only
    have hr := ha.mid_segment hl hrh r (k + j + 1) ht hj
    rw [Nat.cast_succ] at hr
    have h := (ih (Nat.lt_of_succ_lt hj)).join hr hb hc
      (integratedPsiError_corrected hrh (ha0.trans hb)).le
    rw [midSum, mid_jump _ (Nat.cast_pos.mpr ha.positive), Nat.add_succ, Nat.cast_succ]
    exact h

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
