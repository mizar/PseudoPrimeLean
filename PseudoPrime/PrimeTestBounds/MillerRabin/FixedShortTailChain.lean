/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailSegment

/-! # Joining the rounded segments of a low trace -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- Rounded lower sum from knot 1210 through knot 1211 + j.
At each interior knot charge 0.208 times the absolute slope jump. -/
def tailSum (a : ShortRow) (r : ℕ) : ℕ → ℤ
  | 0 => tailTick 1210 (a.tailSlope r 1210) (a.tailNode r 1210) (a.tailNode r 1211)
  | j + 1 =>
    let k := 1211 + j
    a.tailSum r j + tailTick k (a.tailSlope r k) (a.tailNode r k) (a.tailNode r (k + 1)) -
      20800000000000000000 * |a.tailSlope r k - a.tailSlope r (1210 + j)|

private theorem jump_scale (w : ℝ) (hw : 0 < w) (x y p q : ℤ) :
    ((x + y - 20800000000000000000 * |p - q| : ℤ) : ℝ) / gammaScale / w =
      x / (gammaScale : ℝ) / w + y / (gammaScale : ℝ) / w -
        0.104 * |2 * (p / w - q / w)| := by
  push_cast
  rw [← sub_div, abs_mul, abs_div, abs_of_pos hw]
  norm_num only [gammaScale, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
  ring

variable {a : ShortRow}

/-- Combine the segments by induction, retaining only the initial
and final slopes in the endpoint corrections. -/
theorem Valid.tail_sum (ha : a.Valid) (hl : a.s * a.n = 1600)
    (hrh : RiemannHypothesis) (r j : ℕ) (hj : j ≤ 389) :
    LogCellLower (a.lowerTrace r) 0 12.1 (((1211 + j : ℕ) : ℝ) / 100)
      (a.tailSlope r 1210 / (a.W : ℝ)) (a.tailSlope r (1210 + j) / (a.W : ℝ))
      ((a.tailSum r j : ℝ) / gammaScale / a.W) := by
  induction j with
  | zero =>
    have h := ha.tail_segment hl hrh r 1210 le_rfl (by decide)
    norm_num only [tailSum, Nat.add_zero] at h ⊢
    exact h
  | succ j ih =>
    have hk : 1211 + j < 1600 := by
      exact Nat.add_lt_add_left (Nat.lt_of_succ_le hj) 1211
    have hb : (12.1 : ℝ) ≤ ((1211 + j : ℕ) : ℝ) / 100 := by
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hc : ((1211 + j : ℕ) : ℝ) / 100 ≤ (((1211 + j : ℕ) : ℝ) + 1) / 100 := by
      linarith only
    have hr := ha.tail_segment hl hrh r (1211 + j)
      (Nat.le_trans (by decide : 1210 ≤ 1211) (Nat.le_add_right _ _)) hk
    have h := (ih (Nat.le_of_succ_le hj)).join hr hb hc (integratedPsiError_plain hrh hb).le
    rw [tailSum, jump_scale _ (Nat.cast_pos.mpr ha.positive), Nat.add_succ, Nat.cast_succ,
      show 1210 + j.succ = 1211 + j by rw [Nat.add_succ, ← Nat.succ_add]]
    exact h

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
