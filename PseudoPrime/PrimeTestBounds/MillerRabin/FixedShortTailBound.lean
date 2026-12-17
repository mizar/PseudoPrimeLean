/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailChain

/-! # Applying the rounded tail to a low comparison -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

variable {a : ShortRow}

/-- The anchor at 12.1 lies exactly on knot 1210, so no interpolation
error enters the boundary correction. -/
theorem Valid.lower_start (ha : a.Valid) (hl : a.s * a.n = 1600) (r : ℕ) :
    a.lowerTrace r 12.1 = (a.tailNode r 1210 : ℝ) / a.W := by
  have hk : 1210 < a.s * a.n := hl.symm ▸ (by decide : 1210 < 1600)
  have he :=
    cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hk
      (by norm_num only : 1 / 100 * (↑(1210 : ℕ) : ℝ) ≤ 12.1)
      (by norm_num only : (12.1 : ℝ) ≤ 1 / 100 * (↑(1210 : ℕ) + 1))
      (fun i ↦ min (r * a.node i) (-a.node i)) (Set.left_mem_Icc.mpr le_rfl)
  have hw : 0 < (a.W : ℝ) := Nat.cast_pos.mpr ha.positive
  unfold lowerTrace
  rw [he]
  dsimp only
  convert_to min (r * a.node 1210) (-a.node 1210) = _ using 1
  · push_cast
    ring
  unfold node tailNode
  push_cast
  rw [← mul_div_assoc, ← neg_div, min_div_div_right hw.le]

/-- A comparison in terms of the integer data of the row suffices
for the low test. Only the budget D may still contain a logarithm. -/
theorem Valid.of_tail_sum (ha : a.Valid) (hl : a.s * a.n = 1600) (hrh : RiemannHypothesis) {r m : ℕ}
    (hr : 1 ≤ r) {D : ℝ}
    (hm :
      let x := (a.tailNode r 1210 : ℝ) / a.W
          let p := (a.tailSlope r 1210 : ℝ) / a.W
          let q := (a.tailSlope r 1599 : ℝ) / a.W
          D + r * ((a.G : ℝ) / a.W) <
        (directScore a r m : ℝ) / (32 * a.W * 10 ^ 20) +
          ((a.tailSum r 389 : ℝ) / gammaScale / a.W + min (0.02 * x) (0.04 * x) -
            0.104 * (|2 * p - x| + |2 * q|))) :
    a.LowBound r m D := by
  have h := ha.tail_sum hl hrh r 389 le_rfl
  rw [show (((1211 + 389 : ℕ) : ℝ) / 100) = 16 by norm_num only] at h
  apply ha.of_integrated hl hrh hr h
  rw [ha.lower_start hl]
  exact hm

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
