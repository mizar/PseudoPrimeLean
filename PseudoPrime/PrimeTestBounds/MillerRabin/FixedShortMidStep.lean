/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert

/-! # Reusing the two integer sums at consecutive cuts -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- Add the first segment before a nonempty run of complete segments.
The only extra cost is the jump between the first two slopes. -/
theorem mid_prepend (w : ShortRow) (r : Bool) (k i : ℕ) :
    w.midSum r k (i + 1) =
      w.midSum r (k + 1) i + w.midSum r k 0 -
        9800000000000000000 * |w.midSlope r (k + 1) - w.midSlope r k| := by
  induction i with
  | zero =>
    simp only [midSum, Nat.add_zero]
    rw [add_comm]
  | succ i ih =>
    rw [← Nat.succ_eq_add_one (i + 1), midSum.eq_2 w r k (i + 1)]
    rw [show w.midSum r (k + 1) (i + 1) = _ from midSum.eq_2 w r (k + 1) i]
    dsimp only
    rw [ih, Nat.add_right_comm k 1 i, ← Nat.add_assoc k i 1]
    ring

/-- One integer step extends a previously checked covered sum.
The equality of numerals need only evaluate the new cell and its jump. -/
theorem mid_forward {w : ShortRow} {k i : ℕ} {x y : ℤ} (h : w.midSum true 1210 i = x)
    (he : 1210 + i = k)
    (hy :
      x + w.midSum true (k + 1) 0 -
          9800000000000000000 * |w.midSlope true (k + 1) - w.midSlope true k| =
        y) :
    w.midSum true 1210 (i + 1) = y := by
  rw [midSum, h, he]
  exact hy

/-- Shift the start of a previously checked free tail by one knot.
Subtract the departing segment and restore the cost of its first jump. -/
theorem mid_backward {w : ShortRow} {k i : ℕ} {x y : ℤ} (h : w.midSum false k (i + 1) = x)
    (hy :
      x - w.midSum false k 0 +
          9800000000000000000 * |w.midSlope false (k + 1) - w.midSlope false k| =
        y) :
    w.midSum false (k + 1) i = y := by
  rw [mid_prepend] at h
  rw [← hy, ← h]
  ring

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
