/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcPiece
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidSegment
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidChain

/-! # Bounding both offsets by sums of complete cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The normalized slope of the selected spline on cell k. -/
noncomputable def arcSlope (w : ShortRow) (r : Bool) (k : ℕ) : ℝ :=
  (w.midSlope r k : ℝ) / w.W

/-- Intercept of the affine extension from cell k in logarithmic coordinates. -/
noncomputable def arcIntercept (w : ShortRow) (r : Bool) (k : ℕ) : ℝ :=
  (w.midNode r k : ℝ) / w.W - w.arcSlope r k * (k / 100)

/-- The normalized lower sum of j + 1 consecutive full segments. -/
noncomputable def arcSum (w : ShortRow) (r : Bool) (k j : ℕ) : ℝ :=
  (w.midSum r k j : ℝ) / gammaScale / w.W

/-- On one cell both weights are affine with the indicated normalized
slope and intercept, including the two grid endpoints. -/
theorem arc_line {w : ShortRow} (r : Bool) {k : ℕ} (hk : k < w.s * w.n) :
    Set.EqOn (w.midSpline r) (fun t ↦ w.arcSlope r k * t + w.arcIntercept r k)
      (Set.Icc (k / 100) (((k : ℝ) + 1) / 100)) := by
  exact mid_line r k hk

private theorem tick_cost {w : ShortRow} (hw : w.Valid) (r : Bool) {k : ℕ} (hk : k < 2100)
    (hl : w.s * w.n = 2100) :
    let a := (k : ℝ) / 100
    let b := ((k : ℝ) + 1) / 100
    let f := w.midSpline r
    let p := w.arcSlope r k
    (midTick k (w.midSlope r k) (w.midNode r k) (w.midNode r (k + 1)) : ℝ) / gammaScale / w.W ≤
      cellMain p b (f b) - cellMain p a (f a) - 0.049 * cellRate p (f a) (f b) * (b - a) := by
  have hab : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  have he := arc_line (w := w) r (hl.symm ▸ hk)
  have hx := he (Set.left_mem_Icc.mpr hab)
  have hy := he (Set.right_mem_Icc.mpr hab)
  dsimp only [arcIntercept] at hx hy
  have hy' : w.midSpline r (((k : ℝ) + 1) / 100) = (w.midNode r (k + 1) : ℝ) / w.W := by
    rw [hy, arcSlope, midSlope]
    push_cast
    ring
  dsimp only
  rw [hx, add_sub_cancel, hy', show ((k : ℝ) + 1) / 100 - k / 100 = 1 / 100 by ring]
  exact mid_tick_le hk (Nat.cast_pos.mpr hw.positive) _ _ _

/-- Appending a segment charges its main term, its full integral error
and the jump from the preceding segment. -/
theorem Valid.arc_append {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 2100) (r : Bool)
    (i j k : ℕ) (he : i + j + 1 = k) (hk : k < 2100) :
    let a := (k : ℝ) / 100
    let b := ((k : ℝ) + 1) / 100
    let f := w.midSpline r
    let p := w.arcSlope r k
    w.arcSum r i (j + 1) ≤
      w.arcSum r i j +
          (cellMain p b (f b) - cellMain p a (f a) - 0.049 * cellRate p (f a) (f b) * (b - a)) -
        0.049 * |2 * (p - w.arcSlope r (i + j))| := by
  dsimp only [arcSum]
  rw [midSum, he, mid_jump _ (Nat.cast_pos.mpr hw.positive)]
  exact sub_le_sub (add_le_add le_rfl (tick_cost hw r hk hl)) le_rfl

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
