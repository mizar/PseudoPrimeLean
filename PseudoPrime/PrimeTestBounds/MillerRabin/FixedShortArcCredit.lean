/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcExp
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # Rational bounds for the moving endpoint corrections -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The direct prefix in rational units for projected linear sum z. -/
def arcPrefix (w : ShortRow) (z : ℤ) : ℚ :=
  ((3 * z - 3 * (32 * w.W) * 16394915082 : ℤ) : ℚ) / (32 * w.W * 10 ^ 20)

/-- Constant contribution from the three complete sums, the first
free jump, the anchor, the outer slopes and the gamma term. -/
def arcCredit (w : ShortRow) (k j i : ℕ) (z : ℤ) : ℚ :=
  let x := (w.lag 1210 : ℚ) / w.W
  let p := (w.midSlope true 1210 : ℚ) / w.W
  let q := (w.midSlope false 2099 : ℚ) / w.W
  let d := (w.midSlope false (k + 1) : ℚ) / w.W - (w.midSlope false k : ℚ) / w.W
  w.arcPrefix z + (w.midSum true 1210 (j + 1) : ℚ) / gammaScale / w.W +
      ((w.midSum false (k + 1) i : ℚ) / gammaScale / w.W +
          (w.midSum false k 0 : ℚ) / gammaScale / w.W -
        49 / 1000 * |2 * d|) +
      min (54 / 1000 * x) (936 / 10000 * x) -
    49 / 1000 * (|2 * p - 3 * x| + |2 * q|) -
    3 * ((w.G : ℚ) / w.W)

/-- A lower bound for the primitive at the left edge minus its value
at the right edge. At each endpoint the other primitive cancels. -/
def arcReverse (w : ShortRow) (r : Bool) (k : ℕ) : ℚ :=
  let m := w.midSlope r k
  4 *
      ((tailProduct k (w.midNode r k - 2 * m) : ℚ) +
        tailProduct (k + 1) (2 * m - w.midNode r (k + 1))) /
    gammaScale /
    w.W

/-- The rational correction at endpoint n with signed price Z.
Both slopes are taken on the moving segment k, even at its right edge. -/
def arcPenalty (w : ShortRow) (k n : ℕ) (Z : ℚ) : ℚ :=
  let x := (w.midNode true n : ℚ) / w.W
  let y := (w.midNode false n : ℚ) / w.W
  let p := (w.midSlope true k : ℚ) / w.W
  let q := (w.midSlope false k : ℚ) / w.W
  2 * Z * (x - y) - 49 / 1000 * (|2 * p - x| + |2 * q - y|)

variable {w : ShortRow}

private theorem reverse_le (hw : w.Valid) (r : Bool) {k : ℕ} (hk : k < 2100) :
    (w.arcReverse r k : ℝ) ≤
      cellMain (w.arcSlope r k) (k / 100) ((w.midNode r k : ℝ) / w.W) -
        cellMain (w.arcSlope r k) (((k : ℝ) + 1) / 100) ((w.midNode r (k + 1) : ℝ) / w.W) := by
  have ha := tail_product_le k (w.midNode r k - 2 * w.midSlope r k) (mid_ratio_pos hk.le)
  have hb := tail_product_le (k + 1) (2 * w.midSlope r k - w.midNode r (k + 1)) (mid_ratio_pos hk)
  have hp : 0 < (w.W : ℝ) := Nat.cast_pos.mpr hw.positive
  unfold arcReverse arcSlope cellMain
  dsimp only
  push_cast at ha hb ⊢
  rw [div_le_iff₀ hp, div_le_iff₀ (by norm_num only [gammaScale] : (0 : ℝ) < gammaScale),
    show (k : ℝ) / 100 / 2 = k / 200 by ring, show ((k : ℝ) + 1) / 100 / 2 = (k + 1) / 200 by ring]
  simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
  linarith only [ha, hb]

/-- The two removed outer primitives are the only difference between
the real arc base and the rational credit. -/
theorem arc_credit_eq (hl : w.s * w.n = 2100) (k j i : ℕ) (z : ℤ) :
    w.arcBase (w.arcPrefix z) (w.arcLeft k j) (w.arcRight k i) (w.arcSlope true 1210)
        (w.arcSlope false 2099) =
      (w.arcCredit k j i z : ℝ) -
          cellMain (w.arcSlope true k) (((k : ℝ) + 1) / 100)
            (w.midSpline true (((k : ℝ) + 1) / 100)) +
        cellMain (w.arcSlope false k) (k / 100) (w.midSpline false (k / 100)) := by
  have hx :=
    w.test_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at hx
  unfold arcBase arcCredit arcLeft arcRight arcSum arcSlope
  dsimp only
  rw [hx]
  push_cast
  norm_num only
  ring

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
