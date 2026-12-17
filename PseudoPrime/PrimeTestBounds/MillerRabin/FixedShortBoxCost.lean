/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcBox
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcEnds

/-! # Rational lower bound at an integer prime cutoff -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The constant term for an interior cut in cell k, including the two
fixed outer primitives. The reciprocal rounding is signed. -/
def boxBase (w : ShortRow) (k j i : ℕ) (z : ℤ) : ℚ :=
  let x := w.midNode false k - 2 * w.midSlope false k
  let y := 2 * w.midSlope true k - w.midNode true (k + 1)
  w.arcCredit k j i z +
    4 * ((tailProduct k x : ℚ) + tailProduct (k + 1) y) / gammaScale / w.W

/-- The least value at the four corners formed by the square-root
bounds l,h and logarithmic bounds a,b, with certified price Z. -/
def boxMinimum (w : ShortRow) (k : ℕ) (l h a b Z : ℚ) : ℚ :=
  let p := (w.midSlope true k : ℚ) / w.W
  let q := (w.midSlope false k : ℚ) / w.W
  let r := (w.midNode true k : ℚ) / w.W - p * (k / 100)
  let s := (w.midNode false k : ℚ) / w.W - q * (k / 100)
  min (min (boxValue p q r s Z l a) (boxValue p q r s Z h a))
    (min (boxValue p q r s Z l b) (boxValue p q r s Z h b))

variable {w : ShortRow} {k : ℕ}

private theorem outer_le (hw : w.Valid) (hk : k < 2100) :
    let x := w.midNode false k - 2 * w.midSlope false k
    let y := 2 * w.midSlope true k - w.midNode true (k + 1)
    4 * ((tailProduct k x : ℝ) + tailProduct (k + 1) y) / gammaScale / w.W ≤
      cellMain (w.arcSlope false k) (k / 100) ((w.midNode false k : ℝ) / w.W) -
      cellMain (w.arcSlope true k) (((k : ℝ) + 1) / 100) ((w.midNode true (k + 1) : ℝ) / w.W) := by
  have ha := tail_product_le k (w.midNode false k - 2 * w.midSlope false k)
    (mid_ratio_pos hk.le)
  have hb := tail_product_le (k + 1) (2 * w.midSlope true k - w.midNode true (k + 1))
    (mid_ratio_pos hk)
  have hp : 0 < (w.W : ℝ) := Nat.cast_pos.mpr hw.positive
  dsimp only [arcSlope, cellMain]
  push_cast at ha hb ⊢
  rw [div_le_iff₀ hp, div_le_iff₀ (by norm_num only [gammaScale] : (0 : ℝ) < gammaScale),
    show (k : ℝ) / 100 / 2 = k / 200 by ring,
    show ((k : ℝ) + 1) / 100 / 2 = (k + 1) / 200 by ring]
  simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
  linarith only [ha, hb]

/-- The rational base is a lower bound for the real offset. Replacing
the first and last primitive by their signed ticks accounts for both. -/
theorem Valid.box_base (hw : w.Valid) (hl : w.s * w.n = 2100) (hk : k + 1 < 2100)
    (j i : ℕ) (z : ℤ) :
    (w.boxBase k j i z : ℝ) ≤
      w.arcBase (w.arcPrefix z) (w.arcLeft k j) (w.arcRight k i)
        (w.arcSlope true 1210) (w.arcSlope false 2099) := by
  have ha : k < w.s * w.n := hl.symm ▸ Nat.lt_of_succ_lt hk
  have hb : k + 1 < w.s * w.n := hl.symm ▸ hk
  have he : ((k : ℝ) + 1) / 100 = ((k + 1 : ℕ) : ℝ) / 100 := by rw [Nat.cast_succ]
  rw [arc_credit_eq hl, edge_eq hb he true, edge_eq ha rfl false]
  dsimp only [boxBase]
  push_cast
  linarith only [outer_le hw (Nat.lt_of_succ_lt hk)]

/-- The logarithm and square-root bounds suffice to enclose the
variable part at log m without evaluating transcendental functions. -/
theorem box_minimum_le {m : ℕ} (hm : 0 < m) (w : ShortRow) (k : ℕ)
    {l h a b : ℚ} (Z : ℚ) (hl : (l : ℝ) ≤ Real.sqrt m) (hh : Real.sqrt m ≤ h)
    (ha : (a : ℝ) ≤ Real.log m) (hb : Real.log m ≤ b) :
    (w.boxMinimum k l h a b Z : ℝ) ≤
      arcValue (w.arcSlope true k) (w.arcSlope false k)
        (w.arcIntercept true k) (w.arcIntercept false k) Z (Real.log m) := by
  refine le_trans ?_ (arcValue_box hm hl hh ha hb _ _ _ _ _)
  dsimp only [boxMinimum, arcIntercept, arcSlope, boxValue]
  push_cast
  exact le_rfl

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
