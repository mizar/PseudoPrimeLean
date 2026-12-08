/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A Bernstein lower bound for a quartic on the symmetric unit interval -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Minimum of the five degree-four Bernstein coefficients of
`a + b*x + c*x² + d*x³ + e*x⁴` on `[-1,1]`. The formula uses only the
ordered field operations so the same one serves real and rational bounds. -/
def quarticBernsteinLower {R : Type*} [Field R] [LinearOrder R] (a b c d e : R) : R :=
  min (a - b + c - d + e)
    (min (a - b / 2 + d / 2 - e)
      (min (a - c / 3 + e) (min (a + b / 2 - d / 2 - e) (a + b + c + d + e))))

/-- On the symmetric unit interval the Bernstein basis is nonnegative
and has sum one. The quartic is therefore at least its least coefficient. -/
theorem quartic_bernstein_lower {x : ℝ} (hx : |x| ≤ 1) (a b c d e : ℝ) :
    quarticBernsteinLower a b c d e ≤ a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 := by
  let t := (1 + x) / 2
  have ht : 0 ≤ t := by
    dsimp only [t]; linarith only [(abs_le.mp hx).1]
  have hu : 0 ≤ 1 - t := by
    dsimp only [t]; linarith only [(abs_le.mp hx).2]
  let m := quarticBernsteinLower a b c d e
  have h0 : m ≤ a - b + c - d + e := min_le_left _ _
  have hm :=
    min_le_right (a - b + c - d + e)
      (min (a - b / 2 + d / 2 - e)
        (min (a - c / 3 + e) (min (a + b / 2 - d / 2 - e) (a + b + c + d + e))))
  have h1 : m ≤ a - b / 2 + d / 2 - e := hm.trans (min_le_left _ _)
  have hm := hm.trans (min_le_right _ _)
  have h2 : m ≤ a - c / 3 + e := hm.trans (min_le_left _ _)
  have hm := hm.trans (min_le_right _ _)
  have h3 : m ≤ a + b / 2 - d / 2 - e := hm.trans (min_le_left _ _)
  have h4 : m ≤ a + b + c + d + e := hm.trans (min_le_right _ _)
  have f0 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hu 4)
  have f1 :=
    mul_le_mul_of_nonneg_right h1
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) ht) (pow_nonneg hu 3))
  have f2 :=
    mul_le_mul_of_nonneg_right h2
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 6) (pow_nonneg ht 2)) (pow_nonneg hu 2))
  have f3 :=
    mul_le_mul_of_nonneg_right h3
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) (pow_nonneg ht 3)) hu)
  have f4 := mul_le_mul_of_nonneg_right h4 (pow_nonneg ht 4)
  have h := add_le_add (add_le_add (add_le_add (add_le_add f0 f1) f2) f3) f4
  change m ≤ _
  convert h using 1 <;> dsimp only [t] <;> ring

/-- Casting the rational coefficient minimum to the reals preserves its
value; this transports an executable rational comparison to the quartic. -/
theorem quartic_bernstein_lower_cast (a b c d e : ℚ) :
    ((quarticBernsteinLower a b c d e : ℚ) : ℝ) =
      quarticBernsteinLower (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (e : ℝ) := by
  simp only [quarticBernsteinLower, Rat.cast_min, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_ofNat]

end PseudoPrime.Analysis
