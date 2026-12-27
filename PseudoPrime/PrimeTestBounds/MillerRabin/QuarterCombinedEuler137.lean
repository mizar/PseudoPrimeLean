/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Common Euler coefficient in section 137 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a trace deficit between zero and four, the signed combination of the main
weight and the Euler weight loses at most four times the negative part of their sum.
When the combined profile is nonnegative this gives (137.6). -/
theorem common_euler_lower {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 4) (f g : ℝ) :
    -4 * g - 4 * max 0 (-(f + g)) ≤ (4 - a) * f - a * g := by
  by_cases h : 0 ≤ f + g
  · rw [max_eq_left (neg_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hb) h]
  · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h)]

end PseudoPrime.PrimeTestBounds.MillerRabin
