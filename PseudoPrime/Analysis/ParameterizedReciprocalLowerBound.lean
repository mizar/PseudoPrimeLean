/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Parameterized reciprocal remainder and its precise uniform bound -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a positive quadratic coefficient a, the expression a*u^2-2*b*u
is bounded below by -b^2/a for all real b,u. Complete a square explicitly.
This keeps the numerical loss parameterized in reciprocal remainder estimates. -/
theorem quadratic_remainder_lower {a b u : ℝ} (ha : 0 < a) :
    -(b ^ 2 / a) ≤ a * u ^ 2 - 2 * b * u := by
  have hid : a * u ^ 2 - 2 * b * u + b ^ 2 / a = a * (u - b / a) ^ 2 := by
    rw [sub_sq, mul_add, mul_sub, mul_left_comm a, mul_div_cancel₀ _ ha.ne', sq (b / a), ←
      mul_assoc a (b / a), mul_div_cancel₀ _ ha.ne', ← mul_div_assoc, ← sq]
    ring
  have hn := mul_nonneg ha.le (sq_nonneg (u - b / a))
  linarith only [hid, hn]

end PseudoPrime.Analysis
