/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPolePsiRelative

/-! # One-sided cutoff principal bound for the refined kernel -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The principal weight at the unit cutoff is nonnegative. Evaluate the explicit
expression and use positivity of the exponential. -/
theorem refined_unit_weight_nonneg : 0 ≤ refinedWeight 1 := by
  norm_num only [refinedWeight, refinedCoord, Real.log_one, Real.sqrt_one, mul_zero, sub_zero,
    mul_one]
  exact div_nonneg (mul_nonneg (by norm_num only) (Real.exp_pos _).le) (by norm_num only)

/-- The principal weight derivative at the unit cutoff is nonpositive. Evaluate its
explicit expression and use positivity of the exponential. -/
theorem refined_unit_deriv_nonpos : refinedWeightDeriv 1 ≤ 0 := by
  norm_num only [refinedWeightDeriv, refinedCoord, Real.log_one, Real.sqrt_one, mul_zero, sub_zero,
    mul_one]
  have he := Real.exp_pos (-(567 / 200 : ℝ))
  nlinarith only [he]

/-- For positive radius and a window with denominator D, separate the
normalized cost into multiples of the square root and its reciprocal.
The identity uses the inverse root times the radius in each cutoff estimate. -/
theorem refined_window_cost {r : ℝ} (hr : 0 < r) (D : ℝ) :
    let h := (3 / 7 : ℝ) / Real.sqrt r
    (h / D * r ^ 2 + (231 / 2500 : ℝ) / h * r + (231 / 2500 : ℝ) / h) / r =
      (D⁻¹ * (3 / 7) + (231 / 2500 : ℝ) * (7 / 3)) * Real.sqrt r +
        (231 / 2500 : ℝ) * (7 / 3) / Real.sqrt r := by
  have hs := Real.sqrt_pos.mpr hr
  dsimp only
  apply (div_eq_iff hr.ne').mpr
  have hi : (Real.sqrt r)⁻¹ * r = Real.sqrt r := by
    conv_lhs =>
      rhs
      rw [← Real.sq_sqrt hr.le, sq]
    rw [inv_mul_cancel_left₀ hs.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  linear_combination ((3 / 7 : ℝ) * D⁻¹ * r - 231 / 2500 * (7 / 3)) * hi

end PseudoPrime.PrimeTestBounds.MillerRabin
