/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.ShiftedPoissonEulerBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A reciprocal bound for the Euler ratio -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- Between exponents zero and one, the chord of the convex function
x ↦ 2^x gives 2^r ≤ 1 + r. Invert it to retain the full denominator
in the Euler ratio. -/
theorem inv_succ_le_two_neg {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) : (r + 1)⁻¹ ≤ (2 : ℝ) ^ (-r) := by
  rw [Real.rpow_neg zero_le_two,
    inv_le_inv₀ (add_pos_of_nonneg_of_pos hr zero_lt_one) (Real.rpow_pos_of_pos zero_lt_two r)]
  have he :=
    (convexOn_rpow_left (zero_lt_two : (0 : ℝ) < 2)).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1)
      (sub_nonneg.mpr h1) hr (sub_add_cancel 1 r)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at he
  linarith only [he]

/-- The reciprocal gap and the reciprocal of its successor differ
by their product. Use the two inverse cancellation identities. -/
private theorem inv_gap_sub {r : ℝ} (hr : 0 < r) : r⁻¹ - (r + 1)⁻¹ = r⁻¹ * (r + 1)⁻¹ := by
  have h := mul_inv_cancel₀ (add_pos hr zero_lt_one).ne'
  linarith only [congrArg (fun x : ℝ => r⁻¹ * x) h,
    congrArg (fun x : ℝ => (r + 1)⁻¹ * x) (mul_inv_cancel₀ hr.ne')]

/-- Substituting the reciprocal chord in the denominator gives
an exact quotient of 1/r, as seen by the reciprocal difference. -/
private theorem euler_ratio_numerator {r : ℝ} (hr : 0 < r) :
    r⁻¹ ^ 2 + (r + 1)⁻¹ = r⁻¹ * (1 + (r + 1)⁻¹ / r) := by
  rw [div_eq_mul_inv]
  have he := inv_gap_sub hr
  linarith only [he, congrArg (fun x : ℝ => r⁻¹ * x) he]

/-- For 0 < r ≤ 1 the explicit Euler ratio is at most 1/r.
This sharpens the uniform factor four by retaining the chord of
the exponential in the denominator and simplifying the numerator. -/
theorem euler_ratio_le_inv_gap {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) :
    (r⁻¹ ^ 2 + (r + 1)⁻¹) / (1 + (2 : ℝ) ^ (-r) / r) ≤ r⁻¹ := by
  have hd := add_pos zero_lt_one (div_pos (Real.rpow_pos_of_pos zero_lt_two (-r)) hr)
  rw [div_le_iff₀ hd, euler_ratio_numerator hr]
  exact
    mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right (inv_succ_le_two_neg hr.le h1) hr.le) _)
      (inv_nonneg.mpr hr.le)

/-- For every Dirichlet character and height, if 0 < r ≤ 1 then
the logarithmic derivative on the line 1 + r has norm at most 1/r.
Apply the Euler ratio estimate and the reciprocal chord bound. -/
theorem norm_L_logDeriv_le_inv_gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℝ}
    (hr : 0 < r) (h1 : r ≤ 1) (t : ℝ) :
    ‖logDeriv χ.LFunction (((1 + r : ℝ) : ℂ) + t * Complex.I)‖ ≤ r⁻¹ := by
  exact (norm_L_logDeriv_le_euler_ratio χ hr t).trans (euler_ratio_le_inv_gap hr h1)

end PseudoPrime.AnalyticNumberTheory.DirichletL
