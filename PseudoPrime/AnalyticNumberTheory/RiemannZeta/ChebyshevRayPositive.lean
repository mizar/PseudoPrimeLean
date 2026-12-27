/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRaySingle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A single nonnegative integral criterion on one fixed line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The right root mean square at x uses the line 65/64 and the
rate parameter √x(log x)⁴. Its square is one rational integral
of the fixed covariance function. It is a nonnegative comparison
function for all the proposed error scales. -/
noncomputable def psiRayPositive (x : ℝ) : ℝ :=
  Real.sqrt (psiRaySecond (65 / 64) (psiRayScale x) x 1)

/-- At x ≥ exp(60) the missing left first moment can be replaced
by a right increment estimate. The right root is at least the
normalized error minus 1.000002/(log x)³ by Cauchy-Schwarz and
the two signed comparisons at the same rate. -/
theorem psi_le_ray_positive {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiRayPositive x + 1.000002 / Real.log x ^ 3 := by
  have hl := (psi_ray_threshold hx).1
  have h3 : 3 ≤ x := by linarith only [Real.add_one_le_exp 60, hx]
  have hb : (1 : ℝ) < 65 / 64 := by norm_num only
  obtain ⟨hT, hw⟩ := psi_ray_width_small hx
  have hi : Real.sqrt x / psiRayScale x = 1 / Real.log x ^ 4 := by
    rw [psiRayScale, ← div_div, div_self (Real.sqrt_pos.mpr ((Real.exp_pos _).trans_le hx)).ne']
  have hu := psi_ray_right_upper (by linarith only [h3] : 1 ≤ x) (by linarith only [hl]) hb hT
  have hp := psi_ray_first_bound hb hT h3 (d := 1) (Or.inl rfl)
  simp only [one_mul] at hp
  have hs := psi_ray_sq_le_second hb hT (d := 1) (Or.inl rfl) x
  have hr : |psiRayFirst (65 / 64) (psiRayScale x) x 1| ≤ psiRayPositive x :=
    Real.le_sqrt_of_sq_le
      (by
        rw [sq_abs]; exact hs)
  have h0 : 0 < Real.log x := by linarith only [hl]
  have hh : 1 / Real.log x ^ 4 ≤ 1.000002 / Real.log x ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos h0 4) (pow_pos h0 3)]
    linarith only [mul_le_mul_of_nonneg_right hl (pow_pos h0 3).le, pow_pos h0 3]
  have he := abs_div (Chebyshev.psi x - x) (Real.sqrt x)
  rw [abs_of_nonneg (Real.sqrt_nonneg x)] at he
  rw [← he, abs_le]
  exact
    ⟨by linarith only [hu, (abs_le.mp hr).1, hw, hi, one_div_pos.mpr (pow_pos h0 4)], by
      linarith only [hp, (abs_le.mp hr).2, hi, hh]⟩

/-- At x ≥ exp(60) the right root is bounded by the normalized
absolute error plus 1.414216/(log x)³. Use the two-sided maximum
as an upper bound before applying the continuous scale theorem. -/
theorem psi_ray_positive_le {x : ℝ} (hx : Real.exp 60 ≤ x) :
    psiRayPositive x ≤ |Chebyshev.psi x - x| / Real.sqrt x + 1.414216 / Real.log x ^ 3 := by
  exact (Real.sqrt_le_sqrt (le_max_left _ _)).trans (psi_ray_close hx).2.2

/-- For x ≥ exp(60) the distance from the right root to the
normalized error is at most 1.414216/(log x)³. Combine the two
one-sided comparisons. This bound contains no condition on zeros. -/
theorem psi_ray_positive_close {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |(|Chebyshev.psi x - x| / Real.sqrt x) - psiRayPositive x| ≤ 1.414216 / Real.log x ^ 3 := by
  have hl := (psi_ray_threshold hx).1
  have h0 : 0 < Real.log x := by linarith only [hl]
  have hc :=
    div_le_div_of_nonneg_right (by norm_num only : (1.000002 : ℝ) ≤ 1.414216) (pow_pos h0 3).le
  exact
    abs_le.mpr
      ⟨by linarith only [psi_ray_positive_le hx], by linarith only [psi_le_ray_positive hx, hc]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
