/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayMonotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scaling the monotone comparison with three exponential rates -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Moving by dv and weighting by exp(−p v) changes a rate b to
p−bd. The identity separates the fixed center from the integration
variable before the signed comparison is integrated. -/
private theorem exp_ray_scale (b L p d v : ℝ) :
    Real.exp (b * (L + d * v)) * Real.exp (-p * v) =
      Real.exp (b * L) * Real.exp (-(p - b * d) * v) := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- In the main term the translated exponential times exp(−p v)
equals x times exp(−T v) when p = T+d. Use the exact logarithmic
coordinate, so the final additive error is independent of the sign. -/
private theorem exp_ray_main {x T p d : ℝ} (hx : 0 < x) (he : p = T + d) (v : ℝ) :
    Real.exp (Real.log x + d * v) * Real.exp (-p * v) = x * Real.exp (-T * v) := by
  simpa only [one_mul, he, add_sub_cancel_right, Real.exp_log hx] using
    exp_ray_scale 1 (Real.log x) p d v

/-- For x ≥ 3, p = T+d and d = ±1 the monotone comparison weighted
by exp(−p v) has rates p−bd for the profile and T for the main term.
Separate the rates before dividing by the square root of x. -/
private theorem psi_ray_weight {x T p d v : ℝ} (hx : 3 ≤ x) (hd : d = 1 ∨ d = -1) (he : p = T + d)
    (hv : 0 < v) (b : ℝ) :
    d * Chebyshev.psi x * Real.exp (-p * v) ≤
      d * Real.exp (b * Real.log x) *
          (Real.exp (-(p - b * d) * v) * psiProfile b (Real.log x + d * v)) +
        d * x * Real.exp (-T * v) := by
  have hm := mul_le_mul_of_nonneg_right (psi_ray_mono hx hd hv b) (Real.exp_pos (-p * v)).le
  rw [mul_assoc d (_ + _), add_mul, mul_right_comm _ (psiProfile b _), exp_ray_scale,
    exp_ray_main (by linarith only [hx]) he] at hm
  linarith only [hm]

/-- For x ≥ 3, any real b and sign d, the normalized Chebyshev
error plus √x has a signed upper bound involving the shifted profile
at distance v > 0. Multiply by √x and use the weighted monotonicity
comparison. This is the pointwise input to exponential integration. -/
theorem psi_ray_point {x T p d v : ℝ} (hx : 3 ≤ x) (hd : d = 1 ∨ d = -1) (he : p = T + d)
    (hv : 0 < v) (b : ℝ) :
    d * ((Chebyshev.psi x - x) / Real.sqrt x + Real.sqrt x) * Real.exp (-p * v) ≤
      d * (Real.exp (b * Real.log x) / Real.sqrt x) *
          (Real.exp (-(p - b * d) * v) * psiProfile b (Real.log x + d * v)) +
        d * Real.sqrt x * Real.exp (-T * v) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hX := Real.sqrt_pos.mpr hx0
  rw [← mul_le_mul_iff_of_pos_right hX, mul_right_comm _ (Real.exp _), mul_assoc d, add_mul,
    div_mul_cancel₀ _ hX.ne', Real.mul_self_sqrt hx0.le, sub_add_cancel, add_mul,
    mul_right_comm _ (Real.exp _ * _), mul_assoc d _ (Real.sqrt x), div_mul_cancel₀ _ hX.ne',
    mul_right_comm _ (Real.exp (-T * v)), mul_assoc d _ (Real.sqrt x), Real.mul_self_sqrt hx0.le]
  exact psi_ray_weight hx hd he hv b

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
