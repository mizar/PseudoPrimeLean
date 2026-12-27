/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialRayMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First and second moments of a logarithmic displacement -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For rate p and distance v, weighting exp(2v)−1 by exp(−pv)
gives a difference of exponential functions. At p > 4 this also
gives a short formula for the square of the displacement. -/
private theorem exp_ray_gap (p v : ℝ) :
    Real.exp (-p * v) * (Real.exp (2 * v) - 1) = Real.exp (-(p - 2) * v) - Real.exp (-p * v) := by
  rw [mul_sub, mul_one, ← Real.exp_add, show -p * v + 2 * v = -(p - 2) * v by ring]

/-- The square of exp(2v)−1 against an exponential density is
a combination of three exponential weights. Expand the square
and combine exponents to evaluate the second moment on (0,∞). -/
private theorem exp_ray_gap_sq (p v : ℝ) :
    Real.exp (-p * v) * (Real.exp (2 * v) - 1) ^ 2 =
      Real.exp (-(p - 4) * v) - 2 * Real.exp (-(p - 2) * v) + Real.exp (-p * v) := by
  rw [show -(p - 4) * v = -p * v + 2 * v + 2 * v by ring,
    show -(p - 2) * v = -p * v + 2 * v by ring, Real.exp_add, Real.exp_add]
  ring

/-- If p > 4 then the weighted displacement exp(2v)−1 is integrable
on (0,∞). Apply the difference formula to two integrable weights.
The result is used by the first moment in Cauchy-Schwarz. -/
theorem integrableOn_ray_gap {p : ℝ} (hp : 4 < p) :
    MeasureTheory.IntegrableOn (fun v => Real.exp (-p * v) * (Real.exp (2 * v) - 1))
      (Set.Ioi 0) := by
  simp only [exp_ray_gap]
  exact
    (integrableOn_exp_mul_Ioi (by linarith only [hp] : -(p - 2) < 0) 0).sub
      (integrableOn_exp_mul_Ioi (by linarith only [hp] : -p < 0) 0)

/-- For p > 4 the weighted squared displacement is integrable on
(0,∞). Each decay rate in the expanded form is strictly positive.
This justifies integration of the three terms separately. -/
theorem integrableOn_ray_gap_sq {p : ℝ} (hp : 4 < p) :
    MeasureTheory.IntegrableOn (fun v => Real.exp (-p * v) * (Real.exp (2 * v) - 1) ^ 2)
      (Set.Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (by linarith only [hp] : -(p - 4) < 0) 0
  have hj := integrableOn_exp_mul_Ioi (by linarith only [hp] : -(p - 2) < 0) 0
  have hk := integrableOn_exp_mul_Ioi (by linarith only [hp] : -p < 0) 0
  simp only [exp_ray_gap_sq]
  exact (hi.sub (hj.const_mul 2)).add hk

/-- For p > 4 the three normalized reciprocals reduce to the single
fraction 8/((p−4)(p−2)). Clear the two nonzero denominators after
canceling p. This computation controls the exact RMS coefficient. -/
private theorem ray_gap_fraction {p : ℝ} (hp : 4 < p) :
    p * (1 / (p - 4) - 2 * (1 / (p - 2)) + 1 / p) = 8 / ((p - 4) * (p - 2)) := by
  have h4 := (sub_pos.mpr hp).ne'
  have h2 : p - 2 ≠ 0 := by linarith only [hp]
  have h0 : p ≠ 0 := by linarith only [hp]
  rw [mul_add, mul_sub, ← mul_assoc p 2, ← div_eq_mul_one_div, ← div_eq_mul_one_div, ←
    div_eq_mul_one_div, div_self h0, div_sub_div _ _ h4 h2, div_add_one (mul_ne_zero h4 h2)]
  ring

/-- At rate p > 4 the exact mean square of exp(2v)−1 under the
exponential probability density is 8/((p−4)(p−2)). Integrate the
three exponential terms and use the rational identity. -/
theorem ray_gap_variance {p : ℝ} (hp : 4 < p) :
    (p * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-p * v) * (Real.exp (2 * v) - 1) ^ 2) =
      8 / ((p - 4) * (p - 2)) := by
  have h4 := sub_pos.mpr hp
  have h2 : 0 < p - 2 := by linarith only [hp]
  have h0 : 0 < p := by linarith only [hp]
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos h4) 0
  have hj := (integrableOn_exp_mul_Ioi (neg_neg_of_pos h2) 0).const_mul (2 : ℝ)
  have hk := integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0
  have hij :
    MeasureTheory.IntegrableOn (fun v => Real.exp (-(p - 4) * v) - 2 * Real.exp (-(p - 2) * v))
      (Set.Ioi 0) :=
    hi.sub hj
  simp only [exp_ray_gap_sq]
  rw [MeasureTheory.integral_add hij hk, MeasureTheory.integral_sub hi hj,
    MeasureTheory.integral_const_mul, integral_exp_ray h4, integral_exp_ray h2, integral_exp_ray h0,
    ray_gap_fraction hp]

end PseudoPrime.Analysis
