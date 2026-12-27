/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cauchy-Schwarz for three rates on a half-line -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For any positive parameter p the integral of exp(−pv) on (0,∞)
is its reciprocal. This normalizes both orientations of a one-sided
average, including the comparison with the main term. -/
theorem integral_exp_ray {p : ℝ} (hp : 0 < p) :
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (-p * v)) = 1 / p := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hp) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- If c is the midpoint of rates r and p, the product of the two
exponentials is the square at c. This gives the pointwise quadratic
inequality with a free real testing coefficient z. -/
private theorem ray_moment_point {p c r : ℝ} (he : 2 * c = r + p) (z u v : ℝ) :
    2 * z * (Real.exp (-c * v) * u) ≤ Real.exp (-r * v) * u ^ 2 + z ^ 2 * Real.exp (-p * v) := by
  have hh : Real.exp (-c * v) ^ 2 = Real.exp (-r * v) * Real.exp (-p * v) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by nlinarith only [congrArg (· * v) he])
  rw [← mul_le_mul_iff_of_pos_right (Real.exp_pos (-p * v))]
  nlinarith only [sq_nonneg (Real.exp (-c * v) * u - z * Real.exp (-p * v)),
    congrArg (· * u ^ 2) hh]

/-- Let p be positive and 2c = r+p. If both indicated integrands
on (0,∞) are integrable, then twice z times the integral at c is at
most the second moment at r plus z²/p. Integrate the pointwise
quadratic inequality and use the exact exponential normalization. -/
private theorem ray_moment_le {p c r : ℝ} {f : ℝ → ℝ} (hp : 0 < p) (he : 2 * c = r + p)
    (hi : MeasureTheory.IntegrableOn (fun v => Real.exp (-c * v) * f v) (Set.Ioi 0))
    (hs : MeasureTheory.IntegrableOn (fun v => Real.exp (-r * v) * f v ^ 2) (Set.Ioi 0)) (z : ℝ) :
    2 * z * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-c * v) * f v) ≤
      (∫ v in Set.Ioi (0 : ℝ), Real.exp (-r * v) * f v ^ 2) + z ^ 2 * (1 / p) := by
  have hq := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).const_mul (z ^ 2)
  have h :=
    MeasureTheory.integral_mono (hi.const_mul (2 * z)) (hs.add hq)
      (fun v => ray_moment_point he z (f v) v)
  simp only [Pi.add_apply] at h
  rw [MeasureTheory.integral_add hs hq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_exp_ray hp] at h
  exact h

/-- Let p > 0, 2c = r+p, and assume convergence of the exponentially
weighted first moment at c and second moment at r. The square of p
times the first integral is at most p times the second integral.
Set the free coefficient equal to the normalized first moment.
This form covers both signs with the same rate identity. -/
theorem ray_first_sq_le_second {p c r : ℝ} {f : ℝ → ℝ} (hp : 0 < p) (he : 2 * c = r + p)
    (hi : MeasureTheory.IntegrableOn (fun v => Real.exp (-c * v) * f v) (Set.Ioi 0))
    (hs : MeasureTheory.IntegrableOn (fun v => Real.exp (-r * v) * f v ^ 2) (Set.Ioi 0)) :
    (p * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-c * v) * f v) ^ 2 ≤
      p * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-r * v) * f v ^ 2 := by
  let m := ∫ v in Set.Ioi (0 : ℝ), Real.exp (-c * v) * f v
  have h := mul_le_mul_of_nonneg_right (ray_moment_le hp he hi hs (p * m)) hp.le
  rw [add_mul, mul_assoc ((p * m) ^ 2), one_div, inv_mul_cancel₀ hp.ne', mul_one] at h
  unfold m at h
  linarith only [h]

end PseudoPrime.Analysis
