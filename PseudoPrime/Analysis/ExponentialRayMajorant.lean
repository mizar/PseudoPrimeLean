/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialRayVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit root mean square bound on an exponential ray -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- If the probability density has rate p > 4, then the first
moment of exp(2v)−1 is at most the square root of its second moment.
Apply the three-rate inequality with all rates equal to p. -/
private theorem ray_gap_mean {p : ℝ} (hp : 4 < p) :
    (p * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-p * v) * (Real.exp (2 * v) - 1)) ≤
      Real.sqrt (8 / ((p - 4) * (p - 2))) := by
  apply Real.le_sqrt_of_sq_le
  rw [← ray_gap_variance hp]
  exact
    ray_first_sq_le_second (f := fun v => Real.exp (2 * v) - 1) (by linarith only [hp]) (by ring)
      (integrableOn_ray_gap hp) (integrableOn_ray_gap_sq hp)

/-- For nonnegative A,B and p > 4 the normalized integral of the
expanded quadratic is at most (A+B sqrt(8/((p−4)(p−2))))². Use
the exact second moment, the first moment bound and normalization.
The expanded form keeps all three integrable terms explicit. -/
private theorem ray_quadratic_bound {p A B : ℝ} (hp : 4 < p) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    p *
        (A ^ 2 * (1 / p) +
          2 * A * B * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-p * v) * (Real.exp (2 * v) - 1)) +
          B ^ 2 * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-p * v) * (Real.exp (2 * v) - 1) ^ 2)) ≤
      (A + B * Real.sqrt (8 / ((p - 4) * (p - 2)))) ^ 2 := by
  have h0 : 0 < p := by linarith only [hp]
  have hv :=
    div_nonneg (by norm_num only : (0 : ℝ) ≤ 8)
      (mul_nonneg (sub_pos.mpr hp).le (by linarith only [hp] : 0 ≤ p - 2))
  have h1 := mul_le_mul_of_nonneg_left (ray_gap_mean hp) (mul_nonneg (mul_nonneg zero_le_two ha) hb)
  rw [mul_add, mul_add, mul_left_comm p (A ^ 2), ← div_eq_mul_one_div, div_self h0.ne',
    mul_left_comm p (B ^ 2), ray_gap_variance hp, add_sq, mul_pow, Real.sq_sqrt hv]
  linarith only [h1]

/-- If an integrable function g on (0,∞) is bounded by exp(−pv)
times the square of A+B(exp(2v)−1), with A,B nonnegative and p > 4,
then its integral times p is bounded by the square of an explicit
two-term expression. Expand the majorant before integrating.
This avoids any numerical quadrature of the exponential tail. -/
theorem ray_majorant {p A B : ℝ} {g : ℝ → ℝ} (hp : 4 < p) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hi : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (hg : ∀ v : ℝ, 0 < v → g v ≤ Real.exp (-p * v) * (A + B * (Real.exp (2 * v) - 1)) ^ 2) :
    (p * ∫ v in Set.Ioi (0 : ℝ), g v) ≤ (A + B * Real.sqrt (8 / ((p - 4) * (p - 2)))) ^ 2 := by
  have h0 : 0 < p := by linarith only [hp]
  have hc := (integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0).const_mul (A ^ 2)
  have hl := (integrableOn_ray_gap hp).const_mul (2 * A * B)
  have hs := (integrableOn_ray_gap_sq hp).const_mul (B ^ 2)
  have hcl :
    MeasureTheory.IntegrableOn
      (fun v =>
        A ^ 2 * Real.exp (-p * v) + 2 * A * B * (Real.exp (-p * v) * (Real.exp (2 * v) - 1)))
      (Set.Ioi 0) :=
    hc.add hl
  have hm :=
    MeasureTheory.setIntegral_mono_on hi (hcl.add hs) measurableSet_Ioi
      (fun v hv =>
        (hg v hv).trans
          (by
            simp only [Pi.add_apply]; exact le_of_eq (by ring)))
  simp only [Pi.add_apply] at hm
  rw [MeasureTheory.integral_add hcl hs, MeasureTheory.integral_add hc hl,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_exp_ray h0] at hm
  exact (mul_le_mul_of_nonneg_left hm h0.le).trans (ray_quadratic_bound hp ha hb)

end PseudoPrime.Analysis
