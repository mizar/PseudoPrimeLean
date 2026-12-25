/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCosineLaplace

/-! # A rational Mellin integral from two Gamma integrals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a positive rate and shape, rewriting the scaling factor in the
Gamma integral exposes the negative power used in both Laplace transforms. -/
theorem gamma_laplace_ray {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(s * t))) = s ^ (-a) * Real.Gamma a := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hs, one_div, Real.inv_rpow hs.le,
    Real.rpow_neg hs.le]

/-- For shape between zero and one, integrating in row order
of the product kernel gives the product of complementary Gamma values. -/
private theorem gamma_product_rows {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ s in Set.Ioi (0 : ℝ),
        ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(s * t)) * Real.exp (-s)) =
      Real.Gamma (1 - a) * Real.Gamma a := by
  have h := gamma_laplace_ray (sub_pos.mpr ha.2) zero_lt_one
  rw [Real.one_rpow, one_mul, sub_right_comm, sub_self, zero_sub] at h
  simp only [one_mul] at h
  rw [← h, ← MeasureTheory.integral_mul_const]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [MeasureTheory.integral_mul_const, gamma_laplace_ray ha.1 hs, mul_right_comm]

/-- Combining both exponentials gives the reciprocal of one plus the
column parameter, which is the denominator of the rational integral. -/
private theorem gamma_product_column (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(s * t)) * Real.exp (-s)) =
      t ^ (a - 1) / (1 + t) := by
  have he (s : ℝ) : -(s * t) + -s = -(1 + t) * s := by ring
  simp only [mul_assoc, ← Real.exp_add, he]
  rw [MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos zero_lt_one ht)), mul_zero, Real.exp_zero,
    neg_div_neg_eq, mul_one_div]

/-- For shape in the unit interval, reversing the order in the positive
Gamma product yields Euler's integral on the positive ray. -/
theorem gamma_product_ray {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) / (1 + t)) = Real.Gamma (1 - a) * Real.Gamma a := by
  rw [← gamma_product_rows ha, positive_ray_swap]
  · exact
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        (gamma_product_column a ht).symm
  · exact
      ((measurable_snd.pow_const (a - 1)).mul (measurable_fst.mul measurable_snd).neg.exp).mul
        measurable_fst.neg.exp
  · exact fun s _ t ht ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) (Real.exp_pos _).le
  · intro s hs
    rw [MeasureTheory.integral_mul_const, gamma_laplace_ray ha.1 hs]
    exact
      mul_pos (mul_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos ha.1)) (Real.exp_pos _)
  · rw [gamma_product_rows ha]
    exact mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr ha.2)) (Real.Gamma_pos_of_pos ha.1)

/-- Squaring the integration variable halves the shape and introduces
the factor two in the rational Mellin transform of the damped complement. -/
theorem quadratic_gamma_ray {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (∫ s in Set.Ioi (0 : ℝ), s ^ p * (1 / (s * (1 + s ^ 2)))) =
      Real.Gamma (1 - p / 2) * Real.Gamma (p / 2) := by
  have hh : p / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hp.1, (half_lt_self hp.1).trans hp.2⟩
  rw [← gamma_product_ray hh, ←
    MeasureTheory.integral_comp_rpow_Ioi (fun t : ℝ ↦ t ^ (p / 2 - 1) / (1 + t))
      (two_ne_zero : (2 : ℝ) ≠ 0),
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  dsimp only
  rw [smul_eq_mul, abs_of_pos two_pos, ← Real.rpow_mul hs'.le, show 2 * (p / 2 - 1) = p - 2 by ring,
    mul_one_div, ← mul_div_assoc (2 * s ^ ((2 : ℝ) - 1)), mul_assoc, ← Real.rpow_add hs',
    show 2 - 1 + (p - 2) = p - 1 by ring, Real.rpow_sub_one hs'.ne', Real.rpow_two,
    div_mul_eq_div_div, mul_div_assoc]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
