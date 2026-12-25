/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalGammaRay

/-! # The scalar Mellin transform of the cosine complement -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a shape in the unit interval, the duplication identity for sine
turns the reflected half-shape product into the full-shape product. -/
private theorem reflected_half_product {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.Gamma (1 - p / 2) * Real.Gamma (p / 2) =
      2 * (Real.Gamma p * Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2)) := by
  have hs :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp.1)
      (mul_lt_of_lt_one_right Real.pi_pos hp.2)
  have ht :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos (mul_pos Real.pi_pos hp.1))
      ((half_lt_self (mul_pos Real.pi_pos hp.1)).trans (mul_lt_of_lt_one_right Real.pi_pos hp.2))
  rw [mul_comm, Real.Gamma_mul_Gamma_one_sub, Real.Gamma_mul_Gamma_one_sub, ← mul_div_assoc,
    div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff ht.ne' hs.ne',
    show Real.sin (Real.pi * p) = 2 * Real.sin (Real.pi * p / 2) * Real.cos (Real.pi * p / 2) by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]]
  ring

/-- The damped complement has a positive transform in row order, so
Fubini evaluates the undamped integral after reversing the variables. -/
private theorem cosine_laplace_swap {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    2 *
        (∫ u in Set.Ioi (0 : ℝ),
          ∫ s in Set.Ioi (0 : ℝ), s ^ p * (Real.exp (-(s * u)) * (1 - Real.cos u))) =
      Real.Gamma (1 - p / 2) * Real.Gamma (p / 2) := by
  have hr (s : ℝ) (hs : 0 < s) :
    (∫ u in Set.Ioi (0 : ℝ), s ^ p * (Real.exp (-(s * u)) * (1 - Real.cos u))) =
      s ^ p * (1 / (s * (1 + s ^ 2))) := by
    rw [MeasureTheory.integral_const_mul, damped_complement hs]
  have he := quadratic_gamma_ray hp
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hr] at he
  rw [positive_ray_swap] at he
  · exact he
  · exact
      (measurable_fst.pow_const p).mul
        ((measurable_fst.mul measurable_snd).neg.exp.mul (measurable_const.sub measurable_snd.cos))
  · exact fun s hs u _ ↦
      mul_nonneg (Real.rpow_nonneg hs.le _)
        (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one u)))
  · intro s hs
    rw [hr s hs]
    exact
      mul_pos (Real.rpow_pos_of_pos hs _)
        (one_div_pos.mpr (mul_pos hs (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg s))))
  · apply pos_of_mul_pos_right _ (zero_le_two : (0 : ℝ) ≤ 2)
    rw [he]
    exact
      mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr ((half_lt_self hp.1).trans hp.2)))
        (Real.Gamma_pos_of_pos (half_pos hp.1))

/-- For positive frequency parameter u, the column integral is the
undamped complement times the Gamma factor at the shifted shape. -/
private theorem cosine_column {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    (∫ s in Set.Ioi (0 : ℝ), s ^ p * (Real.exp (-(s * u)) * (1 - Real.cos u))) =
      Real.Gamma (p + 1) * (u ^ (-p - 1) * (1 - Real.cos u)) := by
  have h := gamma_laplace_ray (add_pos hp zero_lt_one) hu
  rw [add_sub_cancel_right, neg_add, ← sub_eq_add_neg] at h
  simp only [← mul_assoc, mul_comm _ u]
  rw [MeasureTheory.integral_mul_const, h, mul_comm _ (Real.Gamma _)]

/-- In the positive unit strip the scalar cosine complement has Mellin
transform Γ(1-p) cos(πp/2) after multiplication by p. The proof cancels
the positive Gamma factor from the two evaluations of the Laplace integral. -/
theorem mellin_cosine_unit {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * (∫ u in Set.Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.cos u)) =
      Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) := by
  have h := cosine_laplace_swap hp
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun _ hu ↦ cosine_column hp.1 hu),
    MeasureTheory.integral_const_mul, Real.Gamma_add_one hp.1.ne', reflected_half_product hp] at h
  apply mul_left_cancel₀ (Real.Gamma_pos_of_pos hp.1).ne'
  linear_combination h / 2

/-- Scaling by a positive distance multiplies the scalar integral by
its p-th power, by substitution on the positive ray. -/
private theorem mellin_cosine_scale {p x : ℝ} (hx : 0 < x) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.cos (u * x))) =
      x ^ p * ∫ u in Set.Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.cos u) := by
  have h :=
    MeasureTheory.integral_comp_mul_right_Ioi (fun u : ℝ ↦ u ^ (-p - 1) * (1 - Real.cos u)) 0 hx
  rw [zero_mul, smul_eq_mul] at h
  have he : x ^ (-p - 1) * x ^ p = x⁻¹ := by
    rw [← Real.rpow_add hx, sub_add_eq_add_sub, neg_add_cancel, zero_sub, Real.rpow_neg_one]
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hx (-p - 1)).ne'
  rw [← mul_assoc, he, ← h, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [Real.mul_rpow (Set.mem_Ioi.mp hu).le hx.le, ← mul_assoc, mul_comm (x ^ (-p - 1))]

/-- For every real distance, including zero, the scaled cosine complement
integrates to its absolute p-th power times the universal Gamma factor.
Evenness and the positive scaling law handle both signs. -/
theorem mellin_cosine_complement {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    p * (∫ u in Set.Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.cos (u * x))) =
      Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * |x| ^ p := by
  by_cases hx : x = 0
  · simp only [hx, mul_zero, Real.cos_zero, sub_self, MeasureTheory.integral_zero, abs_zero,
      Real.zero_rpow hp.1.ne']
  have he (u : ℝ) : Real.cos (u * x) = Real.cos (u * |x|) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  simp only [he]
  rw [mellin_cosine_scale (abs_pos.mpr hx), ← mellin_cosine_unit hp, mul_assoc, mul_comm (|x| ^ p)]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
