/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighPrincipalError
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianLaplaceMoment
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # Logarithmic coordinates of the principal remainder moments -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Negated logarithm maps the interval below the reciprocal cutoff to the log tail. -/
private theorem neg_log_image_low {X : ℝ} (hX : 0 < X) :
    (fun u : ℝ ↦ -Real.log u) '' Set.Ioo 0 X⁻¹ = Set.Ioi (Real.log X) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := Real.log_lt_log hu.1 hu.2
    rw [Real.log_inv] at h
    apply Set.mem_Ioi.mpr
    simpa only [neg_neg] using neg_lt_neg h
  · intro ht
    refine ⟨Real.exp (-t), ⟨Real.exp_pos _, ?_⟩, ?_⟩
    · rw [← Real.exp_log (inv_pos.mpr hX), Real.log_inv]
      exact Real.exp_lt_exp.mpr (neg_lt_neg ht)
    · change -Real.log (Real.exp (-t)) = t
      rw [Real.log_exp, neg_neg]

/-- The small-argument remainder moment becomes the exponential tail of the absolute
derivative polynomial. This is the first integral in H27 before translation. -/
public theorem reflected_low_abs_moment (D : Polynomial ℝ) (d b : ℝ) {X : ℝ} (hX : 0 < X) :
    (∫ u in (0 : ℝ)..X⁻¹, u ^ (d - 1) * |D.eval (b - Real.log u)|) =
      ∫ t in Set.Ioi (Real.log X), Real.exp (-d * t) * |D.eval (b + t)| := by
  let g := fun t : ℝ ↦ Real.exp (-d * t) * |D.eval (b + t)|
  have hd (u : ℝ) (hu : u ∈ Set.Ioo 0 X⁻¹) :
    HasDerivWithinAt (fun v : ℝ ↦ -Real.log v) (-u⁻¹) (Set.Ioo 0 X⁻¹) u :=
    (Real.hasDerivAt_log hu.1.ne').neg.hasDerivWithinAt
  have hi : Set.InjOn (fun u : ℝ ↦ -Real.log u) (Set.Ioo 0 X⁻¹) := fun _ hu _ hv he ↦
    Real.log_injOn_pos hu.1 hv.1 (neg_injective he)
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi g
  rw [neg_log_image_low hX] at h
  rw [intervalIntegral.integral_of_le (inv_pos.mpr hX).le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, h]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hp : 0 < u := hu.1
  simp only [g, abs_neg, abs_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul, sub_eq_add_neg]
  rw [show -d * -Real.log u = Real.log u * d by ring, ← Real.rpow_def_of_pos hp, ← mul_assoc, ←
    Real.rpow_neg_one, ← Real.rpow_add hp]
  congr 2
  ring

/-- The reflected logarithm carries the large-argument domain to a bounded interval. -/
private theorem reflect_log_image {X b : ℝ} (hX : 0 < X) :
    (fun u : ℝ ↦ b - Real.log u) '' Set.Ioo X⁻¹ (Real.exp b) = Set.Ioo 0 (b + Real.log X) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hp := (inv_pos.mpr hX).trans hu.1
    have h₁ := Real.log_lt_log hp hu.2
    have h₂ := Real.log_lt_log (inv_pos.mpr hX) hu.1
    rw [Real.log_exp] at h₁
    rw [Real.log_inv] at h₂
    exact ⟨sub_pos.mpr h₁, (sub_lt_sub_left h₂ b).trans_eq (sub_neg_eq_add _ _)⟩
  · intro ht
    refine ⟨Real.exp (b - t), ⟨?_, ?_⟩, ?_⟩
    · rw [← Real.exp_log (inv_pos.mpr hX), Real.log_inv]
      exact Real.exp_lt_exp.mpr (neg_lt_sub_iff_lt_add.mpr ((add_comm b (Real.log X)) ▸ ht.2))
    · exact Real.exp_lt_exp.mpr (sub_lt_self b ht.1)
    · change b - Real.log (Real.exp (b - t)) = t
      rw [Real.log_exp, sub_sub_cancel]

/-- The large-argument moment in H27 remains an integral over a finite interval.
This substitution only requires positive endpoints and imposes no upper bound on `d`. -/
public theorem reflected_high_abs_moment (D : Polynomial ℝ) (d b : ℝ) {X : ℝ} (hX : 0 < X)
    (hcut : X⁻¹ ≤ Real.exp b) :
    (∫ u in X⁻¹..Real.exp b, u⁻¹ ^ 2 * (u ^ (d - 1) * |D.eval (b - Real.log u)|)) =
      Real.exp ((d - 2) * b) *
        ∫ t in (0 : ℝ)..(b + Real.log X), Real.exp (-(d - 2) * t) * |D.eval t| := by
  let g := fun t : ℝ ↦ Real.exp ((d - 2) * (b - t)) * |D.eval t|
  have hd (u : ℝ) (hu : u ∈ Set.Ioo X⁻¹ (Real.exp b)) :
    HasDerivWithinAt (fun v : ℝ ↦ b - Real.log v) (-u⁻¹) (Set.Ioo X⁻¹ (Real.exp b)) u := by
    change HasDerivWithinAt ((fun _ : ℝ ↦ b) - Real.log) (-u⁻¹) _ u
    simpa only [zero_sub] using
      ((hasDerivAt_const u b).sub
          (Real.hasDerivAt_log ((inv_pos.mpr hX).trans hu.1).ne')).hasDerivWithinAt
  have hi : Set.InjOn (fun u : ℝ ↦ b - Real.log u) (Set.Ioo X⁻¹ (Real.exp b)) := fun _ hu _ hv he ↦
    Real.log_injOn_pos ((inv_pos.mpr hX).trans hu.1) ((inv_pos.mpr hX).trans hv.1)
      (sub_right_injective he)
  have hj := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi g
  rw [reflect_log_image hX] at hj
  have htop : 0 ≤ b + Real.log X := by
    have h := Real.log_le_log (inv_pos.mpr hX) hcut
    rw [Real.log_inv, Real.log_exp] at h
    exact neg_le_iff_add_nonneg.mp h
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htop,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hcut,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ u in Set.Ioo X⁻¹ (Real.exp b), |-u⁻¹| • g (b - Real.log u) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hp := (inv_pos.mpr hX).trans hu.1
      simp only [g, abs_neg, abs_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul, sub_sub_cancel]
      have he : u⁻¹ ^ (2 : ℕ) = u ^ (-2 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_neg_one, ← Real.rpow_mul hp.le]
        norm_num only
      rw [mul_comm (d - 2) (Real.log u), ← Real.rpow_def_of_pos hp, ← mul_assoc, ← mul_assoc, he, ←
        Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 2
      ring
    _ = ∫ t in Set.Ioo 0 (b + Real.log X), g t := hj.symm
    _ = _ := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro t _
      dsimp only [g]
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, neg_mul, mul_assoc]

end PseudoPrime.PrimeTestBounds.MillerRabin
