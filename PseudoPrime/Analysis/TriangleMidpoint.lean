/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.TriangleModulus
import all PseudoPrime.Analysis.TriangleModulus
public import PseudoPrime.Analysis.MidpointQuadrature
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Midpoint bounds for the triangular modulus -/

public section

namespace PseudoPrime.Analysis

/-- Length of the unnormalized Fourier numerator, used to keep the
square root separate from the powers of the height. -/
private noncomputable def radius (t : ℝ) : ℝ :=
  Real.sqrt (triangleEnergy t)

/-- The derivative of the numerator length is nonnegative. -/
private noncomputable def radiusSlope (t : ℝ) : ℝ :=
  t * (1 - Real.cos t) / radius t

/-- The second derivative is obtained from the derivative of R R'. -/
private noncomputable def radiusCurvature (t : ℝ) : ℝ :=
  (1 - Real.cos t + t * Real.sin t - radiusSlope t ^ 2) / radius t

/-- The numerator length is positive away from the origin by sin t < t. -/
private theorem radius_pos {t : ℝ} (ht : 0 < t) : 0 < radius t :=
  Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (Real.sin_lt ht))) (sq_nonneg _))

/-- Between one and two the modulus lower bound controls R.
From two onwards it suffices to keep the component t - sin t. -/
private theorem radius_bounds {t : ℝ} (ht : 1 ≤ t) : t / 3 ≤ radius t ∧ radius t ≤ t ^ 2 / 2 := by
  have hp := zero_lt_one.trans_le ht
  have he : triangleModulus t * t ^ 2 = 2 * radius t := by
    rw [triangleModulus, ite_eq_right hp.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
    rfl
  constructor
  · rcases le_total t 2 with hu | hu
    · have hk : 2 / 3 ≤ triangleModulus t := by
        linarith only [triangleModulus_lower t, pow_le_pow_left₀ hp.le hu 2]
      linarith only [he, mul_le_mul_of_nonneg_right hk (sq_nonneg t),
        mul_le_mul_of_nonneg_right ht hp.le]
    · have hd : t - Real.sin t ≤ radius t := by
        apply Real.le_sqrt_of_sq_le
        exact le_add_of_nonneg_right (sq_nonneg _)
      linarith only [hd, hu, Real.sin_le_one t]
  · linarith only [he, mul_le_mul_of_nonneg_right (triangleModulus_le_one hp.le) (sq_nonneg t)]

/-- The derivative of the square root simplifies by cancelling two. -/
private theorem radius_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt radius (radiusSlope t) t := by
  have hp := Real.sqrt_pos.mp (show 0 < Real.sqrt (triangleEnergy t) from radius_pos ht)
  convert (triangleEnergy_deriv t).sqrt hp.ne' using 1
  · rfl
  unfold radiusSlope radius
  rw [show 2 * t * (1 - Real.cos t) = 2 * (t * (1 - Real.cos t)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- Differentiate the quotient R' and replace its numerator by R R'. -/
private theorem slope_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt radiusSlope (radiusCurvature t) t := by
  have h := (hasDerivAt_id' t).mul ((Real.hasDerivAt_cos t).const_sub 1)
  have hp := (radius_pos ht).ne'
  have he : t * (1 - Real.cos t) = radiusSlope t * radius t := (div_mul_cancel₀ _ hp).symm
  convert h.div (radius_deriv ht) hp using 1
  · rfl
  simp only [Pi.mul_apply, one_mul, neg_neg]
  unfold radiusCurvature
  rw [he, div_eq_div_iff hp (pow_ne_zero 2 hp)]
  ring

/-- On t ≥ 1 the lower radius bound gives R' ≤ 6 and R'' ≤ 9.
Dropping the negative square costs nothing in this one-sided estimate. -/
private theorem radius_control {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ radiusSlope t ∧ radiusSlope t ≤ 6 ∧ radiusCurvature t ≤ 9 := by
  have hp := zero_lt_one.trans_le ht
  have hr := radius_pos hp
  have hu := (radius_bounds ht).1
  have hd := Real.neg_one_le_cos t
  unfold radiusCurvature
  refine
    ⟨div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (Real.cos_le_one t))) hr.le,
      (div_le_iff₀ hr).mpr ?_, (div_le_iff₀ hr).mpr ?_⟩
  · linarith only [hu, mul_le_mul_of_nonneg_left hd hp.le]
  · linarith only [hu, hd, ht, sq_nonneg (radiusSlope t),
      mul_le_mul_of_nonneg_left (Real.sin_le_one t) hp.le]

/-- The integrand for the zeroth logarithmic weight. -/
private noncomputable def density (t : ℝ) : ℝ :=
  triangleModulus t * (1 / t)

/-- The first derivative of the unweighted density. -/
private noncomputable def densitySlope (t : ℝ) : ℝ :=
  2 * radiusSlope t * t⁻¹ ^ 3 - 6 * radius t * t⁻¹ ^ 4

/-- The second derivative of the unweighted density. -/
private noncomputable def densityCurvature (t : ℝ) : ℝ :=
  2 * radiusCurvature t * t⁻¹ ^ 3 - 12 * radiusSlope t * t⁻¹ ^ 4 + 24 * radius t * t⁻¹ ^ 5

/-- Rewrite the density locally using R and differentiate the inverse cube. -/
private theorem density_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt density (densitySlope t) t := by
  have hi : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t⁻¹ ^ 2)) t := by
    simpa only [inv_pow] using hasDerivAt_inv ht.ne'
  have he : density =ᶠ[nhds t] (fun y ↦ 2 * radius y * y⁻¹ ^ 3) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    rw [density, triangleModulus, ite_eq_right hy.ne', radius]
    ring
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert ((radius_deriv ht).const_mul 2).mul (hi.pow 3) using 1
  norm_num only [densitySlope, Nat.cast_ofNat, Pi.pow_apply]
  ring

/-- Differentiate the slope on the positive axis. -/
private theorem density_slope_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt densitySlope (densityCurvature t) t := by
  have hi : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t⁻¹ ^ 2)) t := by
    simpa only [inv_pow] using hasDerivAt_inv ht.ne'
  convert
    (((slope_deriv ht).const_mul 2).mul (hi.pow 3)).sub
      (((radius_deriv ht).const_mul 6).mul (hi.pow 4)) using
    1
  · rfl
  norm_num only [densityCurvature, Nat.cast_ofNat, Pi.pow_apply]
  ring

/-- The slope is at most 12/t³ and the curvature at most 30/t³.
The mixed term in the curvature is nonpositive. -/
private theorem density_control {t : ℝ} (ht : 1 ≤ t) :
    densitySlope t ≤ 12 * t⁻¹ ^ 3 ∧ densityCurvature t ≤ 30 * t⁻¹ ^ 3 := by
  have hp := zero_lt_one.trans_le ht
  have hi := (inv_pos.mpr hp).le
  obtain ⟨hs, hu, hc⟩ := radius_control ht
  have he : t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 := by
    rw [show t⁻¹ ^ 5 = t⁻¹ ^ 2 * t⁻¹ ^ 3 by ring, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne',
      one_pow, one_mul]
  unfold densitySlope densityCurvature
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hi 3),
      mul_nonneg (radius_pos hp).le (pow_nonneg hi 4)]
  · linarith only [he, mul_le_mul_of_nonneg_right hc (pow_nonneg hi 3),
      mul_nonneg hs (pow_nonneg hi 4),
      mul_le_mul_of_nonneg_right (radius_bounds ht).2 (pow_nonneg hi 5)]

/-- With weight b + d log t the product rule adds at most 24d/t³ to
the curvature bound on the middle range. -/
private theorem weighted_control {a t b d : ℝ} (ha : 1 ≤ a) (ht : a ≤ t) (hu : t ≤ 20) (hb : 0 ≤ b)
    (hd : 0 ≤ d) :
    densityCurvature t * (b + d * Real.log t) + 2 * densitySlope t * (d * t⁻¹) -
        density t * (d * t⁻¹ ^ 2) ≤
      (30 * b + 114 * d) * a⁻¹ ^ 3 := by
  have hp := zero_lt_one.trans_le (ha.trans ht)
  have hi := (inv_pos.mpr hp).le
  have h₁ := density_control (ha.trans ht)
  have hg : Real.log t ≤ 3 := by
    apply (Real.log_le_iff_le_exp hp).mpr
    have he := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 3
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at he
    linarith only [he, hu]
  have hw := add_nonneg hb (mul_nonneg hd (Real.log_nonneg (ha.trans ht)))
  have hc : 0 ≤ density t := mul_nonneg (triangleModulus_pos hp).le (one_div_nonneg.mpr hp.le)
  have hs :=
    mul_le_mul h₁.1 (inv_le_one_of_one_le₀ (ha.trans ht)) hi
      (mul_nonneg (by norm_num only) (pow_nonneg hi 3))
  apply
    le_trans _
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi (inv_anti₀ (zero_lt_one.trans_le ha) ht) 3)
        (show 0 ≤ 30 * b + 114 * d by linarith only [hb, hd]))
  linarith only [mul_le_mul_of_nonneg_right h₁.2 hw,
    mul_le_mul_of_nonneg_left hg (mul_nonneg hd (pow_nonneg hi 3)), mul_le_mul_of_nonneg_left hs hd,
    mul_nonneg hc (mul_nonneg hd (pow_nonneg hi 2))]

/-- For b,d ≥ 0 and a cell inside [1,20], the midpoint rule for
K(t)(b+d log t)/t has upper error at most (30b+114d) h³/(24a³).
Only an upper curvature bound is needed. -/
theorem triangle_midpoint {a z b d : ℝ} (ha : 1 ≤ a) (hz : z ≤ 20) (haz : a ≤ z) (hb : 0 ≤ b)
    (hd : 0 ≤ d) :
    let m := (a + z) / 2
    (∫ t in a..z, triangleModulus t * ((b + d * Real.log t) / t)) ≤
      (z - a) * (triangleModulus m * ((b + d * Real.log m) / m)) +
        ((30 * b + 114 * d) * a⁻¹ ^ 3) * (z - a) ^ 3 / 24 := by
  let w := fun t : ℝ ↦ b + d * Real.log t
  let f := fun t : ℝ ↦ density t * w t
  let g := fun t : ℝ ↦ densitySlope t * w t + density t * (d * t⁻¹)
  let k := fun t : ℝ ↦
    densityCurvature t * w t + 2 * densitySlope t * (d * t⁻¹) - density t * (d * t⁻¹ ^ 2)
  have hp (t : ℝ) (ht : t ∈ Set.Icc a z) : 0 < t := zero_lt_one.trans_le (ha.trans ht.1)
  have hw (t : ℝ) (ht : t ∈ Set.Icc a z) : HasDerivAt w (d * t⁻¹) t :=
    ((Real.hasDerivAt_log (hp t ht).ne').const_mul d).const_add b
  have hf (t : ℝ) (ht : t ∈ Set.Icc a z) : HasDerivAt f (g t) t :=
    (density_deriv (hp t ht)).mul (hw t ht)
  have hg (t : ℝ) (ht : t ∈ Set.Icc a z) : HasDerivAt g (k t) t := by
    have hi : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t⁻¹ ^ 2)) t := by
      simpa only [inv_pow] using hasDerivAt_inv (hp t ht).ne'
    convert
      ((density_slope_deriv (hp t ht)).mul (hw t ht)).add
        ((density_deriv (hp t ht)).mul (hi.const_mul d)) using
      1
    dsimp only [k]
    ring
  have h :=
    midpoint_integral_lower_of_second_deriv_ge (M := (30 * b + 114 * d) * a⁻¹ ^ 3) haz
      (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ (hg t ht).neg)
      (fun _ ht ↦ neg_le_neg (weighted_control ha ht.1 (ht.2.trans hz) hb hd))
  have he : f = fun t ↦ triangleModulus t * ((b + d * Real.log t) / t) := by
    funext t
    dsimp only [f, density, w]
    ring
  simp only [he, Pi.neg_apply, intervalIntegral.integral_neg] at h
  dsimp only
  linarith only [h]

end PseudoPrime.Analysis
