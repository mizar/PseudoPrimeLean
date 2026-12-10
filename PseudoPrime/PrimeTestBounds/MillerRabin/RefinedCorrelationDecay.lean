/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierAbsCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbsPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Certified Fourier decay of the refined spline correlation -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The two prefix totals provide the input to the global height and variation estimates. -/
private theorem refined_fourier_prefix_bounds :
    (refinedAbsBlock 0 0 66561).1 ≤ 1735303652981467 ∧
      (refinedAbsBlock 0 0 66561).2.1 ≤ 56946532925212473307 := by
  constructor
  · simpa only [refined_spline_start_zero] using
      VariationCert.abs_prefix_bounds.1.trans
        (by decide : (1726950275098929 : ℤ) ≤ 1735303652981467)
  · simpa only [refined_spline_start_zero] using
      VariationCert.abs_prefix_bounds.2.trans
        (by decide : (56905768017384759887 : ℤ) ≤ 56946532925212473307)

/-- For each real frequency, the angular Fourier transform of the refined correlation
has modulus at most `7.44 / (1 / 4 + t ^ 2)`. The checked variation and absolute sample
height totals give the two estimates used to bound the Fourier term. -/
theorem refined_correlation_decay (t : ℝ) :
    ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2) :=
  refined_correlation_decay_of_prefix refined_fourier_prefix_bounds.1
    refined_fourier_prefix_bounds.2 t

/-- Above angular frequency six in absolute value, the variation bound alone
gives a smaller constant for the correlation transform. -/
theorem refined_correlation_decay_large {t : ℝ} (ht : 6 ≤ |t|) :
    ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 4.2 / (1 / 4 + t ^ 2) := by
  let q := ‖splineAngularFourier refinedSplineLinear t‖
  have hq : |t| * q ≤ 2.04 :=
    refined_fourier_variation_of_prefix refined_fourier_prefix_bounds.1
      refined_fourier_prefix_bounds.2 t
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) (norm_nonneg _)) hq 2
  rw [mul_pow, sq_abs] at hsq
  have ht₂ := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 6) ht 2
  rw [sq_abs] at ht₂
  rw [refined_correlation_frequency, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  change q ^ 2 ≤ _
  apply (le_div_iff₀ (by linarith only [sq_nonneg t] : (0 : ℝ) < 1 / 4 + t ^ 2)).mpr
  nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr ht₂) (sq_nonneg q)]

end PseudoPrime.PrimeTestBounds.MillerRabin
