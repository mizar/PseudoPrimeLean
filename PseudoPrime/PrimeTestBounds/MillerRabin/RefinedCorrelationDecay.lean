/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierAbsCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbsPrefix

/-! # Certified Fourier decay of the refined spline correlation -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For each real frequency, the angular Fourier transform of the refined correlation
has modulus at most `7.44 / (1 / 4 + t ^ 2)`. The checked variation and absolute sample
height totals give the two estimates used to bound the Fourier term. -/
theorem refined_correlation_decay (t : ℝ) :
    ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2) := by
  apply refined_correlation_decay_of_prefix (t := t)
  · simpa only [refined_spline_start_zero] using
      VariationCert.abs_prefix_bounds.1.trans
        (by decide : (1726950275098929 : ℤ) ≤ 1735303652981467)
  · simpa only [refined_spline_start_zero] using
      VariationCert.abs_prefix_bounds.2.trans
        (by decide : (56905768017384759887 : ℤ) ≤ 56946532925212473307)

end PseudoPrime.PrimeTestBounds.MillerRabin
