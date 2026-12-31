/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedRemainderBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSampleData

/-! # Uniform bounds for the integer spline heights and convolution -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified height bound controls every integer convolution coefficient. -/
theorem refined_conv_coeff_coarse (k : ℕ) :
    |refinedSplineConvCoeff k| ≤ 1157116000000000000000000000000000000 := by
  have h :=
    refined_conv_coeff_abs_le k (by norm_num only : (0 : ℤ) ≤ 2000000000000000)
      refined_spline_sample_coarse
  exact h.trans (by norm_num only)

/-- The global weighted remainder bound reduces to the weighted knot heights
once the boundary control values, which fix the jump, are known. -/
theorem refined_remainder_le_of_weighted_samples
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hSample :
      ∀ i : ℕ,
        |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 2.1) :
    ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) := by
  obtain ⟨h₀, h₁⟩ := refined_appendix_jump_bounds hcontrols
  exact
    refined_remainder_bound_of_weighted refined_conv_coeff_coarse h₀.le
      (h₁.le.trans (by norm_num only)) (refined_spline_linear_weighted_le hSample)

end PseudoPrime.PrimeTestBounds.MillerRabin
