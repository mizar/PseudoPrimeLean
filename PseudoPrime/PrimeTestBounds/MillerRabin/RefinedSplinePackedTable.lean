/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution

/-! # Shared page lookup for the refined spline controls -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Read the four Bernstein controls from the shared pages of the convolution.
The coefficient evaluator implements the leading and trailing zero padding. -/
def refinedSplineTableControls (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  refinedSplinePackedControls j

/-- For every cell, the shared pages yield the mathematical Bernstein controls.
The packed evaluator already certifies the individual coefficients and padding. -/
theorem refined_spline_table_controls_eq (j : ℕ) :
    refinedSplineTableControls j = refinedSplineControls j := by
  exact refined_spline_packed_controls_eq j

end PseudoPrime.PrimeTestBounds.MillerRabin
