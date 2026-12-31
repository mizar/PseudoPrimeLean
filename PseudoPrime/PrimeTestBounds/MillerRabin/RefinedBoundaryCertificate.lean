/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePrefixConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientProof
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup

/-! # Exact boundary controls from four certified coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exact Bernstein controls on cell 66559, immediately left of zero.
Read four signed coefficients of the checked square.
The continuity and Fourier estimates use these controls at the Appendix A boundary. -/
theorem refined_boundary_controls_certified :
    refinedSplineControls 66559 =
      (63133706173457548083536370178480405, 63135521918439741270570670135080546,
        63137337658093746726095595679475616, 63139153392409262845109844402159978) := by
  rw [← checked_controls_eq]
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
