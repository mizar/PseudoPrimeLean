/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPartition
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # A finite convolution block at the spline boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Exact signed convolution for coefficient 66557 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 189126032242447096330571775 := by
  apply boundary_partition_check_eq
    (rows := [⟨254, 0, 517⟩, ⟨2, 0, 516⟩, ⟨126, 1, 516⟩, ⟨2, 1, 515⟩,
      ⟨126, 2, 515⟩, ⟨2, 2, 514⟩, ⟨126, 3, 514⟩, ⟨2, 3, 513⟩,
      ⟨126, 4, 513⟩, ⟨2, 4, 512⟩, ⟨126, 5, 512⟩, ⟨2, 5, 511⟩,
      ⟨126, 6, 511⟩, ⟨2, 6, 510⟩, ⟨126, 7, 510⟩, ⟨2, 7, 509⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
