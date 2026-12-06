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
/-- Exact signed convolution for coefficient 66557 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -216782587074656644976354636 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 48, 469⟩, ⟨2, 48, 468⟩, ⟨126, 49, 468⟩, ⟨2, 49, 467⟩,
      ⟨126, 50, 467⟩, ⟨2, 50, 466⟩, ⟨126, 51, 466⟩, ⟨2, 51, 465⟩,
      ⟨126, 52, 465⟩, ⟨2, 52, 464⟩, ⟨126, 53, 464⟩, ⟨2, 53, 463⟩,
      ⟨126, 54, 463⟩, ⟨2, 54, 462⟩, ⟨126, 55, 462⟩, ⟨2, 55, 461⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
