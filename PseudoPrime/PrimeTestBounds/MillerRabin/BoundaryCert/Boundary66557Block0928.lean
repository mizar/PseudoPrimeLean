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
/-- Exact signed convolution for coefficient 66557 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -731624266791663274078062346 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 464, 53⟩, ⟨2, 464, 52⟩, ⟨126, 465, 52⟩, ⟨2, 465, 51⟩,
      ⟨126, 466, 51⟩, ⟨2, 466, 50⟩, ⟨126, 467, 50⟩, ⟨2, 467, 49⟩,
      ⟨126, 468, 49⟩, ⟨2, 468, 48⟩, ⟨126, 469, 48⟩, ⟨2, 469, 47⟩,
      ⟨126, 470, 47⟩, ⟨2, 470, 46⟩, ⟨126, 471, 46⟩, ⟨2, 471, 45⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
