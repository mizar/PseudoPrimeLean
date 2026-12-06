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
/-- Exact signed convolution for coefficient 66556 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -732624161230646137410074928 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 464, 53⟩, ⟨3, 464, 52⟩, ⟨125, 465, 52⟩, ⟨3, 465, 51⟩,
      ⟨125, 466, 51⟩, ⟨3, 466, 50⟩, ⟨125, 467, 50⟩, ⟨3, 467, 49⟩,
      ⟨125, 468, 49⟩, ⟨3, 468, 48⟩, ⟨125, 469, 48⟩, ⟨3, 469, 47⟩,
      ⟨125, 470, 47⟩, ⟨3, 470, 46⟩, ⟨125, 471, 46⟩, ⟨3, 471, 45⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
