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
/-- Exact signed convolution for coefficient 66556 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1428651875636225241932397500053 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 384, 133⟩, ⟨3, 384, 132⟩, ⟨125, 385, 132⟩, ⟨3, 385, 131⟩,
      ⟨125, 386, 131⟩, ⟨3, 386, 130⟩, ⟨125, 387, 130⟩, ⟨3, 387, 129⟩,
      ⟨125, 388, 129⟩, ⟨3, 388, 128⟩, ⟨125, 389, 128⟩, ⟨3, 389, 127⟩,
      ⟨125, 390, 127⟩, ⟨3, 390, 126⟩, ⟨125, 391, 126⟩, ⟨3, 391, 125⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
