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
/-- Exact signed convolution for coefficient 66556 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 382817497933406552462580161396171 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 312, 205⟩, ⟨3, 312, 204⟩, ⟨125, 313, 204⟩, ⟨3, 313, 203⟩,
      ⟨125, 314, 203⟩, ⟨3, 314, 202⟩, ⟨125, 315, 202⟩, ⟨3, 315, 201⟩,
      ⟨125, 316, 201⟩, ⟨3, 316, 200⟩, ⟨125, 317, 200⟩, ⟨3, 317, 199⟩,
      ⟨125, 318, 199⟩, ⟨3, 318, 198⟩, ⟨125, 319, 198⟩, ⟨3, 319, 197⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
