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
/-- Exact signed convolution for coefficient 66558 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 382991552241856186010351448146094 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 312, 205⟩, ⟨1, 312, 204⟩, ⟨127, 313, 204⟩, ⟨1, 313, 203⟩,
      ⟨127, 314, 203⟩, ⟨1, 314, 202⟩, ⟨127, 315, 202⟩, ⟨1, 315, 201⟩,
      ⟨127, 316, 201⟩, ⟨1, 316, 200⟩, ⟨127, 317, 200⟩, ⟨1, 317, 199⟩,
      ⟨127, 318, 199⟩, ⟨1, 318, 198⟩, ⟨127, 319, 198⟩, ⟨1, 319, 197⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
