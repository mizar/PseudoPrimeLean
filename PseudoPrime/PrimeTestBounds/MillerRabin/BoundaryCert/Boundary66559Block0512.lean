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
/-- Exact signed convolution for coefficient 66559 on indices 65664 through 66559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_512 :
    (∑ i ∈ Finset.range 896, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 201579155715108795851654140 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 512, 5⟩, ⟨128, 513, 4⟩, ⟨128, 514, 3⟩, ⟨128, 515, 2⟩,
      ⟨128, 516, 1⟩, ⟨256, 517, 0⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
