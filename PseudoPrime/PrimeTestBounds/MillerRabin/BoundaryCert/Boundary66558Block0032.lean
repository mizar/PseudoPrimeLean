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
/-- Exact signed convolution for coefficient 66558 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 396336345154762223247243916 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 16, 501⟩, ⟨1, 16, 500⟩, ⟨127, 17, 500⟩, ⟨1, 17, 499⟩,
      ⟨127, 18, 499⟩, ⟨1, 18, 498⟩, ⟨127, 19, 498⟩, ⟨1, 19, 497⟩,
      ⟨127, 20, 497⟩, ⟨1, 20, 496⟩, ⟨127, 21, 496⟩, ⟨1, 21, 495⟩,
      ⟨127, 22, 495⟩, ⟨1, 22, 494⟩, ⟨127, 23, 494⟩, ⟨1, 23, 493⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
