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
/-- Exact signed convolution for coefficient 66558 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32991586093081793252453058267 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 424, 93⟩, ⟨1, 424, 92⟩, ⟨127, 425, 92⟩, ⟨1, 425, 91⟩,
      ⟨127, 426, 91⟩, ⟨1, 426, 90⟩, ⟨127, 427, 90⟩, ⟨1, 427, 89⟩,
      ⟨127, 428, 89⟩, ⟨1, 428, 88⟩, ⟨127, 429, 88⟩, ⟨1, 429, 87⟩,
      ⟨127, 430, 87⟩, ⟨1, 430, 86⟩, ⟨127, 431, 86⟩, ⟨1, 431, 85⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
