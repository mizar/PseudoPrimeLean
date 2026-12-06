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
/-- Exact signed convolution for coefficient 66556 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 126591280138485477009773330573112 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 176, 341⟩, ⟨3, 176, 340⟩, ⟨125, 177, 340⟩, ⟨3, 177, 339⟩,
      ⟨125, 178, 339⟩, ⟨3, 178, 338⟩, ⟨125, 179, 338⟩, ⟨3, 179, 337⟩,
      ⟨125, 180, 337⟩, ⟨3, 180, 336⟩, ⟨125, 181, 336⟩, ⟨3, 181, 335⟩,
      ⟨125, 182, 335⟩, ⟨3, 182, 334⟩, ⟨125, 183, 334⟩, ⟨3, 183, 333⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
