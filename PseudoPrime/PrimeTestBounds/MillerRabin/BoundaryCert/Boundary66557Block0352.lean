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
/-- Exact signed convolution for coefficient 66557 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 126586976546458964234887181833628 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 176, 341⟩, ⟨2, 176, 340⟩, ⟨126, 177, 340⟩, ⟨2, 177, 339⟩,
      ⟨126, 178, 339⟩, ⟨2, 178, 338⟩, ⟨126, 179, 338⟩, ⟨2, 179, 337⟩,
      ⟨126, 180, 337⟩, ⟨2, 180, 336⟩, ⟨126, 181, 336⟩, ⟨2, 181, 335⟩,
      ⟨126, 182, 335⟩, ⟨2, 182, 334⟩, ⟨126, 183, 334⟩, ⟨2, 183, 333⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
