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
/-- Exact signed convolution for coefficient 66558 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 126582672085664401611146592366060 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 176, 341⟩, ⟨1, 176, 340⟩, ⟨127, 177, 340⟩, ⟨1, 177, 339⟩,
      ⟨127, 178, 339⟩, ⟨1, 178, 338⟩, ⟨127, 179, 338⟩, ⟨1, 179, 337⟩,
      ⟨127, 180, 337⟩, ⟨1, 180, 336⟩, ⟨127, 181, 336⟩, ⟨1, 181, 335⟩,
      ⟨127, 182, 335⟩, ⟨1, 182, 334⟩, ⟨127, 183, 334⟩, ⟨1, 183, 333⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
