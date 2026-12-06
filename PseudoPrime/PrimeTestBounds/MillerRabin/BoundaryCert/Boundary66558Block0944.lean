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
/-- Exact signed convolution for coefficient 66558 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 969653339662362266407226306 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 472, 45⟩, ⟨1, 472, 44⟩, ⟨127, 473, 44⟩, ⟨1, 473, 43⟩,
      ⟨127, 474, 43⟩, ⟨1, 474, 42⟩, ⟨127, 475, 42⟩, ⟨1, 475, 41⟩,
      ⟨127, 476, 41⟩, ⟨1, 476, 40⟩, ⟨127, 477, 40⟩, ⟨1, 477, 39⟩,
      ⟨127, 478, 39⟩, ⟨1, 478, 38⟩, ⟨127, 479, 38⟩, ⟨1, 479, 37⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
