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
/-- Exact signed convolution for coefficient 66558 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -466819973130813899448552717 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 24, 493⟩, ⟨1, 24, 492⟩, ⟨127, 25, 492⟩, ⟨1, 25, 491⟩,
      ⟨127, 26, 491⟩, ⟨1, 26, 490⟩, ⟨127, 27, 490⟩, ⟨1, 27, 489⟩,
      ⟨127, 28, 489⟩, ⟨1, 28, 488⟩, ⟨127, 29, 488⟩, ⟨1, 29, 487⟩,
      ⟨127, 30, 487⟩, ⟨1, 30, 486⟩, ⟨127, 31, 486⟩, ⟨1, 31, 485⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
