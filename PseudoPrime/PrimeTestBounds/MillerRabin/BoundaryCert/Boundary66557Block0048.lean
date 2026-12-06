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
/-- Exact signed convolution for coefficient 66557 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -466842767710624760120818063 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 24, 493⟩, ⟨2, 24, 492⟩, ⟨126, 25, 492⟩, ⟨2, 25, 491⟩,
      ⟨126, 26, 491⟩, ⟨2, 26, 490⟩, ⟨126, 27, 490⟩, ⟨2, 27, 489⟩,
      ⟨126, 28, 489⟩, ⟨2, 28, 488⟩, ⟨126, 29, 488⟩, ⟨2, 29, 487⟩,
      ⟨126, 30, 487⟩, ⟨2, 30, 486⟩, ⟨126, 31, 486⟩, ⟨2, 31, 485⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
