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
/-- Exact signed convolution for coefficient 66556 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -466865563403820440650813120 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 24, 493⟩, ⟨3, 24, 492⟩, ⟨125, 25, 492⟩, ⟨3, 25, 491⟩,
      ⟨125, 26, 491⟩, ⟨3, 26, 490⟩, ⟨125, 27, 490⟩, ⟨3, 27, 489⟩,
      ⟨125, 28, 489⟩, ⟨3, 28, 488⟩, ⟨125, 29, 488⟩, ⟨3, 29, 487⟩,
      ⟨125, 30, 487⟩, ⟨3, 30, 486⟩, ⟨125, 31, 486⟩, ⟨3, 31, 485⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
