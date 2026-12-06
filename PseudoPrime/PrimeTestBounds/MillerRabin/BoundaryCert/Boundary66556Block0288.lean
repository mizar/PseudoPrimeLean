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
/-- Exact signed convolution for coefficient 66556 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -9170355465029642541150090336284 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 144, 373⟩, ⟨3, 144, 372⟩, ⟨125, 145, 372⟩, ⟨3, 145, 371⟩,
      ⟨125, 146, 371⟩, ⟨3, 146, 370⟩, ⟨125, 147, 370⟩, ⟨3, 147, 369⟩,
      ⟨125, 148, 369⟩, ⟨3, 148, 368⟩, ⟨125, 149, 368⟩, ⟨3, 149, 367⟩,
      ⟨125, 150, 367⟩, ⟨3, 150, 366⟩, ⟨125, 151, 366⟩, ⟨3, 151, 365⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
