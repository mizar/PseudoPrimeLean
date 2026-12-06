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
/-- Exact signed convolution for coefficient 66557 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -9169893669907774663007430031889 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 144, 373⟩, ⟨2, 144, 372⟩, ⟨126, 145, 372⟩, ⟨2, 145, 371⟩,
      ⟨126, 146, 371⟩, ⟨2, 146, 370⟩, ⟨126, 147, 370⟩, ⟨2, 147, 369⟩,
      ⟨126, 148, 369⟩, ⟨2, 148, 368⟩, ⟨126, 149, 368⟩, ⟨2, 149, 367⟩,
      ⟨126, 150, 367⟩, ⟨2, 150, 366⟩, ⟨126, 151, 366⟩, ⟨2, 151, 365⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
