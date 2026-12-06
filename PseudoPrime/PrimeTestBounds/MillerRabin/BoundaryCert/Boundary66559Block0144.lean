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
/-- Exact signed convolution for coefficient 66559 on indices 18560 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_144 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -16095607009508701025669305990187 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 144, 373⟩, ⟨128, 145, 372⟩, ⟨128, 146, 371⟩, ⟨128, 147, 370⟩,
      ⟨128, 148, 369⟩, ⟨128, 149, 368⟩, ⟨128, 150, 367⟩, ⟨128, 151, 366⟩,
      ⟨128, 152, 365⟩, ⟨128, 153, 364⟩, ⟨128, 154, 363⟩, ⟨128, 155, 362⟩,
      ⟨128, 156, 361⟩, ⟨128, 157, 360⟩, ⟨128, 158, 359⟩, ⟨128, 159, 358⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
