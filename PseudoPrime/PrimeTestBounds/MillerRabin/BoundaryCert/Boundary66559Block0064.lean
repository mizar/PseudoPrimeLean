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
/-- Exact signed convolution for coefficient 66559 on indices 8320 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_64 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 14184446875894690893393880679 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 64, 453⟩, ⟨128, 65, 452⟩, ⟨128, 66, 451⟩, ⟨128, 67, 450⟩,
      ⟨128, 68, 449⟩, ⟨128, 69, 448⟩, ⟨128, 70, 447⟩, ⟨128, 71, 446⟩,
      ⟨128, 72, 445⟩, ⟨128, 73, 444⟩, ⟨128, 74, 443⟩, ⟨128, 75, 442⟩,
      ⟨128, 76, 441⟩, ⟨128, 77, 440⟩, ⟨128, 78, 439⟩, ⟨128, 79, 438⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
