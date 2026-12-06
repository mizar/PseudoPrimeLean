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
/-- Exact signed convolution for coefficient 66557 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -210424157905921139420311701 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 64, 453⟩, ⟨2, 64, 452⟩, ⟨126, 65, 452⟩, ⟨2, 65, 451⟩,
      ⟨126, 66, 451⟩, ⟨2, 66, 450⟩, ⟨126, 67, 450⟩, ⟨2, 67, 449⟩,
      ⟨126, 68, 449⟩, ⟨2, 68, 448⟩, ⟨126, 69, 448⟩, ⟨2, 69, 447⟩,
      ⟨126, 70, 447⟩, ⟨2, 70, 446⟩, ⟨126, 71, 446⟩, ⟨2, 71, 445⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
