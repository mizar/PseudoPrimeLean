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
/-- Exact signed convolution for coefficient 66556 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -210434433393343235652258962 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 64, 453⟩, ⟨3, 64, 452⟩, ⟨125, 65, 452⟩, ⟨3, 65, 451⟩,
      ⟨125, 66, 451⟩, ⟨3, 66, 450⟩, ⟨125, 67, 450⟩, ⟨3, 67, 449⟩,
      ⟨125, 68, 449⟩, ⟨3, 68, 448⟩, ⟨125, 69, 448⟩, ⟨3, 69, 447⟩,
      ⟨125, 70, 447⟩, ⟨3, 70, 446⟩, ⟨125, 71, 446⟩, ⟨3, 71, 445⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
