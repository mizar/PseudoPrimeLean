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
/-- Exact signed convolution for coefficient 66556 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 408850569346719807631999374 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 32, 485⟩, ⟨3, 32, 484⟩, ⟨125, 33, 484⟩, ⟨3, 33, 483⟩,
      ⟨125, 34, 483⟩, ⟨3, 34, 482⟩, ⟨125, 35, 482⟩, ⟨3, 35, 481⟩,
      ⟨125, 36, 481⟩, ⟨3, 36, 480⟩, ⟨125, 37, 480⟩, ⟨3, 37, 479⟩,
      ⟨125, 38, 479⟩, ⟨3, 38, 478⟩, ⟨125, 39, 478⟩, ⟨3, 39, 477⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
