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
/-- Exact signed convolution for coefficient 66557 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 408830606679885114343155299 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 32, 485⟩, ⟨2, 32, 484⟩, ⟨126, 33, 484⟩, ⟨2, 33, 483⟩,
      ⟨126, 34, 483⟩, ⟨2, 34, 482⟩, ⟨126, 35, 482⟩, ⟨2, 35, 481⟩,
      ⟨126, 36, 481⟩, ⟨2, 36, 480⟩, ⟨126, 37, 480⟩, ⟨2, 37, 479⟩,
      ⟨126, 38, 479⟩, ⟨2, 38, 478⟩, ⟨126, 39, 478⟩, ⟨2, 39, 477⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
