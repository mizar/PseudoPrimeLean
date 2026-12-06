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
/-- Exact signed convolution for coefficient 66557 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 971313109409796473010656480 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 472, 45⟩, ⟨2, 472, 44⟩, ⟨126, 473, 44⟩, ⟨2, 473, 43⟩,
      ⟨126, 474, 43⟩, ⟨2, 474, 42⟩, ⟨126, 475, 42⟩, ⟨2, 475, 41⟩,
      ⟨126, 476, 41⟩, ⟨2, 476, 40⟩, ⟨126, 477, 40⟩, ⟨2, 477, 39⟩,
      ⟨126, 478, 39⟩, ⟨2, 478, 38⟩, ⟨126, 479, 38⟩, ⟨2, 479, 37⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
