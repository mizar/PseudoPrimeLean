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
/-- Exact signed convolution for coefficient 66557 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 688855464367239592750000806617239 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 232, 285⟩, ⟨2, 232, 284⟩, ⟨126, 233, 284⟩, ⟨2, 233, 283⟩,
      ⟨126, 234, 283⟩, ⟨2, 234, 282⟩, ⟨126, 235, 282⟩, ⟨2, 235, 281⟩,
      ⟨126, 236, 281⟩, ⟨2, 236, 280⟩, ⟨126, 237, 280⟩, ⟨2, 237, 279⟩,
      ⟨126, 238, 279⟩, ⟨2, 238, 278⟩, ⟨126, 239, 278⟩, ⟨2, 239, 277⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
