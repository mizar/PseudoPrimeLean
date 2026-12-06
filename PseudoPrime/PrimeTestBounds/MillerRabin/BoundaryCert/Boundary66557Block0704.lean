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
/-- Exact signed convolution for coefficient 66557 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5861335765021100235172796277575 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 352, 165⟩, ⟨2, 352, 164⟩, ⟨126, 353, 164⟩, ⟨2, 353, 163⟩,
      ⟨126, 354, 163⟩, ⟨2, 354, 162⟩, ⟨126, 355, 162⟩, ⟨2, 355, 161⟩,
      ⟨126, 356, 161⟩, ⟨2, 356, 160⟩, ⟨126, 357, 160⟩, ⟨2, 357, 159⟩,
      ⟨126, 358, 159⟩, ⟨2, 358, 158⟩, ⟨126, 359, 158⟩, ⟨2, 359, 157⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
