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
/-- Exact signed convolution for coefficient 66557 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 53655330902500442172984420234 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 88, 429⟩, ⟨2, 88, 428⟩, ⟨126, 89, 428⟩, ⟨2, 89, 427⟩,
      ⟨126, 90, 427⟩, ⟨2, 90, 426⟩, ⟨126, 91, 426⟩, ⟨2, 91, 425⟩,
      ⟨126, 92, 425⟩, ⟨2, 92, 424⟩, ⟨126, 93, 424⟩, ⟨2, 93, 423⟩,
      ⟨126, 94, 423⟩, ⟨2, 94, 422⟩, ⟨126, 95, 422⟩, ⟨2, 95, 421⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
