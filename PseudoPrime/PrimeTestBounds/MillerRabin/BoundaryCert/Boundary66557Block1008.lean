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
/-- Exact signed convolution for coefficient 66557 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -398139494994682607328284753 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 504, 13⟩, ⟨2, 504, 12⟩, ⟨126, 505, 12⟩, ⟨2, 505, 11⟩,
      ⟨126, 506, 11⟩, ⟨2, 506, 10⟩, ⟨126, 507, 10⟩, ⟨2, 507, 9⟩,
      ⟨126, 508, 9⟩, ⟨2, 508, 8⟩, ⟨126, 509, 8⟩, ⟨2, 509, 7⟩,
      ⟨126, 510, 7⟩, ⟨2, 510, 6⟩, ⟨126, 511, 6⟩, ⟨2, 511, 5⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
