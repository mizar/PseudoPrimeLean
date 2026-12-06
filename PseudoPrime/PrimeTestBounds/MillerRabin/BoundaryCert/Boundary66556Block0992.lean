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
/-- Exact signed convolution for coefficient 66556 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 310019352661753603195739517 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 496, 21⟩, ⟨3, 496, 20⟩, ⟨125, 497, 20⟩, ⟨3, 497, 19⟩,
      ⟨125, 498, 19⟩, ⟨3, 498, 18⟩, ⟨125, 499, 18⟩, ⟨3, 499, 17⟩,
      ⟨125, 500, 17⟩, ⟨3, 500, 16⟩, ⟨125, 501, 16⟩, ⟨3, 501, 15⟩,
      ⟨125, 502, 15⟩, ⟨3, 502, 14⟩, ⟨125, 503, 14⟩, ⟨3, 503, 13⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
