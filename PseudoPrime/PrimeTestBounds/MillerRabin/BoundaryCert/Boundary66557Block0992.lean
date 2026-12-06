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
/-- Exact signed convolution for coefficient 66557 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 310616970036548632885092412 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 496, 21⟩, ⟨2, 496, 20⟩, ⟨126, 497, 20⟩, ⟨2, 497, 19⟩,
      ⟨126, 498, 19⟩, ⟨2, 498, 18⟩, ⟨126, 499, 18⟩, ⟨2, 499, 17⟩,
      ⟨126, 500, 17⟩, ⟨2, 500, 16⟩, ⟨126, 501, 16⟩, ⟨2, 501, 15⟩,
      ⟨126, 502, 15⟩, ⟨2, 502, 14⟩, ⟨126, 503, 14⟩, ⟨2, 503, 13⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
