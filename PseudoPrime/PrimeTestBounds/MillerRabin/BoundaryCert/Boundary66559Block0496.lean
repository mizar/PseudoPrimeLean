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
/-- Exact signed convolution for coefficient 66559 on indices 63616 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_496 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -87255899400845571348290266 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 496, 21⟩, ⟨128, 497, 20⟩, ⟨128, 498, 19⟩, ⟨128, 499, 18⟩,
      ⟨128, 500, 17⟩, ⟨128, 501, 16⟩, ⟨128, 502, 15⟩, ⟨128, 503, 14⟩,
      ⟨128, 504, 13⟩, ⟨128, 505, 12⟩, ⟨128, 506, 11⟩, ⟨128, 507, 10⟩,
      ⟨128, 508, 9⟩, ⟨128, 509, 8⟩, ⟨128, 510, 7⟩, ⟨128, 511, 6⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
