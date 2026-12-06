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
/-- Exact signed convolution for coefficient 66558 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311212352596204953801090256 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 496, 21⟩, ⟨1, 496, 20⟩, ⟨127, 497, 20⟩, ⟨1, 497, 19⟩,
      ⟨127, 498, 19⟩, ⟨1, 498, 18⟩, ⟨127, 499, 18⟩, ⟨1, 499, 17⟩,
      ⟨127, 500, 17⟩, ⟨1, 500, 16⟩, ⟨127, 501, 16⟩, ⟨1, 501, 15⟩,
      ⟨127, 502, 15⟩, ⟨1, 502, 14⟩, ⟨127, 503, 14⟩, ⟨1, 503, 13⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
