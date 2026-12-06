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
/-- Exact signed convolution for coefficient 66558 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 53652712258348862822486733536 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 88, 429⟩, ⟨1, 88, 428⟩, ⟨127, 89, 428⟩, ⟨1, 89, 427⟩,
      ⟨127, 90, 427⟩, ⟨1, 90, 426⟩, ⟨127, 91, 426⟩, ⟨1, 91, 425⟩,
      ⟨127, 92, 425⟩, ⟨1, 92, 424⟩, ⟨127, 93, 424⟩, ⟨1, 93, 423⟩,
      ⟨127, 94, 423⟩, ⟨1, 94, 422⟩, ⟨127, 95, 422⟩, ⟨1, 95, 421⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
