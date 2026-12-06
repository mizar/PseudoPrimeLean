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
/-- Exact signed convolution for coefficient 66556 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 53657949672987128269314671739 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 88, 429⟩, ⟨3, 88, 428⟩, ⟨125, 89, 428⟩, ⟨3, 89, 427⟩,
      ⟨125, 90, 427⟩, ⟨3, 90, 426⟩, ⟨125, 91, 426⟩, ⟨3, 91, 425⟩,
      ⟨125, 92, 425⟩, ⟨3, 92, 424⟩, ⟨125, 93, 424⟩, ⟨3, 93, 423⟩,
      ⟨125, 94, 423⟩, ⟨3, 94, 422⟩, ⟨125, 95, 422⟩, ⟨3, 95, 421⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
