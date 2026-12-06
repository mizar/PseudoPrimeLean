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
/-- Exact signed convolution for coefficient 66556 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 43640947541680638198254176282601 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 344, 173⟩, ⟨3, 344, 172⟩, ⟨125, 345, 172⟩, ⟨3, 345, 171⟩,
      ⟨125, 346, 171⟩, ⟨3, 346, 170⟩, ⟨125, 347, 170⟩, ⟨3, 347, 169⟩,
      ⟨125, 348, 169⟩, ⟨3, 348, 168⟩, ⟨125, 349, 168⟩, ⟨3, 349, 167⟩,
      ⟨125, 350, 167⟩, ⟨3, 350, 166⟩, ⟨125, 351, 166⟩, ⟨3, 351, 165⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
