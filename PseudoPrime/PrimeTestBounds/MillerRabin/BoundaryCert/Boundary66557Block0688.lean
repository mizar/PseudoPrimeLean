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
/-- Exact signed convolution for coefficient 66557 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 43688594521267295963584255571555 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 344, 173⟩, ⟨2, 344, 172⟩, ⟨126, 345, 172⟩, ⟨2, 345, 171⟩,
      ⟨126, 346, 171⟩, ⟨2, 346, 170⟩, ⟨126, 347, 170⟩, ⟨2, 347, 169⟩,
      ⟨126, 348, 169⟩, ⟨2, 348, 168⟩, ⟨126, 349, 168⟩, ⟨2, 349, 167⟩,
      ⟨126, 350, 167⟩, ⟨2, 350, 166⟩, ⟨126, 351, 166⟩, ⟨2, 351, 165⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
