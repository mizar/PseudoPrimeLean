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
/-- Exact signed convolution for coefficient 66557 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1561642205491209931001782997889 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 120, 397⟩, ⟨2, 120, 396⟩, ⟨126, 121, 396⟩, ⟨2, 121, 395⟩,
      ⟨126, 122, 395⟩, ⟨2, 122, 394⟩, ⟨126, 123, 394⟩, ⟨2, 123, 393⟩,
      ⟨126, 124, 393⟩, ⟨2, 124, 392⟩, ⟨126, 125, 392⟩, ⟨2, 125, 391⟩,
      ⟨126, 126, 391⟩, ⟨2, 126, 390⟩, ⟨126, 127, 390⟩, ⟨2, 127, 389⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
