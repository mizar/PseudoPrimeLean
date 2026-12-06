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
/-- Exact signed convolution for coefficient 66556 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1561717902530344082362315165022 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 120, 397⟩, ⟨3, 120, 396⟩, ⟨125, 121, 396⟩, ⟨3, 121, 395⟩,
      ⟨125, 122, 395⟩, ⟨3, 122, 394⟩, ⟨125, 123, 394⟩, ⟨3, 123, 393⟩,
      ⟨125, 124, 393⟩, ⟨3, 124, 392⟩, ⟨125, 125, 392⟩, ⟨3, 125, 391⟩,
      ⟨125, 126, 391⟩, ⟨3, 126, 390⟩, ⟨125, 127, 390⟩, ⟨3, 127, 389⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
