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
/-- Exact signed convolution for coefficient 66557 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 904943136714598322824233213181 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 128, 389⟩, ⟨2, 128, 388⟩, ⟨126, 129, 388⟩, ⟨2, 129, 387⟩,
      ⟨126, 130, 387⟩, ⟨2, 130, 386⟩, ⟨126, 131, 386⟩, ⟨2, 131, 385⟩,
      ⟨126, 132, 385⟩, ⟨2, 132, 384⟩, ⟨126, 133, 384⟩, ⟨2, 133, 383⟩,
      ⟨126, 134, 383⟩, ⟨2, 134, 382⟩, ⟨126, 135, 382⟩, ⟨2, 135, 381⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
