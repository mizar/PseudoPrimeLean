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
/-- Exact signed convolution for coefficient 66559 on indices 16512 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_128 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -2804770670067388235409102266936 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 128, 389⟩, ⟨128, 129, 388⟩, ⟨128, 130, 387⟩, ⟨128, 131, 386⟩,
      ⟨128, 132, 385⟩, ⟨128, 133, 384⟩, ⟨128, 134, 383⟩, ⟨128, 135, 382⟩,
      ⟨128, 136, 381⟩, ⟨128, 137, 380⟩, ⟨128, 138, 379⟩, ⟨128, 139, 378⟩,
      ⟨128, 140, 377⟩, ⟨128, 141, 376⟩, ⟨128, 142, 375⟩, ⟨128, 143, 374⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
