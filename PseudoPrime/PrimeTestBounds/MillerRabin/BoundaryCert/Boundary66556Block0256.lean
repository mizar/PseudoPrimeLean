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
/-- Exact signed convolution for coefficient 66556 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 904987030655002733408230634896 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 128, 389⟩, ⟨3, 128, 388⟩, ⟨125, 129, 388⟩, ⟨3, 129, 387⟩,
      ⟨125, 130, 387⟩, ⟨3, 130, 386⟩, ⟨125, 131, 386⟩, ⟨3, 131, 385⟩,
      ⟨125, 132, 385⟩, ⟨3, 132, 384⟩, ⟨125, 133, 384⟩, ⟨3, 133, 383⟩,
      ⟨125, 134, 383⟩, ⟨3, 134, 382⟩, ⟨125, 135, 382⟩, ⟨3, 135, 381⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
