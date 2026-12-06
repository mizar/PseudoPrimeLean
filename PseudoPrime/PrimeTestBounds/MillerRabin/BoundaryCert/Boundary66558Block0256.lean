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
/-- Exact signed convolution for coefficient 66558 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 904899245211171882793110390851 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 128, 389⟩, ⟨1, 128, 388⟩, ⟨127, 129, 388⟩, ⟨1, 129, 387⟩,
      ⟨127, 130, 387⟩, ⟨1, 130, 386⟩, ⟨127, 131, 386⟩, ⟨1, 131, 385⟩,
      ⟨127, 132, 385⟩, ⟨1, 132, 384⟩, ⟨127, 133, 384⟩, ⟨1, 133, 383⟩,
      ⟨127, 134, 383⟩, ⟨1, 134, 382⟩, ⟨127, 135, 382⟩, ⟨1, 135, 381⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
