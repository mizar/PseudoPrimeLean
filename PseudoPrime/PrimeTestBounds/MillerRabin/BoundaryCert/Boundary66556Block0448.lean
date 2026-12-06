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
/-- Exact signed convolution for coefficient 66556 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 635333998239602339529610579428799 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 224, 293⟩, ⟨3, 224, 292⟩, ⟨125, 225, 292⟩, ⟨3, 225, 291⟩,
      ⟨125, 226, 291⟩, ⟨3, 226, 290⟩, ⟨125, 227, 290⟩, ⟨3, 227, 289⟩,
      ⟨125, 228, 289⟩, ⟨3, 228, 288⟩, ⟨125, 229, 288⟩, ⟨3, 229, 287⟩,
      ⟨125, 230, 287⟩, ⟨3, 230, 286⟩, ⟨125, 231, 286⟩, ⟨3, 231, 285⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
