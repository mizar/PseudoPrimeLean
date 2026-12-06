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
/-- Exact signed convolution for coefficient 66556 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = 483047057166794917401960503 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 448, 69⟩, ⟨3, 448, 68⟩, ⟨125, 449, 68⟩, ⟨3, 449, 67⟩,
      ⟨125, 450, 67⟩, ⟨3, 450, 66⟩, ⟨125, 451, 66⟩, ⟨3, 451, 65⟩,
      ⟨125, 452, 65⟩, ⟨3, 452, 64⟩, ⟨125, 453, 64⟩, ⟨3, 453, 63⟩,
      ⟨125, 454, 63⟩, ⟨3, 454, 62⟩, ⟨125, 455, 62⟩, ⟨3, 455, 61⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
