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
/-- Exact signed convolution for coefficient 66559 on indices 57472 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_448 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3609219505684040558667256990 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 448, 69⟩, ⟨128, 449, 68⟩, ⟨128, 450, 67⟩, ⟨128, 451, 66⟩,
      ⟨128, 452, 65⟩, ⟨128, 453, 64⟩, ⟨128, 454, 63⟩, ⟨128, 455, 62⟩,
      ⟨128, 456, 61⟩, ⟨128, 457, 60⟩, ⟨128, 458, 59⟩, ⟨128, 459, 58⟩,
      ⟨128, 460, 57⟩, ⟨128, 461, 56⟩, ⟨128, 462, 55⟩, ⟨128, 463, 54⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
