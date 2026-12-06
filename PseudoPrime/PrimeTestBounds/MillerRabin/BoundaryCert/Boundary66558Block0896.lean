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
/-- Exact signed convolution for coefficient 66558 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = 472495168893387875519788759 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 448, 69⟩, ⟨1, 448, 68⟩, ⟨127, 449, 68⟩, ⟨1, 449, 67⟩,
      ⟨127, 450, 67⟩, ⟨1, 450, 66⟩, ⟨127, 451, 66⟩, ⟨1, 451, 65⟩,
      ⟨127, 452, 65⟩, ⟨1, 452, 64⟩, ⟨127, 453, 64⟩, ⟨1, 453, 63⟩,
      ⟨127, 454, 63⟩, ⟨1, 454, 62⟩, ⟨127, 455, 62⟩, ⟨1, 455, 61⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
