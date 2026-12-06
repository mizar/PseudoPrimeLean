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
/-- Exact signed convolution for coefficient 66557 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = 477761877482098673491102878 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 448, 69⟩, ⟨2, 448, 68⟩, ⟨126, 449, 68⟩, ⟨2, 449, 67⟩,
      ⟨126, 450, 67⟩, ⟨2, 450, 66⟩, ⟨126, 451, 66⟩, ⟨2, 451, 65⟩,
      ⟨126, 452, 65⟩, ⟨2, 452, 64⟩, ⟨126, 453, 64⟩, ⟨2, 453, 63⟩,
      ⟨126, 454, 63⟩, ⟨2, 454, 62⟩, ⟨126, 455, 62⟩, ⟨2, 455, 61⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
