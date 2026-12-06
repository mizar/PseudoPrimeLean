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
/-- Exact signed convolution for coefficient 66557 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 635344436937942573992068008448416 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 224, 293⟩, ⟨2, 224, 292⟩, ⟨126, 225, 292⟩, ⟨2, 225, 291⟩,
      ⟨126, 226, 291⟩, ⟨2, 226, 290⟩, ⟨126, 227, 290⟩, ⟨2, 227, 289⟩,
      ⟨126, 228, 289⟩, ⟨2, 228, 288⟩, ⟨126, 229, 288⟩, ⟨2, 229, 287⟩,
      ⟨126, 230, 287⟩, ⟨2, 230, 286⟩, ⟨126, 231, 286⟩, ⟨2, 231, 285⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
