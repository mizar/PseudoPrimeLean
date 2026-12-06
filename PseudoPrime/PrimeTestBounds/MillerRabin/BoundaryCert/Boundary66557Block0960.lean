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
/-- Exact signed convolution for coefficient 66557 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -166234925473087786890052538 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 480, 37⟩, ⟨2, 480, 36⟩, ⟨126, 481, 36⟩, ⟨2, 481, 35⟩,
      ⟨126, 482, 35⟩, ⟨2, 482, 34⟩, ⟨126, 483, 34⟩, ⟨2, 483, 33⟩,
      ⟨126, 484, 33⟩, ⟨2, 484, 32⟩, ⟨126, 485, 32⟩, ⟨2, 485, 31⟩,
      ⟨126, 486, 31⟩, ⟨2, 486, 30⟩, ⟨126, 487, 30⟩, ⟨2, 487, 29⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
