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
/-- Exact signed convolution for coefficient 66556 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -168228131609035962534039187 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 480, 37⟩, ⟨3, 480, 36⟩, ⟨125, 481, 36⟩, ⟨3, 481, 35⟩,
      ⟨125, 482, 35⟩, ⟨3, 482, 34⟩, ⟨125, 483, 34⟩, ⟨3, 483, 33⟩,
      ⟨125, 484, 33⟩, ⟨3, 484, 32⟩, ⟨125, 485, 32⟩, ⟨3, 485, 31⟩,
      ⟨125, 486, 31⟩, ⟨3, 486, 30⟩, ⟨125, 487, 30⟩, ⟨3, 487, 29⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
