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
/-- Exact signed convolution for coefficient 66556 on indices 65664 through 66556.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_1024 :
    (∑ i ∈ Finset.range 893, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 200689913554321325598574853 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 512, 5⟩, ⟨3, 512, 4⟩, ⟨125, 513, 4⟩, ⟨3, 513, 3⟩,
      ⟨125, 514, 3⟩, ⟨3, 514, 2⟩, ⟨125, 515, 2⟩, ⟨3, 515, 1⟩,
      ⟨125, 516, 1⟩, ⟨3, 516, 0⟩, ⟨253, 517, 0⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
