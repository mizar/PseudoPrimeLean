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
/-- Exact signed convolution for coefficient 66557 on indices 65664 through 66557.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_1024 :
    (∑ i ∈ Finset.range 894, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 200989198691163565460664039 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 512, 5⟩, ⟨2, 512, 4⟩, ⟨126, 513, 4⟩, ⟨2, 513, 3⟩,
      ⟨126, 514, 3⟩, ⟨2, 514, 2⟩, ⟨126, 515, 2⟩, ⟨2, 515, 1⟩,
      ⟨126, 516, 1⟩, ⟨2, 516, 0⟩, ⟨254, 517, 0⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
