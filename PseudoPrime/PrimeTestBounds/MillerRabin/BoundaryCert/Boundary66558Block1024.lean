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
/-- Exact signed convolution for coefficient 66558 on indices 65664 through 66558.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_1024 :
    (∑ i ∈ Finset.range 895, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 201285612920151241273429316 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 512, 5⟩, ⟨1, 512, 4⟩, ⟨127, 513, 4⟩, ⟨1, 513, 3⟩,
      ⟨127, 514, 3⟩, ⟨1, 514, 2⟩, ⟨127, 515, 2⟩, ⟨1, 515, 1⟩,
      ⟨127, 516, 1⟩, ⟨1, 516, 0⟩, ⟨255, 517, 0⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
