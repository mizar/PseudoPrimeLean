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
/-- Exact signed convolution for coefficient 66558 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 98321289125714325575644698190 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 416, 101⟩, ⟨1, 416, 100⟩, ⟨127, 417, 100⟩, ⟨1, 417, 99⟩,
      ⟨127, 418, 99⟩, ⟨1, 418, 98⟩, ⟨127, 419, 98⟩, ⟨1, 419, 97⟩,
      ⟨127, 420, 97⟩, ⟨1, 420, 96⟩, ⟨127, 421, 96⟩, ⟨1, 421, 95⟩,
      ⟨127, 422, 95⟩, ⟨1, 422, 94⟩, ⟨127, 423, 94⟩, ⟨1, 423, 93⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
