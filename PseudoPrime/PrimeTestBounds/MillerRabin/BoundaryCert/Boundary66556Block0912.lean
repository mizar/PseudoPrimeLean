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
/-- Exact signed convolution for coefficient 66556 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3130747478479351214412033372 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 456, 61⟩, ⟨3, 456, 60⟩, ⟨125, 457, 60⟩, ⟨3, 457, 59⟩,
      ⟨125, 458, 59⟩, ⟨3, 458, 58⟩, ⟨125, 459, 58⟩, ⟨3, 459, 57⟩,
      ⟨125, 460, 57⟩, ⟨3, 460, 56⟩, ⟨125, 461, 56⟩, ⟨3, 461, 55⟩,
      ⟨125, 462, 55⟩, ⟨3, 462, 54⟩, ⟨125, 463, 54⟩, ⟨3, 463, 53⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
