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
/-- Exact signed convolution for coefficient 66557 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3134498995720429033787351848 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 456, 61⟩, ⟨2, 456, 60⟩, ⟨126, 457, 60⟩, ⟨2, 457, 59⟩,
      ⟨126, 458, 59⟩, ⟨2, 458, 58⟩, ⟨126, 459, 58⟩, ⟨2, 459, 57⟩,
      ⟨126, 460, 57⟩, ⟨2, 460, 56⟩, ⟨126, 461, 56⟩, ⟨2, 461, 55⟩,
      ⟨126, 462, 55⟩, ⟨2, 462, 54⟩, ⟨126, 463, 54⟩, ⟨2, 463, 53⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
