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
/-- Exact signed convolution for coefficient 66558 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3138240683335295346996228388 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 456, 61⟩, ⟨1, 456, 60⟩, ⟨127, 457, 60⟩, ⟨1, 457, 59⟩,
      ⟨127, 458, 59⟩, ⟨1, 458, 58⟩, ⟨127, 459, 58⟩, ⟨1, 459, 57⟩,
      ⟨127, 460, 57⟩, ⟨1, 460, 56⟩, ⟨127, 461, 56⟩, ⟨1, 461, 55⟩,
      ⟨127, 462, 55⟩, ⟨1, 462, 54⟩, ⟨127, 463, 54⟩, ⟨1, 463, 53⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
