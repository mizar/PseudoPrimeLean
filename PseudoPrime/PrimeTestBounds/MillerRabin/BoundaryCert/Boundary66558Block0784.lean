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
/-- Exact signed convolution for coefficient 66558 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1295370440311983066739239500319 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 392, 125⟩, ⟨1, 392, 124⟩, ⟨127, 393, 124⟩, ⟨1, 393, 123⟩,
      ⟨127, 394, 123⟩, ⟨1, 394, 122⟩, ⟨127, 395, 122⟩, ⟨1, 395, 121⟩,
      ⟨127, 396, 121⟩, ⟨1, 396, 120⟩, ⟨127, 397, 120⟩, ⟨1, 397, 119⟩,
      ⟨127, 398, 119⟩, ⟨1, 398, 118⟩, ⟨127, 399, 118⟩, ⟨1, 399, 117⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
