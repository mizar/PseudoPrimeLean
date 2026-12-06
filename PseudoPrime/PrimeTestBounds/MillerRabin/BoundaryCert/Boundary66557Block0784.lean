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
/-- Exact signed convolution for coefficient 66557 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1294248332508937760816280523133 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 392, 125⟩, ⟨2, 392, 124⟩, ⟨126, 393, 124⟩, ⟨2, 393, 123⟩,
      ⟨126, 394, 123⟩, ⟨2, 394, 122⟩, ⟨126, 395, 122⟩, ⟨2, 395, 121⟩,
      ⟨126, 396, 121⟩, ⟨2, 396, 120⟩, ⟨126, 397, 120⟩, ⟨2, 397, 119⟩,
      ⟨126, 398, 119⟩, ⟨2, 398, 118⟩, ⟨126, 399, 118⟩, ⟨2, 399, 117⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
