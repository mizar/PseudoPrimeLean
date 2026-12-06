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
/-- Exact signed convolution for coefficient 66557 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2235925818759545503851979894277 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 376, 141⟩, ⟨2, 376, 140⟩, ⟨126, 377, 140⟩, ⟨2, 377, 139⟩,
      ⟨126, 378, 139⟩, ⟨2, 378, 138⟩, ⟨126, 379, 138⟩, ⟨2, 379, 137⟩,
      ⟨126, 380, 137⟩, ⟨2, 380, 136⟩, ⟨126, 381, 136⟩, ⟨2, 381, 135⟩,
      ⟨126, 382, 135⟩, ⟨2, 382, 134⟩, ⟨126, 383, 134⟩, ⟨2, 383, 133⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
