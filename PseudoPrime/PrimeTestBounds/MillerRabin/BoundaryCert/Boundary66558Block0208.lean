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
/-- Exact signed convolution for coefficient 66558 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -61316113445496954841464452332 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 104, 413⟩, ⟨1, 104, 412⟩, ⟨127, 105, 412⟩, ⟨1, 105, 411⟩,
      ⟨127, 106, 411⟩, ⟨1, 106, 410⟩, ⟨127, 107, 410⟩, ⟨1, 107, 409⟩,
      ⟨127, 108, 409⟩, ⟨1, 108, 408⟩, ⟨127, 109, 408⟩, ⟨1, 109, 407⟩,
      ⟨127, 110, 407⟩, ⟨1, 110, 406⟩, ⟨127, 111, 406⟩, ⟨1, 111, 405⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
