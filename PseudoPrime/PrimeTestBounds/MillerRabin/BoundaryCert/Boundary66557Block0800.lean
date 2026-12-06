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
/-- Exact signed convolution for coefficient 66557 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 149825202338966057342721086002 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 400, 117⟩, ⟨2, 400, 116⟩, ⟨126, 401, 116⟩, ⟨2, 401, 115⟩,
      ⟨126, 402, 115⟩, ⟨2, 402, 114⟩, ⟨126, 403, 114⟩, ⟨2, 403, 113⟩,
      ⟨126, 404, 113⟩, ⟨2, 404, 112⟩, ⟨126, 405, 112⟩, ⟨2, 405, 111⟩,
      ⟨126, 406, 111⟩, ⟨2, 406, 110⟩, ⟨126, 407, 110⟩, ⟨2, 407, 109⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
