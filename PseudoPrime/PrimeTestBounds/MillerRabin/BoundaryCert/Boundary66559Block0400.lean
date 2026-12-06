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
/-- Exact signed convolution for coefficient 66559 on indices 51328 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_400 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 119942566520925036650155525953 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 400, 117⟩, ⟨128, 401, 116⟩, ⟨128, 402, 115⟩, ⟨128, 403, 114⟩,
      ⟨128, 404, 113⟩, ⟨128, 405, 112⟩, ⟨128, 406, 111⟩, ⟨128, 407, 110⟩,
      ⟨128, 408, 109⟩, ⟨128, 409, 108⟩, ⟨128, 410, 107⟩, ⟨128, 411, 106⟩,
      ⟨128, 412, 105⟩, ⟨128, 413, 104⟩, ⟨128, 414, 103⟩, ⟨128, 415, 102⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
