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
/-- Exact signed convolution for coefficient 66556 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 149138177235566051271271832906 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 400, 117⟩, ⟨3, 400, 116⟩, ⟨125, 401, 116⟩, ⟨3, 401, 115⟩,
      ⟨125, 402, 115⟩, ⟨3, 402, 114⟩, ⟨125, 403, 114⟩, ⟨3, 403, 113⟩,
      ⟨125, 404, 113⟩, ⟨3, 404, 112⟩, ⟨125, 405, 112⟩, ⟨3, 405, 111⟩,
      ⟨125, 406, 111⟩, ⟨3, 406, 110⟩, ⟨125, 407, 110⟩, ⟨3, 407, 109⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
