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
/-- Exact signed convolution for coefficient 66558 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 150513360758229748201596761859 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 400, 117⟩, ⟨1, 400, 116⟩, ⟨127, 401, 116⟩, ⟨1, 401, 115⟩,
      ⟨127, 402, 115⟩, ⟨1, 402, 114⟩, ⟨127, 403, 114⟩, ⟨1, 403, 113⟩,
      ⟨127, 404, 113⟩, ⟨1, 404, 112⟩, ⟨127, 405, 112⟩, ⟨1, 405, 111⟩,
      ⟨127, 406, 111⟩, ⟨1, 406, 110⟩, ⟨127, 407, 110⟩, ⟨1, 407, 109⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
