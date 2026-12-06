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
/-- Exact signed convolution for coefficient 66557 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10113808312305226377635633926 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 440, 77⟩, ⟨2, 440, 76⟩, ⟨126, 441, 76⟩, ⟨2, 441, 75⟩,
      ⟨126, 442, 75⟩, ⟨2, 442, 74⟩, ⟨126, 443, 74⟩, ⟨2, 443, 73⟩,
      ⟨126, 444, 73⟩, ⟨2, 444, 72⟩, ⟨126, 445, 72⟩, ⟨2, 445, 71⟩,
      ⟨126, 446, 71⟩, ⟨2, 446, 70⟩, ⟨126, 447, 70⟩, ⟨2, 447, 69⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
