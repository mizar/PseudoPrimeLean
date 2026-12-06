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
/-- Exact signed convolution for coefficient 66556 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10094898132775429408140434337 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 440, 77⟩, ⟨3, 440, 76⟩, ⟨125, 441, 76⟩, ⟨3, 441, 75⟩,
      ⟨125, 442, 75⟩, ⟨3, 442, 74⟩, ⟨125, 443, 74⟩, ⟨3, 443, 73⟩,
      ⟨125, 444, 73⟩, ⟨3, 444, 72⟩, ⟨125, 445, 72⟩, ⟨3, 445, 71⟩,
      ⟨125, 446, 71⟩, ⟨3, 446, 70⟩, ⟨125, 447, 70⟩, ⟨3, 447, 69⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
