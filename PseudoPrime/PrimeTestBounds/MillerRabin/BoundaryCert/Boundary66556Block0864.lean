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
/-- Exact signed convolution for coefficient 66556 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 11673870088207425259544228744 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 432, 85⟩, ⟨3, 432, 84⟩, ⟨125, 433, 84⟩, ⟨3, 433, 83⟩,
      ⟨125, 434, 83⟩, ⟨3, 434, 82⟩, ⟨125, 435, 82⟩, ⟨3, 435, 81⟩,
      ⟨125, 436, 81⟩, ⟨3, 436, 80⟩, ⟨125, 437, 80⟩, ⟨3, 437, 79⟩,
      ⟨125, 438, 79⟩, ⟨3, 438, 78⟩, ⟨125, 439, 78⟩, ⟨3, 439, 77⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
