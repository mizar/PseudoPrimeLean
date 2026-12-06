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
/-- Exact signed convolution for coefficient 66557 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1427094244772061435978870905493 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 384, 133⟩, ⟨2, 384, 132⟩, ⟨126, 385, 132⟩, ⟨2, 385, 131⟩,
      ⟨126, 386, 131⟩, ⟨2, 386, 130⟩, ⟨126, 387, 130⟩, ⟨2, 387, 129⟩,
      ⟨126, 388, 129⟩, ⟨2, 388, 128⟩, ⟨126, 389, 128⟩, ⟨2, 389, 127⟩,
      ⟨126, 390, 127⟩, ⟨2, 390, 126⟩, ⟨126, 391, 126⟩, ⟨2, 391, 125⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
