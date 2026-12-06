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
/-- Exact signed convolution for coefficient 66557 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 191440340562984935256450870856907 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 328, 189⟩, ⟨2, 328, 188⟩, ⟨126, 329, 188⟩, ⟨2, 329, 187⟩,
      ⟨126, 330, 187⟩, ⟨2, 330, 186⟩, ⟨126, 331, 186⟩, ⟨2, 331, 185⟩,
      ⟨126, 332, 185⟩, ⟨2, 332, 184⟩, ⟨126, 333, 184⟩, ⟨2, 333, 183⟩,
      ⟨126, 334, 183⟩, ⟨2, 334, 182⟩, ⟨126, 335, 182⟩, ⟨2, 335, 181⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
