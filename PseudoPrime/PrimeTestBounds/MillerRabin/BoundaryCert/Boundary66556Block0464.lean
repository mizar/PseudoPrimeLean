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
/-- Exact signed convolution for coefficient 66556 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 688838274626462531256950315262460 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 232, 285⟩, ⟨3, 232, 284⟩, ⟨125, 233, 284⟩, ⟨3, 233, 283⟩,
      ⟨125, 234, 283⟩, ⟨3, 234, 282⟩, ⟨125, 235, 282⟩, ⟨3, 235, 281⟩,
      ⟨125, 236, 281⟩, ⟨3, 236, 280⟩, ⟨125, 237, 280⟩, ⟨3, 237, 279⟩,
      ⟨125, 238, 279⟩, ⟨3, 238, 278⟩, ⟨125, 239, 278⟩, ⟨3, 239, 277⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
