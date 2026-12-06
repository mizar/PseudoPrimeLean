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
/-- Exact signed convolution for coefficient 66556 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 214953560918553289822648042460470 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 184, 333⟩, ⟨3, 184, 332⟩, ⟨125, 185, 332⟩, ⟨3, 185, 331⟩,
      ⟨125, 186, 331⟩, ⟨3, 186, 330⟩, ⟨125, 187, 330⟩, ⟨3, 187, 329⟩,
      ⟨125, 188, 329⟩, ⟨3, 188, 328⟩, ⟨125, 189, 328⟩, ⟨3, 189, 327⟩,
      ⟨125, 190, 327⟩, ⟨3, 190, 326⟩, ⟨125, 191, 326⟩, ⟨3, 191, 325⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
