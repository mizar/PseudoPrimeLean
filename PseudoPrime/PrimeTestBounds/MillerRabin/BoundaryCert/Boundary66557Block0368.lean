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
/-- Exact signed convolution for coefficient 66557 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 214948082745166844079789183652279 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 184, 333⟩, ⟨2, 184, 332⟩, ⟨126, 185, 332⟩, ⟨2, 185, 331⟩,
      ⟨126, 186, 331⟩, ⟨2, 186, 330⟩, ⟨126, 187, 330⟩, ⟨2, 187, 329⟩,
      ⟨126, 188, 329⟩, ⟨2, 188, 328⟩, ⟨126, 189, 328⟩, ⟨2, 189, 327⟩,
      ⟨126, 190, 327⟩, ⟨2, 190, 326⟩, ⟨126, 191, 326⟩, ⟨2, 191, 325⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
