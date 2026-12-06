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
/-- Exact signed convolution for coefficient 66557 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 57288992035374100306027833956650 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 168, 349⟩, ⟨2, 168, 348⟩, ⟨126, 169, 348⟩, ⟨2, 169, 347⟩,
      ⟨126, 170, 347⟩, ⟨2, 170, 346⟩, ⟨126, 171, 346⟩, ⟨2, 171, 345⟩,
      ⟨126, 172, 345⟩, ⟨2, 172, 344⟩, ⟨126, 173, 344⟩, ⟨2, 173, 343⟩,
      ⟨126, 174, 343⟩, ⟨2, 174, 342⟩, ⟨126, 175, 342⟩, ⟨2, 175, 341⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
