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
/-- Exact signed convolution for coefficient 66556 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 57291355807282930627156171485021 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 168, 349⟩, ⟨3, 168, 348⟩, ⟨125, 169, 348⟩, ⟨3, 169, 347⟩,
      ⟨125, 170, 347⟩, ⟨3, 170, 346⟩, ⟨125, 171, 346⟩, ⟨3, 171, 345⟩,
      ⟨125, 172, 345⟩, ⟨3, 172, 344⟩, ⟨125, 173, 344⟩, ⟨3, 173, 343⟩,
      ⟨125, 174, 343⟩, ⟨3, 174, 342⟩, ⟨125, 175, 342⟩, ⟨3, 175, 341⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
