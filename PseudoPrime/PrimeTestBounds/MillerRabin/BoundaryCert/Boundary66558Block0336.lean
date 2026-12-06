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
/-- Exact signed convolution for coefficient 66558 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 57286627990839612670610365025182 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 168, 349⟩, ⟨1, 168, 348⟩, ⟨127, 169, 348⟩, ⟨1, 169, 347⟩,
      ⟨127, 170, 347⟩, ⟨1, 170, 346⟩, ⟨127, 171, 346⟩, ⟨1, 171, 345⟩,
      ⟨127, 172, 345⟩, ⟨1, 172, 344⟩, ⟨127, 173, 344⟩, ⟨1, 173, 343⟩,
      ⟨127, 174, 343⟩, ⟨1, 174, 342⟩, ⟨127, 175, 342⟩, ⟨1, 175, 341⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
