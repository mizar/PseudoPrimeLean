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
/-- Exact signed convolution for coefficient 66558 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 214942602838222153961325969760861 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 184, 333⟩, ⟨1, 184, 332⟩, ⟨127, 185, 332⟩, ⟨1, 185, 331⟩,
      ⟨127, 186, 331⟩, ⟨1, 186, 330⟩, ⟨127, 187, 330⟩, ⟨1, 187, 329⟩,
      ⟨127, 188, 329⟩, ⟨1, 188, 328⟩, ⟨127, 189, 328⟩, ⟨1, 189, 327⟩,
      ⟨127, 190, 327⟩, ⟨1, 190, 326⟩, ⟨127, 191, 326⟩, ⟨1, 191, 325⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
