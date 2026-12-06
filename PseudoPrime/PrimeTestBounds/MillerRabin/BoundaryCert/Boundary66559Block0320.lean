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
/-- Exact signed convolution for coefficient 66559 on indices 41088 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_320 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 478875879693627831296686327054772 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 320, 197⟩, ⟨128, 321, 196⟩, ⟨128, 322, 195⟩, ⟨128, 323, 194⟩,
      ⟨128, 324, 193⟩, ⟨128, 325, 192⟩, ⟨128, 326, 191⟩, ⟨128, 327, 190⟩,
      ⟨128, 328, 189⟩, ⟨128, 329, 188⟩, ⟨128, 330, 187⟩, ⟨128, 331, 186⟩,
      ⟨128, 332, 185⟩, ⟨128, 333, 184⟩, ⟨128, 334, 183⟩, ⟨128, 335, 182⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
