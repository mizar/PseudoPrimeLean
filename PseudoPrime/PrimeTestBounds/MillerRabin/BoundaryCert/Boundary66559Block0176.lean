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
/-- Exact signed convolution for coefficient 66559 on indices 22656 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_176 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 341515487954259016303110019850796 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 176, 341⟩, ⟨128, 177, 340⟩, ⟨128, 178, 339⟩, ⟨128, 179, 338⟩,
      ⟨128, 180, 337⟩, ⟨128, 181, 336⟩, ⟨128, 182, 335⟩, ⟨128, 183, 334⟩,
      ⟨128, 184, 333⟩, ⟨128, 185, 332⟩, ⟨128, 186, 331⟩, ⟨128, 187, 330⟩,
      ⟨128, 188, 329⟩, ⟨128, 189, 328⟩, ⟨128, 190, 327⟩, ⟨128, 191, 326⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
