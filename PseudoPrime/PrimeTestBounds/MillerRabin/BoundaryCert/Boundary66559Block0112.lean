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
/-- Exact signed convolution for coefficient 66559 on indices 14464 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_112 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1929439006755351636103609353896 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 112, 405⟩, ⟨128, 113, 404⟩, ⟨128, 114, 403⟩, ⟨128, 115, 402⟩,
      ⟨128, 116, 401⟩, ⟨128, 117, 400⟩, ⟨128, 118, 399⟩, ⟨128, 119, 398⟩,
      ⟨128, 120, 397⟩, ⟨128, 121, 396⟩, ⟨128, 122, 395⟩, ⟨128, 123, 394⟩,
      ⟨128, 124, 393⟩, ⟨128, 125, 392⟩, ⟨128, 126, 391⟩, ⟨128, 127, 390⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
