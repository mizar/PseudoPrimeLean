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
/-- Exact signed convolution for coefficient 66559 on indices 10368 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_80 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 62761376653150109501202117795 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 80, 437⟩, ⟨128, 81, 436⟩, ⟨128, 82, 435⟩, ⟨128, 83, 434⟩,
      ⟨128, 84, 433⟩, ⟨128, 85, 432⟩, ⟨128, 86, 431⟩, ⟨128, 87, 430⟩,
      ⟨128, 88, 429⟩, ⟨128, 89, 428⟩, ⟨128, 90, 427⟩, ⟨128, 91, 426⟩,
      ⟨128, 92, 425⟩, ⟨128, 93, 424⟩, ⟨128, 94, 423⟩, ⟨128, 95, 422⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
