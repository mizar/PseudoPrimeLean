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
/-- Exact signed convolution for coefficient 66557 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 569433411707762895766951109842520 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 216, 301⟩, ⟨2, 216, 300⟩, ⟨126, 217, 300⟩, ⟨2, 217, 299⟩,
      ⟨126, 218, 299⟩, ⟨2, 218, 298⟩, ⟨126, 219, 298⟩, ⟨2, 219, 297⟩,
      ⟨126, 220, 297⟩, ⟨2, 220, 296⟩, ⟨126, 221, 296⟩, ⟨2, 221, 295⟩,
      ⟨126, 222, 295⟩, ⟨2, 222, 294⟩, ⟨126, 223, 294⟩, ⟨2, 223, 293⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
