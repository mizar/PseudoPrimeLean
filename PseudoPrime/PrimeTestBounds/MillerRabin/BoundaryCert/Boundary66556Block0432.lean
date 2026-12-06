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
/-- Exact signed convolution for coefficient 66556 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 569428722116981935953163965443038 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 216, 301⟩, ⟨3, 216, 300⟩, ⟨125, 217, 300⟩, ⟨3, 217, 299⟩,
      ⟨125, 218, 299⟩, ⟨3, 218, 298⟩, ⟨125, 219, 298⟩, ⟨3, 219, 297⟩,
      ⟨125, 220, 297⟩, ⟨3, 220, 296⟩, ⟨125, 221, 296⟩, ⟨3, 221, 295⟩,
      ⟨125, 222, 295⟩, ⟨3, 222, 294⟩, ⟨125, 223, 294⟩, ⟨3, 223, 293⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
