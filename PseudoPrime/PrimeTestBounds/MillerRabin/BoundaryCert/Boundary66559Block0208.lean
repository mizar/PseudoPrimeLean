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
/-- Exact signed convolution for coefficient 66559 on indices 26752 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_208 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 1062166021716834564042130913984531 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 208, 309⟩, ⟨128, 209, 308⟩, ⟨128, 210, 307⟩, ⟨128, 211, 306⟩,
      ⟨128, 212, 305⟩, ⟨128, 213, 304⟩, ⟨128, 214, 303⟩, ⟨128, 215, 302⟩,
      ⟨128, 216, 301⟩, ⟨128, 217, 300⟩, ⟨128, 218, 299⟩, ⟨128, 219, 298⟩,
      ⟨128, 220, 297⟩, ⟨128, 221, 296⟩, ⟨128, 222, 295⟩, ⟨128, 223, 294⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
