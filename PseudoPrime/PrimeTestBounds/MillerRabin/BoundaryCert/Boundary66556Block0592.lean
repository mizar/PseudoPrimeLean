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
/-- Exact signed convolution for coefficient 66556 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 551006527219029779533871000659270 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 296, 221⟩, ⟨3, 296, 220⟩, ⟨125, 297, 220⟩, ⟨3, 297, 219⟩,
      ⟨125, 298, 219⟩, ⟨3, 298, 218⟩, ⟨125, 299, 218⟩, ⟨3, 299, 217⟩,
      ⟨125, 300, 217⟩, ⟨3, 300, 216⟩, ⟨125, 301, 216⟩, ⟨3, 301, 215⟩,
      ⟨125, 302, 215⟩, ⟨3, 302, 214⟩, ⟨125, 303, 214⟩, ⟨3, 303, 213⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
