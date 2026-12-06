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
/-- Exact signed convolution for coefficient 66556 on indices 46208 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_720 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66556 - (46208 + i) + 1)) = -8797895820029894053362468283721 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 360, 157⟩, ⟨3, 360, 156⟩, ⟨125, 361, 156⟩, ⟨3, 361, 155⟩,
      ⟨125, 362, 155⟩, ⟨3, 362, 154⟩, ⟨125, 363, 154⟩, ⟨3, 363, 153⟩,
      ⟨125, 364, 153⟩, ⟨3, 364, 152⟩, ⟨125, 365, 152⟩, ⟨3, 365, 151⟩,
      ⟨125, 366, 151⟩, ⟨3, 366, 150⟩, ⟨125, 367, 150⟩, ⟨3, 367, 149⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
