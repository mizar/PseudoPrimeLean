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
/-- Exact signed convolution for coefficient 66556 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 727842055404043717643092971391132 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 240, 277⟩, ⟨3, 240, 276⟩, ⟨125, 241, 276⟩, ⟨3, 241, 275⟩,
      ⟨125, 242, 275⟩, ⟨3, 242, 274⟩, ⟨125, 243, 274⟩, ⟨3, 243, 273⟩,
      ⟨125, 244, 273⟩, ⟨3, 244, 272⟩, ⟨125, 245, 272⟩, ⟨3, 245, 271⟩,
      ⟨125, 246, 271⟩, ⟨3, 246, 270⟩, ⟨125, 247, 270⟩, ⟨3, 247, 269⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
