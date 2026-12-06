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
/-- Exact signed convolution for coefficient 66558 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 727891458769161346004262482342906 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 240, 277⟩, ⟨1, 240, 276⟩, ⟨127, 241, 276⟩, ⟨1, 241, 275⟩,
      ⟨127, 242, 275⟩, ⟨1, 242, 274⟩, ⟨127, 243, 274⟩, ⟨1, 243, 273⟩,
      ⟨127, 244, 273⟩, ⟨1, 244, 272⟩, ⟨127, 245, 272⟩, ⟨1, 245, 271⟩,
      ⟨127, 246, 271⟩, ⟨1, 246, 270⟩, ⟨127, 247, 270⟩, ⟨1, 247, 269⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
