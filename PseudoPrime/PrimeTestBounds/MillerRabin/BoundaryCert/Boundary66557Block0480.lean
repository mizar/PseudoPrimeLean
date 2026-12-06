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
/-- Exact signed convolution for coefficient 66557 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 727866759962272268464761609789858 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 240, 277⟩, ⟨2, 240, 276⟩, ⟨126, 241, 276⟩, ⟨2, 241, 275⟩,
      ⟨126, 242, 275⟩, ⟨2, 242, 274⟩, ⟨126, 243, 274⟩, ⟨2, 243, 273⟩,
      ⟨126, 244, 273⟩, ⟨2, 244, 272⟩, ⟨126, 245, 272⟩, ⟨2, 245, 271⟩,
      ⟨126, 246, 271⟩, ⟨2, 246, 270⟩, ⟨126, 247, 270⟩, ⟨2, 247, 269⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
