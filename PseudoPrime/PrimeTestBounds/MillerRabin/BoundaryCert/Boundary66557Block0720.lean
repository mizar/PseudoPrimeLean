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
/-- Exact signed convolution for coefficient 66557 on indices 46208 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_720 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66557 - (46208 + i) + 1)) = -8792247392498476449820132597051 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 360, 157⟩, ⟨2, 360, 156⟩, ⟨126, 361, 156⟩, ⟨2, 361, 155⟩,
      ⟨126, 362, 155⟩, ⟨2, 362, 154⟩, ⟨126, 363, 154⟩, ⟨2, 363, 153⟩,
      ⟨126, 364, 153⟩, ⟨2, 364, 152⟩, ⟨126, 365, 152⟩, ⟨2, 365, 151⟩,
      ⟨126, 366, 151⟩, ⟨2, 366, 150⟩, ⟨126, 367, 150⟩, ⟨2, 367, 149⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
