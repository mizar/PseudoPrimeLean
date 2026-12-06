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
/-- Exact signed convolution for coefficient 66557 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6927330282936735988648784933014 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 152, 365⟩, ⟨2, 152, 364⟩, ⟨126, 153, 364⟩, ⟨2, 153, 363⟩,
      ⟨126, 154, 363⟩, ⟨2, 154, 362⟩, ⟨126, 155, 362⟩, ⟨2, 155, 361⟩,
      ⟨126, 156, 361⟩, ⟨2, 156, 360⟩, ⟨126, 157, 360⟩, ⟨2, 157, 359⟩,
      ⟨126, 158, 359⟩, ⟨2, 158, 358⟩, ⟨126, 159, 358⟩, ⟨2, 159, 357⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
