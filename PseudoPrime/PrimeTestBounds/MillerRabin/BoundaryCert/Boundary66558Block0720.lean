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
/-- Exact signed convolution for coefficient 66558 on indices 46208 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_720 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (46208 + i + 1) *
      refinedSplineSample (66558 - (46208 + i) + 1)) = -8786584697794831147638744218942 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 360, 157⟩, ⟨1, 360, 156⟩, ⟨127, 361, 156⟩, ⟨1, 361, 155⟩,
      ⟨127, 362, 155⟩, ⟨1, 362, 154⟩, ⟨127, 363, 154⟩, ⟨1, 363, 153⟩,
      ⟨127, 364, 153⟩, ⟨1, 364, 152⟩, ⟨127, 365, 152⟩, ⟨1, 365, 151⟩,
      ⟨127, 366, 151⟩, ⟨1, 366, 150⟩, ⟨127, 367, 150⟩, ⟨1, 367, 149⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
