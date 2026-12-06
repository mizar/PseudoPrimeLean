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
/-- Exact signed convolution for coefficient 66558 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 551158210357496380027594226728762 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 296, 221⟩, ⟨1, 296, 220⟩, ⟨127, 297, 220⟩, ⟨1, 297, 219⟩,
      ⟨127, 298, 219⟩, ⟨1, 298, 218⟩, ⟨127, 299, 218⟩, ⟨1, 299, 217⟩,
      ⟨127, 300, 217⟩, ⟨1, 300, 216⟩, ⟨127, 301, 216⟩, ⟨1, 301, 215⟩,
      ⟨127, 302, 215⟩, ⟨1, 302, 214⟩, ⟨127, 303, 214⟩, ⟨1, 303, 213⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
