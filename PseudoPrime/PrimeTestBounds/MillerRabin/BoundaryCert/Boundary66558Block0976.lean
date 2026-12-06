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
/-- Exact signed convolution for coefficient 66558 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -165947986278228688359513322 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 488, 29⟩, ⟨1, 488, 28⟩, ⟨127, 489, 28⟩, ⟨1, 489, 27⟩,
      ⟨127, 490, 27⟩, ⟨1, 490, 26⟩, ⟨127, 491, 26⟩, ⟨1, 491, 25⟩,
      ⟨127, 492, 25⟩, ⟨1, 492, 24⟩, ⟨127, 493, 24⟩, ⟨1, 493, 23⟩,
      ⟨127, 494, 23⟩, ⟨1, 494, 22⟩, ⟨127, 495, 22⟩, ⟨1, 495, 21⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
