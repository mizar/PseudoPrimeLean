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
/-- Exact signed convolution for coefficient 66558 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 569438096828273661264317494290256 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 216, 301⟩, ⟨1, 216, 300⟩, ⟨127, 217, 300⟩, ⟨1, 217, 299⟩,
      ⟨127, 218, 299⟩, ⟨1, 218, 298⟩, ⟨127, 219, 298⟩, ⟨1, 219, 297⟩,
      ⟨127, 220, 297⟩, ⟨1, 220, 296⟩, ⟨127, 221, 296⟩, ⟨1, 221, 295⟩,
      ⟨127, 222, 295⟩, ⟨1, 222, 294⟩, ⟨127, 223, 294⟩, ⟨1, 223, 293⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
