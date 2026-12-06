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

/-! # Finite convolution blocks at the spline boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5836880713911892558587241860060 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 352, 165⟩, ⟨3, 352, 164⟩, ⟨125, 353, 164⟩, ⟨3, 353, 163⟩,
      ⟨125, 354, 163⟩, ⟨3, 354, 162⟩, ⟨125, 355, 162⟩, ⟨3, 355, 161⟩,
      ⟨125, 356, 161⟩, ⟨3, 356, 160⟩, ⟨125, 357, 160⟩, ⟨3, 357, 159⟩,
      ⟨125, 358, 159⟩, ⟨3, 358, 158⟩, ⟨125, 359, 158⟩, ⟨3, 359, 157⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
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
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -8113403295236914645702238991239 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 368, 149⟩, ⟨3, 368, 148⟩, ⟨125, 369, 148⟩, ⟨3, 369, 147⟩,
      ⟨125, 370, 147⟩, ⟨3, 370, 146⟩, ⟨125, 371, 146⟩, ⟨3, 371, 145⟩,
      ⟨125, 372, 145⟩, ⟨3, 372, 144⟩, ⟨125, 373, 144⟩, ⟨3, 373, 143⟩,
      ⟨125, 374, 143⟩, ⟨3, 374, 142⟩, ⟨125, 375, 142⟩, ⟨3, 375, 141⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2230609864440766818413497449947 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 376, 141⟩, ⟨3, 376, 140⟩, ⟨125, 377, 140⟩, ⟨3, 377, 139⟩,
      ⟨125, 378, 139⟩, ⟨3, 378, 138⟩, ⟨125, 379, 138⟩, ⟨3, 379, 137⟩,
      ⟨125, 380, 137⟩, ⟨3, 380, 136⟩, ⟨125, 381, 136⟩, ⟨3, 381, 135⟩,
      ⟨125, 382, 135⟩, ⟨3, 382, 134⟩, ⟨125, 383, 134⟩, ⟨3, 383, 133⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
