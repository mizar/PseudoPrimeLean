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
/-- Exact signed convolution for coefficient 66558 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5885811065771565147533708713751 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 352, 165⟩, ⟨1, 352, 164⟩, ⟨127, 353, 164⟩, ⟨1, 353, 163⟩,
      ⟨127, 354, 163⟩, ⟨1, 354, 162⟩, ⟨127, 355, 162⟩, ⟨1, 355, 161⟩,
      ⟨127, 356, 161⟩, ⟨1, 356, 160⟩, ⟨127, 357, 160⟩, ⟨1, 357, 159⟩,
      ⟨127, 358, 159⟩, ⟨1, 358, 158⟩, ⟨127, 359, 158⟩, ⟨1, 359, 157⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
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
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -8122175902769816778219111816088 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 368, 149⟩, ⟨1, 368, 148⟩, ⟨127, 369, 148⟩, ⟨1, 369, 147⟩,
      ⟨127, 370, 147⟩, ⟨1, 370, 146⟩, ⟨127, 371, 146⟩, ⟨1, 371, 145⟩,
      ⟨127, 372, 145⟩, ⟨1, 372, 144⟩, ⟨127, 373, 144⟩, ⟨1, 373, 143⟩,
      ⟨127, 374, 143⟩, ⟨1, 374, 142⟩, ⟨127, 375, 142⟩, ⟨1, 375, 141⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2241243872695057529396564759949 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 376, 141⟩, ⟨1, 376, 140⟩, ⟨127, 377, 140⟩, ⟨1, 377, 139⟩,
      ⟨127, 378, 139⟩, ⟨1, 378, 138⟩, ⟨127, 379, 138⟩, ⟨1, 379, 137⟩,
      ⟨127, 380, 137⟩, ⟨1, 380, 136⟩, ⟨127, 381, 136⟩, ⟨1, 381, 135⟩,
      ⟨127, 382, 135⟩, ⟨1, 382, 134⟩, ⟨127, 383, 134⟩, ⟨1, 383, 133⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
