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
/-- Exact signed convolution for coefficient 66557 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66557 - (45184 + i) + 1)) = 5861335765021100235172796277575 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 352, 165⟩, ⟨2, 352, 164⟩, ⟨126, 353, 164⟩, ⟨2, 353, 163⟩,
      ⟨126, 354, 163⟩, ⟨2, 354, 162⟩, ⟨126, 355, 162⟩, ⟨2, 355, 161⟩,
      ⟨126, 356, 161⟩, ⟨2, 356, 160⟩, ⟨126, 357, 160⟩, ⟨2, 357, 159⟩,
      ⟨126, 358, 159⟩, ⟨2, 358, 158⟩, ⟨126, 359, 158⟩, ⟨2, 359, 157⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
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
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -8117792197571236858351619396309 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 368, 149⟩, ⟨2, 368, 148⟩, ⟨126, 369, 148⟩, ⟨2, 369, 147⟩,
      ⟨126, 370, 147⟩, ⟨2, 370, 146⟩, ⟨126, 371, 146⟩, ⟨2, 371, 145⟩,
      ⟨126, 372, 145⟩, ⟨2, 372, 144⟩, ⟨126, 373, 144⟩, ⟨2, 373, 143⟩,
      ⟨126, 374, 143⟩, ⟨2, 374, 142⟩, ⟨126, 375, 142⟩, ⟨2, 375, 141⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2235925818759545503851979894277 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 376, 141⟩, ⟨2, 376, 140⟩, ⟨126, 377, 140⟩, ⟨2, 377, 139⟩,
      ⟨126, 378, 139⟩, ⟨2, 378, 138⟩, ⟨126, 379, 138⟩, ⟨2, 379, 137⟩,
      ⟨126, 380, 137⟩, ⟨2, 380, 136⟩, ⟨126, 381, 136⟩, ⟨2, 381, 135⟩,
      ⟨126, 382, 135⟩, ⟨2, 382, 134⟩, ⟨126, 383, 134⟩, ⟨2, 383, 133⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
