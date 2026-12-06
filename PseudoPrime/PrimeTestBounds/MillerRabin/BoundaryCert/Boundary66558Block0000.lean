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
/-- Exact signed convolution for coefficient 66558 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 189116797250112248527626273 := by
  apply boundary_partition_check_eq
    (rows := [⟨255, 0, 517⟩, ⟨1, 0, 516⟩, ⟨127, 1, 516⟩, ⟨1, 1, 515⟩,
      ⟨127, 2, 515⟩, ⟨1, 2, 514⟩, ⟨127, 3, 514⟩, ⟨1, 3, 513⟩,
      ⟨127, 4, 513⟩, ⟨1, 4, 512⟩, ⟨127, 5, 512⟩, ⟨1, 5, 511⟩,
      ⟨127, 6, 511⟩, ⟨1, 6, 510⟩, ⟨127, 7, 510⟩, ⟨1, 7, 509⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -387017919091106911788186642 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 8, 509⟩, ⟨1, 8, 508⟩, ⟨127, 9, 508⟩, ⟨1, 9, 507⟩,
      ⟨127, 10, 507⟩, ⟨1, 10, 506⟩, ⟨127, 11, 506⟩, ⟨1, 11, 505⟩,
      ⟨127, 12, 505⟩, ⟨1, 12, 504⟩, ⟨127, 13, 504⟩, ⟨1, 13, 503⟩,
      ⟨127, 14, 503⟩, ⟨1, 14, 502⟩, ⟨127, 15, 502⟩, ⟨1, 15, 501⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 396336345154762223247243916 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 16, 501⟩, ⟨1, 16, 500⟩, ⟨127, 17, 500⟩, ⟨1, 17, 499⟩,
      ⟨127, 18, 499⟩, ⟨1, 18, 498⟩, ⟨127, 19, 498⟩, ⟨1, 19, 497⟩,
      ⟨127, 20, 497⟩, ⟨1, 20, 496⟩, ⟨127, 21, 496⟩, ⟨1, 21, 495⟩,
      ⟨127, 22, 495⟩, ⟨1, 22, 494⟩, ⟨127, 23, 494⟩, ⟨1, 23, 493⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66558 - (3200 + i) + 1)) = -466819973130813899448552717 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 24, 493⟩, ⟨1, 24, 492⟩, ⟨127, 25, 492⟩, ⟨1, 25, 491⟩,
      ⟨127, 26, 491⟩, ⟨1, 26, 490⟩, ⟨127, 27, 490⟩, ⟨1, 27, 489⟩,
      ⟨127, 28, 489⟩, ⟨1, 28, 488⟩, ⟨127, 29, 488⟩, ⟨1, 29, 487⟩,
      ⟨127, 30, 487⟩, ⟨1, 30, 486⟩, ⟨127, 31, 486⟩, ⟨1, 31, 485⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
