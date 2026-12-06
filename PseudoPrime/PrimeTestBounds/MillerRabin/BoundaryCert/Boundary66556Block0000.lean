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
/-- Exact signed convolution for coefficient 66556 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 189135267954292951490779266 := by
  apply boundary_partition_check_eq
    (rows := [⟨253, 0, 517⟩, ⟨3, 0, 516⟩, ⟨125, 1, 516⟩, ⟨3, 1, 515⟩,
      ⟨125, 2, 515⟩, ⟨3, 2, 514⟩, ⟨125, 3, 514⟩, ⟨3, 3, 513⟩,
      ⟨125, 4, 513⟩, ⟨3, 4, 512⟩, ⟨125, 5, 512⟩, ⟨3, 5, 511⟩,
      ⟨125, 6, 511⟩, ⟨3, 6, 510⟩, ⟨125, 7, 510⟩, ⟨3, 7, 509⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -387055715642986910872873406 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 8, 509⟩, ⟨3, 8, 508⟩, ⟨125, 9, 508⟩, ⟨3, 9, 507⟩,
      ⟨125, 10, 507⟩, ⟨3, 10, 506⟩, ⟨125, 11, 506⟩, ⟨3, 11, 505⟩,
      ⟨125, 12, 505⟩, ⟨3, 12, 504⟩, ⟨125, 13, 504⟩, ⟨3, 13, 503⟩,
      ⟨125, 14, 503⟩, ⟨3, 14, 502⟩, ⟨125, 15, 502⟩, ⟨3, 15, 501⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 396375051771685074646918558 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 16, 501⟩, ⟨3, 16, 500⟩, ⟨125, 17, 500⟩, ⟨3, 17, 499⟩,
      ⟨125, 18, 499⟩, ⟨3, 18, 498⟩, ⟨125, 19, 498⟩, ⟨3, 19, 497⟩,
      ⟨125, 20, 497⟩, ⟨3, 20, 496⟩, ⟨125, 21, 496⟩, ⟨3, 21, 495⟩,
      ⟨125, 22, 495⟩, ⟨3, 22, 494⟩, ⟨125, 23, 494⟩, ⟨3, 23, 493⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66556 - (3200 + i) + 1)) = -466865563403820440650813120 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 24, 493⟩, ⟨3, 24, 492⟩, ⟨125, 25, 492⟩, ⟨3, 25, 491⟩,
      ⟨125, 26, 491⟩, ⟨3, 26, 490⟩, ⟨125, 27, 490⟩, ⟨3, 27, 489⟩,
      ⟨125, 28, 489⟩, ⟨3, 28, 488⟩, ⟨125, 29, 488⟩, ⟨3, 29, 487⟩,
      ⟨125, 30, 487⟩, ⟨3, 30, 486⟩, ⟨125, 31, 486⟩, ⟨3, 31, 485⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
