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
/-- Exact signed convolution for coefficient 66557 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66557 - (0 + i) + 1)) = 189126032242447096330571775 := by
  apply boundary_partition_check_eq
    (rows := [⟨254, 0, 517⟩, ⟨2, 0, 516⟩, ⟨126, 1, 516⟩, ⟨2, 1, 515⟩,
      ⟨126, 2, 515⟩, ⟨2, 2, 514⟩, ⟨126, 3, 514⟩, ⟨2, 3, 513⟩,
      ⟨126, 4, 513⟩, ⟨2, 4, 512⟩, ⟨126, 5, 512⟩, ⟨2, 5, 511⟩,
      ⟨126, 6, 511⟩, ⟨2, 6, 510⟩, ⟨126, 7, 510⟩, ⟨2, 7, 509⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -387036816905628252438255175 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 8, 509⟩, ⟨2, 8, 508⟩, ⟨126, 9, 508⟩, ⟨2, 9, 507⟩,
      ⟨126, 10, 507⟩, ⟨2, 10, 506⟩, ⟨126, 11, 506⟩, ⟨2, 11, 505⟩,
      ⟨126, 12, 505⟩, ⟨2, 12, 504⟩, ⟨126, 13, 504⟩, ⟨2, 13, 503⟩,
      ⟨126, 14, 503⟩, ⟨2, 14, 502⟩, ⟨126, 15, 502⟩, ⟨2, 15, 501⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 396355697990783931513622861 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 16, 501⟩, ⟨2, 16, 500⟩, ⟨126, 17, 500⟩, ⟨2, 17, 499⟩,
      ⟨126, 18, 499⟩, ⟨2, 18, 498⟩, ⟨126, 19, 498⟩, ⟨2, 19, 497⟩,
      ⟨126, 20, 497⟩, ⟨2, 20, 496⟩, ⟨126, 21, 496⟩, ⟨2, 21, 495⟩,
      ⟨126, 22, 495⟩, ⟨2, 22, 494⟩, ⟨126, 23, 494⟩, ⟨2, 23, 493⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 3200 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_48 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66557 - (3200 + i) + 1)) = -466842767710624760120818063 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 24, 493⟩, ⟨2, 24, 492⟩, ⟨126, 25, 492⟩, ⟨2, 25, 491⟩,
      ⟨126, 26, 491⟩, ⟨2, 26, 490⟩, ⟨126, 27, 490⟩, ⟨2, 27, 489⟩,
      ⟨126, 28, 489⟩, ⟨2, 28, 488⟩, ⟨126, 29, 488⟩, ⟨2, 29, 487⟩,
      ⟨126, 30, 487⟩, ⟨2, 30, 486⟩, ⟨126, 31, 486⟩, ⟨2, 31, 485⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
