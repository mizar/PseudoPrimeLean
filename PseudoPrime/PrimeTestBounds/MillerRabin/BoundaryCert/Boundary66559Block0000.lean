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
/-- Exact signed convolution for coefficient 66559 on indices 0 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_0 :
    (∑ i ∈ Finset.range 2176, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -197891459218406200163736893 := by
  apply boundary_partition_check_eq
    (rows := [⟨256, 0, 517⟩, ⟨128, 1, 516⟩, ⟨128, 2, 515⟩, ⟨128, 3, 514⟩,
      ⟨128, 4, 513⟩, ⟨128, 5, 512⟩, ⟨128, 6, 511⟩, ⟨128, 7, 510⟩,
      ⟨128, 8, 509⟩, ⟨128, 9, 508⟩, ⟨128, 10, 507⟩, ⟨128, 11, 506⟩,
      ⟨128, 12, 505⟩, ⟨128, 13, 504⟩, ⟨128, 14, 503⟩, ⟨128, 15, 502⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 2176 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_16 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = -70480186400759723411142009 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 16, 501⟩, ⟨128, 17, 500⟩, ⟨128, 18, 499⟩, ⟨128, 19, 498⟩,
      ⟨128, 20, 497⟩, ⟨128, 21, 496⟩, ⟨128, 22, 495⟩, ⟨128, 23, 494⟩,
      ⟨128, 24, 493⟩, ⟨128, 25, 492⟩, ⟨128, 26, 491⟩, ⟨128, 27, 490⟩,
      ⟨128, 28, 489⟩, ⟨128, 29, 488⟩, ⟨128, 30, 487⟩, ⟨128, 31, 486⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 4224 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_32 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 814664936615249439392708419 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 32, 485⟩, ⟨128, 33, 484⟩, ⟨128, 34, 483⟩, ⟨128, 35, 482⟩,
      ⟨128, 36, 481⟩, ⟨128, 37, 480⟩, ⟨128, 38, 479⟩, ⟨128, 39, 478⟩,
      ⟨128, 40, 477⟩, ⟨128, 41, 476⟩, ⟨128, 42, 475⟩, ⟨128, 43, 474⟩,
      ⟨128, 44, 473⟩, ⟨128, 45, 472⟩, ⟨128, 46, 471⟩, ⟨128, 47, 470⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 6272 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_48 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 3599901470692009453427855646 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 48, 469⟩, ⟨128, 49, 468⟩, ⟨128, 50, 467⟩, ⟨128, 51, 466⟩,
      ⟨128, 52, 465⟩, ⟨128, 53, 464⟩, ⟨128, 54, 463⟩, ⟨128, 55, 462⟩,
      ⟨128, 56, 461⟩, ⟨128, 57, 460⟩, ⟨128, 58, 459⟩, ⟨128, 59, 458⟩,
      ⟨128, 60, 457⟩, ⟨128, 61, 456⟩, ⟨128, 62, 455⟩, ⟨128, 63, 454⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
