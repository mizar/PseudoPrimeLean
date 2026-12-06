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
/-- Exact signed convolution for coefficient 66557 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 408830606679885114343155299 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 32, 485⟩, ⟨2, 32, 484⟩, ⟨126, 33, 484⟩, ⟨2, 33, 483⟩,
      ⟨126, 34, 483⟩, ⟨2, 34, 482⟩, ⟨126, 35, 482⟩, ⟨2, 35, 481⟩,
      ⟨126, 36, 481⟩, ⟨2, 36, 480⟩, ⟨126, 37, 480⟩, ⟨2, 37, 479⟩,
      ⟨126, 38, 479⟩, ⟨2, 38, 478⟩, ⟨126, 39, 478⟩, ⟨2, 39, 477⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 405913889688359964472414713 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 40, 477⟩, ⟨2, 40, 476⟩, ⟨126, 41, 476⟩, ⟨2, 41, 475⟩,
      ⟨126, 42, 475⟩, ⟨2, 42, 474⟩, ⟨126, 43, 474⟩, ⟨2, 43, 473⟩,
      ⟨126, 44, 473⟩, ⟨2, 44, 472⟩, ⟨126, 45, 472⟩, ⟨2, 45, 471⟩,
      ⟨126, 46, 471⟩, ⟨2, 46, 470⟩, ⟨126, 47, 470⟩, ⟨2, 47, 469⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -216782587074656644976354636 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 48, 469⟩, ⟨2, 48, 468⟩, ⟨126, 49, 468⟩, ⟨2, 49, 467⟩,
      ⟨126, 50, 467⟩, ⟨2, 50, 466⟩, ⟨126, 51, 466⟩, ⟨2, 51, 465⟩,
      ⟨126, 52, 465⟩, ⟨2, 52, 464⟩, ⟨126, 53, 464⟩, ⟨2, 53, 463⟩,
      ⟨126, 54, 463⟩, ⟨2, 54, 462⟩, ⟨126, 55, 462⟩, ⟨2, 55, 461⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3817035612412430650556227373 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 56, 461⟩, ⟨2, 56, 460⟩, ⟨126, 57, 460⟩, ⟨2, 57, 459⟩,
      ⟨126, 58, 459⟩, ⟨2, 58, 458⟩, ⟨126, 59, 458⟩, ⟨2, 59, 457⟩,
      ⟨126, 60, 457⟩, ⟨2, 60, 456⟩, ⟨126, 61, 456⟩, ⟨2, 61, 455⟩,
      ⟨126, 62, 455⟩, ⟨2, 62, 454⟩, ⟨126, 63, 454⟩, ⟨2, 63, 453⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
