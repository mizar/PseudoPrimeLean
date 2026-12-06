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
/-- Exact signed convolution for coefficient 66556 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 408850569346719807631999374 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 32, 485⟩, ⟨3, 32, 484⟩, ⟨125, 33, 484⟩, ⟨3, 33, 483⟩,
      ⟨125, 34, 483⟩, ⟨3, 34, 482⟩, ⟨125, 35, 482⟩, ⟨3, 35, 481⟩,
      ⟨125, 36, 481⟩, ⟨3, 36, 480⟩, ⟨125, 37, 480⟩, ⟨3, 37, 479⟩,
      ⟨125, 38, 479⟩, ⟨3, 38, 478⟩, ⟨125, 39, 478⟩, ⟨3, 39, 477⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 405933709810576342368978011 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 40, 477⟩, ⟨3, 40, 476⟩, ⟨125, 41, 476⟩, ⟨3, 41, 475⟩,
      ⟨125, 42, 475⟩, ⟨3, 42, 474⟩, ⟨125, 43, 474⟩, ⟨3, 43, 473⟩,
      ⟨125, 44, 473⟩, ⟨3, 44, 472⟩, ⟨125, 45, 472⟩, ⟨3, 45, 471⟩,
      ⟨125, 46, 471⟩, ⟨3, 46, 470⟩, ⟨125, 47, 470⟩, ⟨3, 47, 469⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -216793172504353805722416973 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 48, 469⟩, ⟨3, 48, 468⟩, ⟨125, 49, 468⟩, ⟨3, 49, 467⟩,
      ⟨125, 50, 467⟩, ⟨3, 50, 466⟩, ⟨125, 51, 466⟩, ⟨3, 51, 465⟩,
      ⟨125, 52, 465⟩, ⟨3, 52, 464⟩, ⟨125, 53, 464⟩, ⟨3, 53, 463⟩,
      ⟨125, 54, 463⟩, ⟨3, 54, 462⟩, ⟨125, 55, 462⟩, ⟨3, 55, 461⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3817221988026323597025901803 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 56, 461⟩, ⟨3, 56, 460⟩, ⟨125, 57, 460⟩, ⟨3, 57, 459⟩,
      ⟨125, 58, 459⟩, ⟨3, 58, 458⟩, ⟨125, 59, 458⟩, ⟨3, 59, 457⟩,
      ⟨125, 60, 457⟩, ⟨3, 60, 456⟩, ⟨125, 61, 456⟩, ⟨3, 61, 455⟩,
      ⟨125, 62, 455⟩, ⟨3, 62, 454⟩, ⟨125, 63, 454⟩, ⟨3, 63, 453⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
