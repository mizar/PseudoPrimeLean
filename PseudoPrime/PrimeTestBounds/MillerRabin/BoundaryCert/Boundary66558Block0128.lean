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
/-- Exact signed convolution for coefficient 66558 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -210413882924258912703902449 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 64, 453⟩, ⟨1, 64, 452⟩, ⟨127, 65, 452⟩, ⟨1, 65, 451⟩,
      ⟨127, 66, 451⟩, ⟨1, 66, 450⟩, ⟨127, 67, 450⟩, ⟨1, 67, 449⟩,
      ⟨127, 68, 449⟩, ⟨1, 68, 448⟩, ⟨127, 69, 448⟩, ⟨1, 69, 447⟩,
      ⟨127, 70, 447⟩, ⟨1, 70, 446⟩, ⟨127, 71, 446⟩, ⟨1, 71, 445⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 14395553283646014067481605807 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 72, 445⟩, ⟨1, 72, 444⟩, ⟨127, 73, 444⟩, ⟨1, 73, 443⟩,
      ⟨127, 74, 443⟩, ⟨1, 74, 442⟩, ⟨127, 75, 442⟩, ⟨1, 75, 441⟩,
      ⟨127, 76, 441⟩, ⟨1, 76, 440⟩, ⟨127, 77, 440⟩, ⟨1, 77, 439⟩,
      ⟨127, 78, 439⟩, ⟨1, 78, 438⟩, ⟨127, 79, 438⟩, ⟨1, 79, 437⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 9111727775677711115751544163 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 80, 437⟩, ⟨1, 80, 436⟩, ⟨127, 81, 436⟩, ⟨1, 81, 435⟩,
      ⟨127, 82, 435⟩, ⟨1, 82, 434⟩, ⟨127, 83, 434⟩, ⟨1, 83, 433⟩,
      ⟨127, 84, 433⟩, ⟨1, 84, 432⟩, ⟨127, 85, 432⟩, ⟨1, 85, 431⟩,
      ⟨127, 86, 431⟩, ⟨1, 86, 430⟩, ⟨127, 87, 430⟩, ⟨1, 87, 429⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 53652712258348862822486733536 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 88, 429⟩, ⟨1, 88, 428⟩, ⟨127, 89, 428⟩, ⟨1, 89, 427⟩,
      ⟨127, 90, 427⟩, ⟨1, 90, 426⟩, ⟨127, 91, 426⟩, ⟨1, 91, 425⟩,
      ⟨127, 92, 425⟩, ⟨1, 92, 424⟩, ⟨127, 93, 424⟩, ⟨1, 93, 423⟩,
      ⟨127, 94, 423⟩, ⟨1, 94, 422⟩, ⟨127, 95, 422⟩, ⟨1, 95, 421⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
