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
/-- Exact signed convolution for coefficient 66558 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 904899245211171882793110390851 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 128, 389⟩, ⟨1, 128, 388⟩, ⟨127, 129, 388⟩, ⟨1, 129, 387⟩,
      ⟨127, 130, 387⟩, ⟨1, 130, 386⟩, ⟨127, 131, 386⟩, ⟨1, 131, 385⟩,
      ⟨127, 132, 385⟩, ⟨1, 132, 384⟩, ⟨127, 133, 384⟩, ⟨1, 133, 383⟩,
      ⟨127, 134, 383⟩, ⟨1, 134, 382⟩, ⟨127, 135, 382⟩, ⟨1, 135, 381⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -3709810205482410709992132841585 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 136, 381⟩, ⟨1, 136, 380⟩, ⟨127, 137, 380⟩, ⟨1, 137, 379⟩,
      ⟨127, 138, 379⟩, ⟨1, 138, 378⟩, ⟨127, 139, 378⟩, ⟨1, 139, 377⟩,
      ⟨127, 140, 377⟩, ⟨1, 140, 376⟩, ⟨127, 141, 376⟩, ⟨1, 141, 375⟩,
      ⟨127, 142, 375⟩, ⟨1, 142, 374⟩, ⟨127, 143, 374⟩, ⟨1, 143, 373⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -9169431901286628822157911766067 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 144, 373⟩, ⟨1, 144, 372⟩, ⟨127, 145, 372⟩, ⟨1, 145, 371⟩,
      ⟨127, 146, 371⟩, ⟨1, 146, 370⟩, ⟨127, 147, 370⟩, ⟨1, 147, 369⟩,
      ⟨127, 148, 369⟩, ⟨1, 148, 368⟩, ⟨127, 149, 368⟩, ⟨1, 149, 367⟩,
      ⟨127, 150, 367⟩, ⟨1, 150, 366⟩, ⟨127, 151, 366⟩, ⟨1, 151, 365⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6926983562164208218065023490628 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 152, 365⟩, ⟨1, 152, 364⟩, ⟨127, 153, 364⟩, ⟨1, 153, 363⟩,
      ⟨127, 154, 363⟩, ⟨1, 154, 362⟩, ⟨127, 155, 362⟩, ⟨1, 155, 361⟩,
      ⟨127, 156, 361⟩, ⟨1, 156, 360⟩, ⟨127, 157, 360⟩, ⟨1, 157, 359⟩,
      ⟨127, 158, 359⟩, ⟨1, 158, 358⟩, ⟨127, 159, 358⟩, ⟨1, 159, 357⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
