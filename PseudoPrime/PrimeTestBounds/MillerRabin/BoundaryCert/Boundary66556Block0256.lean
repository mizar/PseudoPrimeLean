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
/-- Exact signed convolution for coefficient 66556 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 904987030655002733408230634896 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 128, 389⟩, ⟨3, 128, 388⟩, ⟨125, 129, 388⟩, ⟨3, 129, 387⟩,
      ⟨125, 130, 387⟩, ⟨3, 130, 386⟩, ⟨125, 131, 386⟩, ⟨3, 131, 385⟩,
      ⟨125, 132, 385⟩, ⟨3, 132, 384⟩, ⟨125, 133, 384⟩, ⟨3, 133, 383⟩,
      ⟨125, 134, 383⟩, ⟨3, 134, 382⟩, ⟨125, 135, 382⟩, ⟨3, 135, 381⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -3710178602910758241216791908912 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 136, 381⟩, ⟨3, 136, 380⟩, ⟨125, 137, 380⟩, ⟨3, 137, 379⟩,
      ⟨125, 138, 379⟩, ⟨3, 138, 378⟩, ⟨125, 139, 378⟩, ⟨3, 139, 377⟩,
      ⟨125, 140, 377⟩, ⟨3, 140, 376⟩, ⟨125, 141, 376⟩, ⟨3, 141, 375⟩,
      ⟨125, 142, 375⟩, ⟨3, 142, 374⟩, ⟨125, 143, 374⟩, ⟨3, 143, 373⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -9170355465029642541150090336284 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 144, 373⟩, ⟨3, 144, 372⟩, ⟨125, 145, 372⟩, ⟨3, 145, 371⟩,
      ⟨125, 146, 371⟩, ⟨3, 146, 370⟩, ⟨125, 147, 370⟩, ⟨3, 147, 369⟩,
      ⟨125, 148, 369⟩, ⟨3, 148, 368⟩, ⟨125, 149, 368⟩, ⟨3, 149, 367⟩,
      ⟨125, 150, 367⟩, ⟨3, 150, 366⟩, ⟨125, 151, 366⟩, ⟨3, 151, 365⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6927677012633966643097708798108 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 152, 365⟩, ⟨3, 152, 364⟩, ⟨125, 153, 364⟩, ⟨3, 153, 363⟩,
      ⟨125, 154, 363⟩, ⟨3, 154, 362⟩, ⟨125, 155, 362⟩, ⟨3, 155, 361⟩,
      ⟨125, 156, 361⟩, ⟨3, 156, 360⟩, ⟨125, 157, 360⟩, ⟨3, 157, 359⟩,
      ⟨125, 158, 359⟩, ⟨3, 158, 358⟩, ⟨125, 159, 358⟩, ⟨3, 159, 357⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
