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
/-- Exact signed convolution for coefficient 66557 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66557 - (16512 + i) + 1)) = 904943136714598322824233213181 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 128, 389⟩, ⟨2, 128, 388⟩, ⟨126, 129, 388⟩, ⟨2, 129, 387⟩,
      ⟨126, 130, 387⟩, ⟨2, 130, 386⟩, ⟨126, 131, 386⟩, ⟨2, 131, 385⟩,
      ⟨126, 132, 385⟩, ⟨2, 132, 384⟩, ⟨126, 133, 384⟩, ⟨2, 133, 383⟩,
      ⟨126, 134, 383⟩, ⟨2, 134, 382⟩, ⟨126, 135, 382⟩, ⟨2, 135, 381⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -3709994397715411212420543075946 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 136, 381⟩, ⟨2, 136, 380⟩, ⟨126, 137, 380⟩, ⟨2, 137, 379⟩,
      ⟨126, 138, 379⟩, ⟨2, 138, 378⟩, ⟨126, 139, 378⟩, ⟨2, 139, 377⟩,
      ⟨126, 140, 377⟩, ⟨2, 140, 376⟩, ⟨126, 141, 376⟩, ⟨2, 141, 375⟩,
      ⟨126, 142, 375⟩, ⟨2, 142, 374⟩, ⟨126, 143, 374⟩, ⟨2, 143, 373⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -9169893669907774663007430031889 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 144, 373⟩, ⟨2, 144, 372⟩, ⟨126, 145, 372⟩, ⟨2, 145, 371⟩,
      ⟨126, 146, 371⟩, ⟨2, 146, 370⟩, ⟨126, 147, 370⟩, ⟨2, 147, 369⟩,
      ⟨126, 148, 369⟩, ⟨2, 148, 368⟩, ⟨126, 149, 368⟩, ⟨2, 149, 367⟩,
      ⟨126, 150, 367⟩, ⟨2, 150, 366⟩, ⟨126, 151, 366⟩, ⟨2, 151, 365⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66557 - (19584 + i) + 1)) = -6927330282936735988648784933014 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 152, 365⟩, ⟨2, 152, 364⟩, ⟨126, 153, 364⟩, ⟨2, 153, 363⟩,
      ⟨126, 154, 363⟩, ⟨2, 154, 362⟩, ⟨126, 155, 362⟩, ⟨2, 155, 361⟩,
      ⟨126, 156, 361⟩, ⟨2, 156, 360⟩, ⟨126, 157, 360⟩, ⟨2, 157, 359⟩,
      ⟨126, 158, 359⟩, ⟨2, 158, 358⟩, ⟨126, 159, 358⟩, ⟨2, 159, 357⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
