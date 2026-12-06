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
/-- Exact signed convolution for coefficient 66556 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 13009794930654543077811548974965 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 160, 357⟩, ⟨3, 160, 356⟩, ⟨125, 161, 356⟩, ⟨3, 161, 355⟩,
      ⟨125, 162, 355⟩, ⟨3, 162, 354⟩, ⟨125, 163, 354⟩, ⟨3, 163, 353⟩,
      ⟨125, 164, 353⟩, ⟨3, 164, 352⟩, ⟨125, 165, 352⟩, ⟨3, 165, 351⟩,
      ⟨125, 166, 351⟩, ⟨3, 166, 350⟩, ⟨125, 167, 350⟩, ⟨3, 167, 349⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 57291355807282930627156171485021 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 168, 349⟩, ⟨3, 168, 348⟩, ⟨125, 169, 348⟩, ⟨3, 169, 347⟩,
      ⟨125, 170, 347⟩, ⟨3, 170, 346⟩, ⟨125, 171, 346⟩, ⟨3, 171, 345⟩,
      ⟨125, 172, 345⟩, ⟨3, 172, 344⟩, ⟨125, 173, 344⟩, ⟨3, 173, 343⟩,
      ⟨125, 174, 343⟩, ⟨3, 174, 342⟩, ⟨125, 175, 342⟩, ⟨3, 175, 341⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 126591280138485477009773330573112 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 176, 341⟩, ⟨3, 176, 340⟩, ⟨125, 177, 340⟩, ⟨3, 177, 339⟩,
      ⟨125, 178, 339⟩, ⟨3, 178, 338⟩, ⟨125, 179, 338⟩, ⟨3, 179, 337⟩,
      ⟨125, 180, 337⟩, ⟨3, 180, 336⟩, ⟨125, 181, 336⟩, ⟨3, 181, 335⟩,
      ⟨125, 182, 335⟩, ⟨3, 182, 334⟩, ⟨125, 183, 334⟩, ⟨3, 183, 333⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66556 - (23680 + i) + 1)) = 214953560918553289822648042460470 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 184, 333⟩, ⟨3, 184, 332⟩, ⟨125, 185, 332⟩, ⟨3, 185, 331⟩,
      ⟨125, 186, 331⟩, ⟨3, 186, 330⟩, ⟨125, 187, 330⟩, ⟨3, 187, 329⟩,
      ⟨125, 188, 329⟩, ⟨3, 188, 328⟩, ⟨125, 189, 328⟩, ⟨3, 189, 327⟩,
      ⟨125, 190, 327⟩, ⟨3, 190, 326⟩, ⟨125, 191, 326⟩, ⟨3, 191, 325⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
