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
/-- Exact signed convolution for coefficient 66558 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 13008591025822998687888215983833 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 160, 357⟩, ⟨1, 160, 356⟩, ⟨127, 161, 356⟩, ⟨1, 161, 355⟩,
      ⟨127, 162, 355⟩, ⟨1, 162, 354⟩, ⟨127, 163, 354⟩, ⟨1, 163, 353⟩,
      ⟨127, 164, 353⟩, ⟨1, 164, 352⟩, ⟨127, 165, 352⟩, ⟨1, 165, 351⟩,
      ⟨127, 166, 351⟩, ⟨1, 166, 350⟩, ⟨127, 167, 350⟩, ⟨1, 167, 349⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66558 - (21632 + i) + 1)) = 57286627990839612670610365025182 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 168, 349⟩, ⟨1, 168, 348⟩, ⟨127, 169, 348⟩, ⟨1, 169, 347⟩,
      ⟨127, 170, 347⟩, ⟨1, 170, 346⟩, ⟨127, 171, 346⟩, ⟨1, 171, 345⟩,
      ⟨127, 172, 345⟩, ⟨1, 172, 344⟩, ⟨127, 173, 344⟩, ⟨1, 173, 343⟩,
      ⟨127, 174, 343⟩, ⟨1, 174, 342⟩, ⟨127, 175, 342⟩, ⟨1, 175, 341⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 126582672085664401611146592366060 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 176, 341⟩, ⟨1, 176, 340⟩, ⟨127, 177, 340⟩, ⟨1, 177, 339⟩,
      ⟨127, 178, 339⟩, ⟨1, 178, 338⟩, ⟨127, 179, 338⟩, ⟨1, 179, 337⟩,
      ⟨127, 180, 337⟩, ⟨1, 180, 336⟩, ⟨127, 181, 336⟩, ⟨1, 181, 335⟩,
      ⟨127, 182, 335⟩, ⟨1, 182, 334⟩, ⟨127, 183, 334⟩, ⟨1, 183, 333⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66558 - (23680 + i) + 1)) = 214942602838222153961325969760861 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 184, 333⟩, ⟨1, 184, 332⟩, ⟨127, 185, 332⟩, ⟨1, 185, 331⟩,
      ⟨127, 186, 331⟩, ⟨1, 186, 330⟩, ⟨127, 187, 330⟩, ⟨1, 187, 329⟩,
      ⟨127, 188, 329⟩, ⟨1, 188, 328⟩, ⟨127, 189, 328⟩, ⟨1, 189, 327⟩,
      ⟨127, 190, 327⟩, ⟨1, 190, 326⟩, ⟨127, 191, 326⟩, ⟨1, 191, 325⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
