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
/-- Exact signed convolution for coefficient 66557 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 13009192993428975948304171010925 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 160, 357⟩, ⟨2, 160, 356⟩, ⟨126, 161, 356⟩, ⟨2, 161, 355⟩,
      ⟨126, 162, 355⟩, ⟨2, 162, 354⟩, ⟨126, 163, 354⟩, ⟨2, 163, 353⟩,
      ⟨126, 164, 353⟩, ⟨2, 164, 352⟩, ⟨126, 165, 352⟩, ⟨2, 165, 351⟩,
      ⟨126, 166, 351⟩, ⟨2, 166, 350⟩, ⟨126, 167, 350⟩, ⟨2, 167, 349⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 57288992035374100306027833956650 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 168, 349⟩, ⟨2, 168, 348⟩, ⟨126, 169, 348⟩, ⟨2, 169, 347⟩,
      ⟨126, 170, 347⟩, ⟨2, 170, 346⟩, ⟨126, 171, 346⟩, ⟨2, 171, 345⟩,
      ⟨126, 172, 345⟩, ⟨2, 172, 344⟩, ⟨126, 173, 344⟩, ⟨2, 173, 343⟩,
      ⟨126, 174, 343⟩, ⟨2, 174, 342⟩, ⟨126, 175, 342⟩, ⟨2, 175, 341⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 126586976546458964234887181833628 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 176, 341⟩, ⟨2, 176, 340⟩, ⟨126, 177, 340⟩, ⟨2, 177, 339⟩,
      ⟨126, 178, 339⟩, ⟨2, 178, 338⟩, ⟨126, 179, 338⟩, ⟨2, 179, 337⟩,
      ⟨126, 180, 337⟩, ⟨2, 180, 336⟩, ⟨126, 181, 336⟩, ⟨2, 181, 335⟩,
      ⟨126, 182, 335⟩, ⟨2, 182, 334⟩, ⟨126, 183, 334⟩, ⟨2, 183, 333⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 23680 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_368 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (23680 + i + 1) *
      refinedSplineSample (66557 - (23680 + i) + 1)) = 214948082745166844079789183652279 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 184, 333⟩, ⟨2, 184, 332⟩, ⟨126, 185, 332⟩, ⟨2, 185, 331⟩,
      ⟨126, 186, 331⟩, ⟨2, 186, 330⟩, ⟨126, 187, 330⟩, ⟨2, 187, 329⟩,
      ⟨126, 188, 329⟩, ⟨2, 188, 328⟩, ⟨126, 189, 328⟩, ⟨2, 189, 327⟩,
      ⟨126, 190, 327⟩, ⟨2, 190, 326⟩, ⟨126, 191, 326⟩, ⟨2, 191, 325⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
