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
/-- Exact signed convolution for coefficient 66556 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -168228131609035962534039187 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 480, 37⟩, ⟨3, 480, 36⟩, ⟨125, 481, 36⟩, ⟨3, 481, 35⟩,
      ⟨125, 482, 35⟩, ⟨3, 482, 34⟩, ⟨125, 483, 34⟩, ⟨3, 483, 33⟩,
      ⟨125, 484, 33⟩, ⟨3, 484, 32⟩, ⟨125, 485, 32⟩, ⟨3, 485, 31⟩,
      ⟨125, 486, 31⟩, ⟨3, 486, 30⟩, ⟨125, 487, 30⟩, ⟨3, 487, 29⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -163455037752398954390582879 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 488, 29⟩, ⟨3, 488, 28⟩, ⟨125, 489, 28⟩, ⟨3, 489, 27⟩,
      ⟨125, 490, 27⟩, ⟨3, 490, 26⟩, ⟨125, 491, 26⟩, ⟨3, 491, 25⟩,
      ⟨125, 492, 25⟩, ⟨3, 492, 24⟩, ⟨125, 493, 24⟩, ⟨3, 493, 23⟩,
      ⟨125, 494, 23⟩, ⟨3, 494, 22⟩, ⟨125, 495, 22⟩, ⟨3, 495, 21⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 310019352661753603195739517 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 496, 21⟩, ⟨3, 496, 20⟩, ⟨125, 497, 20⟩, ⟨3, 497, 19⟩,
      ⟨125, 498, 19⟩, ⟨3, 498, 18⟩, ⟨125, 499, 18⟩, ⟨3, 499, 17⟩,
      ⟨125, 500, 17⟩, ⟨3, 500, 16⟩, ⟨125, 501, 16⟩, ⟨3, 501, 15⟩,
      ⟨125, 502, 15⟩, ⟨3, 502, 14⟩, ⟨125, 503, 14⟩, ⟨3, 503, 13⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -397671964884358399275903115 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 504, 13⟩, ⟨3, 504, 12⟩, ⟨125, 505, 12⟩, ⟨3, 505, 11⟩,
      ⟨125, 506, 11⟩, ⟨3, 506, 10⟩, ⟨125, 507, 10⟩, ⟨3, 507, 9⟩,
      ⟨125, 508, 9⟩, ⟨3, 508, 8⟩, ⟨125, 509, 8⟩, ⟨3, 509, 7⟩,
      ⟨125, 510, 7⟩, ⟨3, 510, 6⟩, ⟨125, 511, 6⟩, ⟨3, 511, 5⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
