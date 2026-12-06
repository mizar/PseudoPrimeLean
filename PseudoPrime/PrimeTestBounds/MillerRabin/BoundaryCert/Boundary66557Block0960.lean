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
/-- Exact signed convolution for coefficient 66557 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -166234925473087786890052538 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 480, 37⟩, ⟨2, 480, 36⟩, ⟨126, 481, 36⟩, ⟨2, 481, 35⟩,
      ⟨126, 482, 35⟩, ⟨2, 482, 34⟩, ⟨126, 483, 34⟩, ⟨2, 483, 33⟩,
      ⟨126, 484, 33⟩, ⟨2, 484, 32⟩, ⟨126, 485, 32⟩, ⟨2, 485, 31⟩,
      ⟨126, 486, 31⟩, ⟨2, 486, 30⟩, ⟨126, 487, 30⟩, ⟨2, 487, 29⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -164701702852938013840502447 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 488, 29⟩, ⟨2, 488, 28⟩, ⟨126, 489, 28⟩, ⟨2, 489, 27⟩,
      ⟨126, 490, 27⟩, ⟨2, 490, 26⟩, ⟨126, 491, 26⟩, ⟨2, 491, 25⟩,
      ⟨126, 492, 25⟩, ⟨2, 492, 24⟩, ⟨126, 493, 24⟩, ⟨2, 493, 23⟩,
      ⟨126, 494, 23⟩, ⟨2, 494, 22⟩, ⟨126, 495, 22⟩, ⟨2, 495, 21⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 310616970036548632885092412 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 496, 21⟩, ⟨2, 496, 20⟩, ⟨126, 497, 20⟩, ⟨2, 497, 19⟩,
      ⟨126, 498, 19⟩, ⟨2, 498, 18⟩, ⟨126, 499, 18⟩, ⟨2, 499, 17⟩,
      ⟨126, 500, 17⟩, ⟨2, 500, 16⟩, ⟨126, 501, 16⟩, ⟨2, 501, 15⟩,
      ⟨126, 502, 15⟩, ⟨2, 502, 14⟩, ⟨126, 503, 14⟩, ⟨2, 503, 13⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66557 - (64640 + i) + 1)) = -398139494994682607328284753 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 504, 13⟩, ⟨2, 504, 12⟩, ⟨126, 505, 12⟩, ⟨2, 505, 11⟩,
      ⟨126, 506, 11⟩, ⟨2, 506, 10⟩, ⟨126, 507, 10⟩, ⟨2, 507, 9⟩,
      ⟨126, 508, 9⟩, ⟨2, 508, 8⟩, ⟨126, 509, 8⟩, ⟨2, 509, 7⟩,
      ⟨126, 510, 7⟩, ⟨2, 510, 6⟩, ⟨126, 511, 6⟩, ⟨2, 511, 5⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
