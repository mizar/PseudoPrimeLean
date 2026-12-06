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
/-- Exact signed convolution for coefficient 66558 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -164239260003181653930944886 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 480, 37⟩, ⟨1, 480, 36⟩, ⟨127, 481, 36⟩, ⟨1, 481, 35⟩,
      ⟨127, 482, 35⟩, ⟨1, 482, 34⟩, ⟨127, 483, 34⟩, ⟨1, 483, 33⟩,
      ⟨127, 484, 33⟩, ⟨1, 484, 32⟩, ⟨127, 485, 32⟩, ⟨1, 485, 31⟩,
      ⟨127, 486, 31⟩, ⟨1, 486, 30⟩, ⟨127, 487, 30⟩, ⟨1, 487, 29⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -165947986278228688359513322 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 488, 29⟩, ⟨1, 488, 28⟩, ⟨127, 489, 28⟩, ⟨1, 489, 27⟩,
      ⟨127, 490, 27⟩, ⟨1, 490, 26⟩, ⟨127, 491, 26⟩, ⟨1, 491, 25⟩,
      ⟨127, 492, 25⟩, ⟨1, 492, 24⟩, ⟨127, 493, 24⟩, ⟨1, 493, 23⟩,
      ⟨127, 494, 23⟩, ⟨1, 494, 22⟩, ⟨127, 495, 22⟩, ⟨1, 495, 21⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311212352596204953801090256 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 496, 21⟩, ⟨1, 496, 20⟩, ⟨127, 497, 20⟩, ⟨1, 497, 19⟩,
      ⟨127, 498, 19⟩, ⟨1, 498, 18⟩, ⟨127, 499, 18⟩, ⟨1, 499, 17⟩,
      ⟨127, 500, 17⟩, ⟨1, 500, 16⟩, ⟨127, 501, 16⟩, ⟨1, 501, 15⟩,
      ⟨127, 502, 15⟩, ⟨1, 502, 14⟩, ⟨127, 503, 14⟩, ⟨1, 503, 13⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -398602639281845031581610897 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 504, 13⟩, ⟨1, 504, 12⟩, ⟨127, 505, 12⟩, ⟨1, 505, 11⟩,
      ⟨127, 506, 11⟩, ⟨1, 506, 10⟩, ⟨127, 507, 10⟩, ⟨1, 507, 9⟩,
      ⟨127, 508, 9⟩, ⟨1, 508, 8⟩, ⟨127, 509, 8⟩, ⟨1, 509, 7⟩,
      ⟨127, 510, 7⟩, ⟨1, 510, 6⟩, ⟨127, 511, 6⟩, ⟨1, 511, 5⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
