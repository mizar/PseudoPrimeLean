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
/-- Exact signed convolution for coefficient 66557 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = 477761877482098673491102878 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 448, 69⟩, ⟨2, 448, 68⟩, ⟨126, 449, 68⟩, ⟨2, 449, 67⟩,
      ⟨126, 450, 67⟩, ⟨2, 450, 66⟩, ⟨126, 451, 66⟩, ⟨2, 451, 65⟩,
      ⟨126, 452, 65⟩, ⟨2, 452, 64⟩, ⟨126, 453, 64⟩, ⟨2, 453, 63⟩,
      ⟨126, 454, 63⟩, ⟨2, 454, 62⟩, ⟨126, 455, 62⟩, ⟨2, 455, 61⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3134498995720429033787351848 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 456, 61⟩, ⟨2, 456, 60⟩, ⟨126, 457, 60⟩, ⟨2, 457, 59⟩,
      ⟨126, 458, 59⟩, ⟨2, 458, 58⟩, ⟨126, 459, 58⟩, ⟨2, 459, 57⟩,
      ⟨126, 460, 57⟩, ⟨2, 460, 56⟩, ⟨126, 461, 56⟩, ⟨2, 461, 55⟩,
      ⟨126, 462, 55⟩, ⟨2, 462, 54⟩, ⟨126, 463, 54⟩, ⟨2, 463, 53⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66557 - (59520 + i) + 1)) = -731624266791663274078062346 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 464, 53⟩, ⟨2, 464, 52⟩, ⟨126, 465, 52⟩, ⟨2, 465, 51⟩,
      ⟨126, 466, 51⟩, ⟨2, 466, 50⟩, ⟨126, 467, 50⟩, ⟨2, 467, 49⟩,
      ⟨126, 468, 49⟩, ⟨2, 468, 48⟩, ⟨126, 469, 48⟩, ⟨2, 469, 47⟩,
      ⟨126, 470, 47⟩, ⟨2, 470, 46⟩, ⟨126, 471, 46⟩, ⟨2, 471, 45⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 971313109409796473010656480 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 472, 45⟩, ⟨2, 472, 44⟩, ⟨126, 473, 44⟩, ⟨2, 473, 43⟩,
      ⟨126, 474, 43⟩, ⟨2, 474, 42⟩, ⟨126, 475, 42⟩, ⟨2, 475, 41⟩,
      ⟨126, 476, 41⟩, ⟨2, 476, 40⟩, ⟨126, 477, 40⟩, ⟨2, 477, 39⟩,
      ⟨126, 478, 39⟩, ⟨2, 478, 38⟩, ⟨126, 479, 38⟩, ⟨2, 479, 37⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
