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
/-- Exact signed convolution for coefficient 66557 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 757193585236387246097098939622363 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 256, 261⟩, ⟨2, 256, 260⟩, ⟨126, 257, 260⟩, ⟨2, 257, 259⟩,
      ⟨126, 258, 259⟩, ⟨2, 258, 258⟩, ⟨126, 259, 258⟩, ⟨2, 259, 257⟩,
      ⟨126, 260, 257⟩, ⟨2, 260, 256⟩, ⟨126, 261, 256⟩, ⟨2, 261, 255⟩,
      ⟨126, 262, 255⟩, ⟨2, 262, 254⟩, ⟨126, 263, 254⟩, ⟨2, 263, 253⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 746634011629083611986793486571435 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 264, 253⟩, ⟨2, 264, 252⟩, ⟨126, 265, 252⟩, ⟨2, 265, 251⟩,
      ⟨126, 266, 251⟩, ⟨2, 266, 250⟩, ⟨126, 267, 250⟩, ⟨2, 267, 249⟩,
      ⟨126, 268, 249⟩, ⟨2, 268, 248⟩, ⟨126, 269, 248⟩, ⟨2, 269, 247⟩,
      ⟨126, 270, 247⟩, ⟨2, 270, 246⟩, ⟨126, 271, 246⟩, ⟨2, 271, 245⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 719503773709807338831195226812601 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 272, 245⟩, ⟨2, 272, 244⟩, ⟨126, 273, 244⟩, ⟨2, 273, 243⟩,
      ⟨126, 274, 243⟩, ⟨2, 274, 242⟩, ⟨126, 275, 242⟩, ⟨2, 275, 241⟩,
      ⟨126, 276, 241⟩, ⟨2, 276, 240⟩, ⟨126, 277, 240⟩, ⟨2, 277, 239⟩,
      ⟨126, 278, 239⟩, ⟨2, 278, 238⟩, ⟨126, 279, 238⟩, ⟨2, 279, 237⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 676659468920414122185723280676475 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 280, 237⟩, ⟨2, 280, 236⟩, ⟨126, 281, 236⟩, ⟨2, 281, 235⟩,
      ⟨126, 282, 235⟩, ⟨2, 282, 234⟩, ⟨126, 283, 234⟩, ⟨2, 283, 233⟩,
      ⟨126, 284, 233⟩, ⟨2, 284, 232⟩, ⟨126, 285, 232⟩, ⟨2, 285, 231⟩,
      ⟨126, 286, 231⟩, ⟨2, 286, 230⟩, ⟨126, 287, 230⟩, ⟨2, 287, 229⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
