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
/-- Exact signed convolution for coefficient 66558 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 757234546157495385368699754806710 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 256, 261⟩, ⟨1, 256, 260⟩, ⟨127, 257, 260⟩, ⟨1, 257, 259⟩,
      ⟨127, 258, 259⟩, ⟨1, 258, 258⟩, ⟨127, 259, 258⟩, ⟨1, 259, 257⟩,
      ⟨127, 260, 257⟩, ⟨1, 260, 256⟩, ⟨127, 261, 256⟩, ⟨1, 261, 255⟩,
      ⟨127, 262, 255⟩, ⟨1, 262, 254⟩, ⟨127, 263, 254⟩, ⟨1, 263, 253⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 746683156925348912705016507233283 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 264, 253⟩, ⟨1, 264, 252⟩, ⟨127, 265, 252⟩, ⟨1, 265, 251⟩,
      ⟨127, 266, 251⟩, ⟨1, 266, 250⟩, ⟨127, 267, 250⟩, ⟨1, 267, 249⟩,
      ⟨127, 268, 249⟩, ⟨1, 268, 248⟩, ⟨127, 269, 248⟩, ⟨1, 269, 247⟩,
      ⟨127, 270, 247⟩, ⟨1, 270, 246⟩, ⟨127, 271, 246⟩, ⟨1, 271, 245⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 719560894106562184619700321699097 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 272, 245⟩, ⟨1, 272, 244⟩, ⟨127, 273, 244⟩, ⟨1, 273, 243⟩,
      ⟨127, 274, 243⟩, ⟨1, 274, 242⟩, ⟨127, 275, 242⟩, ⟨1, 275, 241⟩,
      ⟨127, 276, 241⟩, ⟨1, 276, 240⟩, ⟨127, 277, 240⟩, ⟨1, 277, 239⟩,
      ⟨127, 278, 239⟩, ⟨1, 278, 238⟩, ⟨127, 279, 238⟩, ⟨1, 279, 237⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 676723888385911803844708269825214 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 280, 237⟩, ⟨1, 280, 236⟩, ⟨127, 281, 236⟩, ⟨1, 281, 235⟩,
      ⟨127, 282, 235⟩, ⟨1, 282, 234⟩, ⟨127, 283, 234⟩, ⟨1, 283, 233⟩,
      ⟨127, 284, 233⟩, ⟨1, 284, 232⟩, ⟨127, 285, 232⟩, ⟨1, 285, 231⟩,
      ⟨127, 286, 231⟩, ⟨1, 286, 230⟩, ⟨127, 287, 230⟩, ⟨1, 287, 229⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
