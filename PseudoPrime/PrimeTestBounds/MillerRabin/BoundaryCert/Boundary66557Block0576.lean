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
/-- Exact signed convolution for coefficient 66557 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 619827195115985169975517630351536 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 288, 229⟩, ⟨2, 288, 228⟩, ⟨126, 289, 228⟩, ⟨2, 289, 227⟩,
      ⟨126, 290, 227⟩, ⟨2, 290, 226⟩, ⟨126, 291, 226⟩, ⟨2, 291, 225⟩,
      ⟨126, 292, 225⟩, ⟨2, 292, 224⟩, ⟨126, 293, 224⟩, ⟨2, 293, 223⟩,
      ⟨126, 294, 223⟩, ⟨2, 294, 222⟩, ⟨126, 295, 222⟩, ⟨2, 295, 221⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 551082371161276216312654450885199 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 296, 221⟩, ⟨2, 296, 220⟩, ⟨126, 297, 220⟩, ⟨2, 297, 219⟩,
      ⟨126, 298, 219⟩, ⟨2, 298, 218⟩, ⟨126, 299, 218⟩, ⟨2, 299, 217⟩,
      ⟨126, 300, 217⟩, ⟨2, 300, 216⟩, ⟨126, 301, 216⟩, ⟨2, 301, 215⟩,
      ⟨126, 302, 215⟩, ⟨2, 302, 214⟩, ⟨126, 303, 214⟩, ⟨2, 303, 213⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 471798674611945925822339522045317 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 304, 213⟩, ⟨2, 304, 212⟩, ⟨126, 305, 212⟩, ⟨2, 305, 211⟩,
      ⟨126, 306, 211⟩, ⟨2, 306, 210⟩, ⟨126, 307, 210⟩, ⟨2, 307, 209⟩,
      ⟨126, 308, 209⟩, ⟨2, 308, 208⟩, ⟨126, 309, 208⟩, ⟨2, 309, 207⟩,
      ⟨126, 310, 207⟩, ⟨2, 310, 206⟩, ⟨126, 311, 206⟩, ⟨2, 311, 205⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 382904527907826270552008123328311 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 312, 205⟩, ⟨2, 312, 204⟩, ⟨126, 313, 204⟩, ⟨2, 313, 203⟩,
      ⟨126, 314, 203⟩, ⟨2, 314, 202⟩, ⟨126, 315, 202⟩, ⟨2, 315, 201⟩,
      ⟨126, 316, 201⟩, ⟨2, 316, 200⟩, ⟨126, 317, 200⟩, ⟨2, 317, 199⟩,
      ⟨126, 318, 199⟩, ⟨2, 318, 198⟩, ⟨126, 319, 198⟩, ⟨2, 319, 197⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
