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
/-- Exact signed convolution for coefficient 66556 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 619756685534548793687303465648105 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 288, 229⟩, ⟨3, 288, 228⟩, ⟨125, 289, 228⟩, ⟨3, 289, 227⟩,
      ⟨125, 290, 227⟩, ⟨3, 290, 226⟩, ⟨125, 291, 226⟩, ⟨3, 291, 225⟩,
      ⟨125, 292, 225⟩, ⟨3, 292, 224⟩, ⟨125, 293, 224⟩, ⟨3, 293, 223⟩,
      ⟨125, 294, 223⟩, ⟨3, 294, 222⟩, ⟨125, 295, 222⟩, ⟨3, 295, 221⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 551006527219029779533871000659270 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 296, 221⟩, ⟨3, 296, 220⟩, ⟨125, 297, 220⟩, ⟨3, 297, 219⟩,
      ⟨125, 298, 219⟩, ⟨3, 298, 218⟩, ⟨125, 299, 218⟩, ⟨3, 299, 217⟩,
      ⟨125, 300, 217⟩, ⟨3, 300, 216⟩, ⟨125, 301, 216⟩, ⟨3, 301, 215⟩,
      ⟨125, 302, 215⟩, ⟨3, 302, 214⟩, ⟨125, 303, 214⟩, ⟨3, 303, 213⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 471717249132161835646304544902322 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 304, 213⟩, ⟨3, 304, 212⟩, ⟨125, 305, 212⟩, ⟨3, 305, 211⟩,
      ⟨125, 306, 211⟩, ⟨3, 306, 210⟩, ⟨125, 307, 210⟩, ⟨3, 307, 209⟩,
      ⟨125, 308, 209⟩, ⟨3, 308, 208⟩, ⟨125, 309, 208⟩, ⟨3, 309, 207⟩,
      ⟨125, 310, 207⟩, ⟨3, 310, 206⟩, ⟨125, 311, 206⟩, ⟨3, 311, 205⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 382817497933406552462580161396171 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 312, 205⟩, ⟨3, 312, 204⟩, ⟨125, 313, 204⟩, ⟨3, 313, 203⟩,
      ⟨125, 314, 203⟩, ⟨3, 314, 202⟩, ⟨125, 315, 202⟩, ⟨3, 315, 201⟩,
      ⟨125, 316, 201⟩, ⟨3, 316, 200⟩, ⟨125, 317, 200⟩, ⟨3, 317, 199⟩,
      ⟨125, 318, 199⟩, ⟨3, 318, 198⟩, ⟨125, 319, 198⟩, ⟨3, 319, 197⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
