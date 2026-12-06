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
/-- Exact signed convolution for coefficient 66558 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 619897700291091610289623805712577 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 288, 229⟩, ⟨1, 288, 228⟩, ⟨127, 289, 228⟩, ⟨1, 289, 227⟩,
      ⟨127, 290, 227⟩, ⟨1, 290, 226⟩, ⟨127, 291, 226⟩, ⟨1, 291, 225⟩,
      ⟨127, 292, 225⟩, ⟨1, 292, 224⟩, ⟨127, 293, 224⟩, ⟨1, 293, 223⟩,
      ⟨127, 294, 223⟩, ⟨1, 294, 222⟩, ⟨127, 295, 222⟩, ⟨1, 295, 221⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66558 - (38016 + i) + 1)) = 551158210357496380027594226728762 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 296, 221⟩, ⟨1, 296, 220⟩, ⟨127, 297, 220⟩, ⟨1, 297, 219⟩,
      ⟨127, 298, 219⟩, ⟨1, 298, 218⟩, ⟨127, 299, 218⟩, ⟨1, 299, 217⟩,
      ⟨127, 300, 217⟩, ⟨1, 300, 216⟩, ⟨127, 301, 216⟩, ⟨1, 301, 215⟩,
      ⟨127, 302, 215⟩, ⟨1, 302, 214⟩, ⟨127, 303, 214⟩, ⟨1, 303, 213⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 471880094226112945480485409281323 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 304, 213⟩, ⟨1, 304, 212⟩, ⟨127, 305, 212⟩, ⟨1, 305, 211⟩,
      ⟨127, 306, 211⟩, ⟨1, 306, 210⟩, ⟨127, 307, 210⟩, ⟨1, 307, 209⟩,
      ⟨127, 308, 209⟩, ⟨1, 308, 208⟩, ⟨127, 309, 208⟩, ⟨1, 309, 207⟩,
      ⟨127, 310, 207⟩, ⟨1, 310, 206⟩, ⟨127, 311, 206⟩, ⟨1, 311, 205⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 382991552241856186010351448146094 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 312, 205⟩, ⟨1, 312, 204⟩, ⟨127, 313, 204⟩, ⟨1, 313, 203⟩,
      ⟨127, 314, 203⟩, ⟨1, 314, 202⟩, ⟨127, 315, 202⟩, ⟨1, 315, 201⟩,
      ⟨127, 316, 201⟩, ⟨1, 316, 200⟩, ⟨127, 317, 200⟩, ⟨1, 317, 199⟩,
      ⟨127, 318, 199⟩, ⟨1, 318, 198⟩, ⟨127, 319, 198⟩, ⟨1, 319, 197⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
