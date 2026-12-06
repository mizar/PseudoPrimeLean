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
/-- Exact signed convolution for coefficient 66558 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1425532730532271403868664394422 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 384, 133⟩, ⟨1, 384, 132⟩, ⟨127, 385, 132⟩, ⟨1, 385, 131⟩,
      ⟨127, 386, 131⟩, ⟨1, 386, 130⟩, ⟨127, 387, 130⟩, ⟨1, 387, 129⟩,
      ⟨127, 388, 129⟩, ⟨1, 388, 128⟩, ⟨127, 389, 128⟩, ⟨1, 389, 127⟩,
      ⟨127, 390, 127⟩, ⟨1, 390, 126⟩, ⟨127, 391, 126⟩, ⟨1, 391, 125⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1295370440311983066739239500319 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 392, 125⟩, ⟨1, 392, 124⟩, ⟨127, 393, 124⟩, ⟨1, 393, 123⟩,
      ⟨127, 394, 123⟩, ⟨1, 394, 122⟩, ⟨127, 395, 122⟩, ⟨1, 395, 121⟩,
      ⟨127, 396, 121⟩, ⟨1, 396, 120⟩, ⟨127, 397, 120⟩, ⟨1, 397, 119⟩,
      ⟨127, 398, 119⟩, ⟨1, 398, 118⟩, ⟨127, 399, 118⟩, ⟨1, 399, 117⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66558 - (51328 + i) + 1)) = 150513360758229748201596761859 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 400, 117⟩, ⟨1, 400, 116⟩, ⟨127, 401, 116⟩, ⟨1, 401, 115⟩,
      ⟨127, 402, 115⟩, ⟨1, 402, 114⟩, ⟨127, 403, 114⟩, ⟨1, 403, 113⟩,
      ⟨127, 404, 113⟩, ⟨1, 404, 112⟩, ⟨127, 405, 112⟩, ⟨1, 405, 111⟩,
      ⟨127, 406, 111⟩, ⟨1, 406, 110⟩, ⟨127, 407, 110⟩, ⟨1, 407, 109⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -31100031670399200321175447587 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 408, 109⟩, ⟨1, 408, 108⟩, ⟨127, 409, 108⟩, ⟨1, 409, 107⟩,
      ⟨127, 410, 107⟩, ⟨1, 410, 106⟩, ⟨127, 411, 106⟩, ⟨1, 411, 105⟩,
      ⟨127, 412, 105⟩, ⟨1, 412, 104⟩, ⟨127, 413, 104⟩, ⟨1, 413, 103⟩,
      ⟨127, 414, 103⟩, ⟨1, 414, 102⟩, ⟨127, 415, 102⟩, ⟨1, 415, 101⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
