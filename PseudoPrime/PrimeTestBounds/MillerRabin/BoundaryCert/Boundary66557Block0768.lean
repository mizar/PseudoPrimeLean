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
/-- Exact signed convolution for coefficient 66557 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1427094244772061435978870905493 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 384, 133⟩, ⟨2, 384, 132⟩, ⟨126, 385, 132⟩, ⟨2, 385, 131⟩,
      ⟨126, 386, 131⟩, ⟨2, 386, 130⟩, ⟨126, 387, 130⟩, ⟨2, 387, 129⟩,
      ⟨126, 388, 129⟩, ⟨2, 388, 128⟩, ⟨126, 389, 128⟩, ⟨2, 389, 127⟩,
      ⟨126, 390, 127⟩, ⟨2, 390, 126⟩, ⟨126, 391, 126⟩, ⟨2, 391, 125⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66557 - (50304 + i) + 1)) = 1294248332508937760816280523133 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 392, 125⟩, ⟨2, 392, 124⟩, ⟨126, 393, 124⟩, ⟨2, 393, 123⟩,
      ⟨126, 394, 123⟩, ⟨2, 394, 122⟩, ⟨126, 395, 122⟩, ⟨2, 395, 121⟩,
      ⟨126, 396, 121⟩, ⟨2, 396, 120⟩, ⟨126, 397, 120⟩, ⟨2, 397, 119⟩,
      ⟨126, 398, 119⟩, ⟨2, 398, 118⟩, ⟨126, 399, 118⟩, ⟨2, 399, 117⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 149825202338966057342721086002 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 400, 117⟩, ⟨2, 400, 116⟩, ⟨126, 401, 116⟩, ⟨2, 401, 115⟩,
      ⟨126, 402, 115⟩, ⟨2, 402, 114⟩, ⟨126, 403, 114⟩, ⟨2, 403, 113⟩,
      ⟨126, 404, 113⟩, ⟨2, 404, 112⟩, ⟨126, 405, 112⟩, ⟨2, 405, 111⟩,
      ⟨126, 406, 111⟩, ⟨2, 406, 110⟩, ⟨126, 407, 110⟩, ⟨2, 407, 109⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -30939729870352221253617903850 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 408, 109⟩, ⟨2, 408, 108⟩, ⟨126, 409, 108⟩, ⟨2, 409, 107⟩,
      ⟨126, 410, 107⟩, ⟨2, 410, 106⟩, ⟨126, 411, 106⟩, ⟨2, 411, 105⟩,
      ⟨126, 412, 105⟩, ⟨2, 412, 104⟩, ⟨126, 413, 104⟩, ⟨2, 413, 103⟩,
      ⟨126, 414, 103⟩, ⟨2, 414, 102⟩, ⟨126, 415, 102⟩, ⟨2, 415, 101⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
