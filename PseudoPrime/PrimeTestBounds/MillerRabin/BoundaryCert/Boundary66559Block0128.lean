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
/-- Exact signed convolution for coefficient 66559 on indices 16512 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_128 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66559 - (16512 + i) + 1)) = -2804770670067388235409102266936 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 128, 389⟩, ⟨128, 129, 388⟩, ⟨128, 130, 387⟩, ⟨128, 131, 386⟩,
      ⟨128, 132, 385⟩, ⟨128, 133, 384⟩, ⟨128, 134, 383⟩, ⟨128, 135, 382⟩,
      ⟨128, 136, 381⟩, ⟨128, 137, 380⟩, ⟨128, 138, 379⟩, ⟨128, 139, 378⟩,
      ⟨128, 140, 377⟩, ⟨128, 141, 376⟩, ⟨128, 142, 375⟩, ⟨128, 143, 374⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 18560 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_144 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66559 - (18560 + i) + 1)) = -16095607009508701025669305990187 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 144, 373⟩, ⟨128, 145, 372⟩, ⟨128, 146, 371⟩, ⟨128, 147, 370⟩,
      ⟨128, 148, 369⟩, ⟨128, 149, 368⟩, ⟨128, 150, 367⟩, ⟨128, 151, 366⟩,
      ⟨128, 152, 365⟩, ⟨128, 153, 364⟩, ⟨128, 154, 363⟩, ⟨128, 155, 362⟩,
      ⟨128, 156, 361⟩, ⟨128, 157, 360⟩, ⟨128, 158, 359⟩, ⟨128, 159, 358⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 20608 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_160 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 70292252701707677286653168026760 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 160, 357⟩, ⟨128, 161, 356⟩, ⟨128, 162, 355⟩, ⟨128, 163, 354⟩,
      ⟨128, 164, 353⟩, ⟨128, 165, 352⟩, ⟨128, 166, 351⟩, ⟨128, 167, 350⟩,
      ⟨128, 168, 349⟩, ⟨128, 169, 348⟩, ⟨128, 170, 347⟩, ⟨128, 171, 346⟩,
      ⟨128, 172, 345⟩, ⟨128, 173, 344⟩, ⟨128, 174, 343⟩, ⟨128, 175, 342⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 22656 through 24703.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_176 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66559 - (22656 + i) + 1)) = 341515487954259016303110019850796 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 176, 341⟩, ⟨128, 177, 340⟩, ⟨128, 178, 339⟩, ⟨128, 179, 338⟩,
      ⟨128, 180, 337⟩, ⟨128, 181, 336⟩, ⟨128, 182, 335⟩, ⟨128, 183, 334⟩,
      ⟨128, 184, 333⟩, ⟨128, 185, 332⟩, ⟨128, 186, 331⟩, ⟨128, 187, 330⟩,
      ⟨128, 188, 329⟩, ⟨128, 189, 328⟩, ⟨128, 190, 327⟩, ⟨128, 191, 326⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
