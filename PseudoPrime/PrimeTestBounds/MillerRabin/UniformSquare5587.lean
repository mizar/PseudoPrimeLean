/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFinalCell1
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFinalCell2
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFinalCell3
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFinalCell4

/-! # Uniform Korselt coverage through log 558.7 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified square recovery cells give a uniform rejection at coefficient
`2499 / 10000` from log 556.1 through log 558.7 under GRH. -/
public theorem uniform_square_5587 :
    BoundOn UniformKorseltTriple (2499 / 10000) (5561 / 10) (5587 / 10) := by
  have joined_2 : UniformRadiusBound (50000000 / 24994999) (2779 / 10) 279 :=
    UniformRadiusBound.join square_final_2499_cell1 square_final_2499_cell2 le_rfl
  have joined_3 : UniformRadiusBound (50000000 / 24994999) (2779 / 10) (1396 / 5) :=
    UniformRadiusBound.join joined_2 square_final_2499_cell3 le_rfl
  have joined_4 : UniformRadiusBound (50000000 / 24994999) (2779 / 10) (2793 / 10) :=
    UniformRadiusBound.join joined_3 square_final_2499_cell4 le_rfl
  have h :=
    joined_4.to_bound (c := (624749975010001 / 2500000000000000)) (a := 5561 / 10) (b :=
      (5587 / 10)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact h.weaken (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
