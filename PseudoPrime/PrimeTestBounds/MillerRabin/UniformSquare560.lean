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
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFinalCell5
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFinalCell6

/-! # Uniform Korselt coverage through log 560 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified square recovery cells give a uniform rejection at coefficient
`4999 / 20000` from log 556.1 through log 560 under GRH. -/
public theorem uniform_square_560 :
    BoundOn UniformKorseltTriple (4999 / 20000) (5561 / 10) 560 := by
  have joined_2 : UniformRadiusBound (100000000 / 49994999) (2779 / 10) 279 :=
    UniformRadiusBound.join square_final_24995_cell1 square_final_24995_cell2 le_rfl
  have joined_3 : UniformRadiusBound (100000000 / 49994999) (2779 / 10) (1396 / 5) :=
    UniformRadiusBound.join joined_2 square_final_24995_cell3 le_rfl
  have joined_4 : UniformRadiusBound (100000000 / 49994999) (2779 / 10) (2793 / 10) :=
    UniformRadiusBound.join joined_3 square_final_24995_cell4 le_rfl
  have joined_5 : UniformRadiusBound (100000000 / 49994999) (2779 / 10) (2797 / 10) :=
    UniformRadiusBound.join joined_4 square_final_24995_cell5 le_rfl
  have joined_6 : UniformRadiusBound (100000000 / 49994999) (2779 / 10) 280 :=
    UniformRadiusBound.join joined_5 square_final_24995_cell6 le_rfl
  have h :=
    joined_6.to_bound (c := (2499499925010001 / 10000000000000000)) (a := 5561 / 10) (b := 560)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact h.weaken (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
