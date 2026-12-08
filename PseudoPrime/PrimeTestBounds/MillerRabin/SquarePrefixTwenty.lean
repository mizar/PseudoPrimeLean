/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareFourth

/-! # Square-factor witnesses through logarithm twenty -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The fixed witness bound 23 gives coefficient four twenty-fifths from
logarithm 11.99 through twenty for the square-factor class. -/
theorem square_bound_1199_to_twenty : BoundOn SquareFactor (4 / 25) (1199 / 100) 20 := by
  apply
    BoundOn.of_fixed (B := 23) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hs _ hL
  obtain ⟨p, hp, hd⟩ := hs
  exact square_witness_23_to_twenty hn ho hp hd (by simpa only [Rat.cast_ofNat] using hL)

/-- The square-factor class has a prime witness at coefficient four
twenty-fifths for the entire closed logarithmic interval from eight to twenty.
The first two cells overlap between 11.99 and twelve. -/
theorem square_bound_eight_to_twenty : BoundOn SquareFactor (4 / 25) 8 20 := by
  exact square_bound_eight_to_twelve.join square_bound_1199_to_twenty (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
