/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefixTwenty
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFactorBound25

/-! # Square-factor coverage at coefficient 0.16 through logarithm 24.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For the square-factor class on [20, 24.5], the fixed rejecting prime
cutoff 43 is at most four twenty-fifths times the squared logarithm. -/
public theorem square_bound_twenty_to_245 : BoundOn SquareFactor (4 / 25) 20 (49 / 2) := by
  apply
    BoundOn.of_fixed (B := 43) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hs _ hL
  obtain ⟨p, hp, hd⟩ := hs
  exact
    square_witness_43_to_25 hn ho hp hd (hL.trans (by norm_num only [Rat.cast_div, Rat.cast_ofNat]))

/-- Join the low square-factor cells and the fixed cutoff 43 to cover the
coefficient 0.16 throughout the closed logarithmic interval [8, 24.5]. -/
public theorem square_bound_eight_to_245 : BoundOn SquareFactor (4 / 25) 8 (49 / 2) := by
  exact square_bound_eight_to_twenty.join square_bound_twenty_to_245 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
