/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquare425

/-! # The square-factor prefix at coefficient 0.17 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rejecting prime at most 89 suffices at coefficient 0.17 from
logarithm 24.5 through 27.4, using the fixed square-divisor cutoff. -/
private theorem square_bound_245_to_274 : BoundOn SquareFactor (17 / 100) (49 / 2) (137 / 5) := by
  apply
    BoundOn.of_fixed (B := 89) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hs _ hL
  obtain ⟨p, hp, hd⟩ := hs
  exact
    square_witness_89_to_425 hn ho hp hd
      (hL.trans (by norm_num only [Rat.cast_div, Rat.cast_ofNat]))

/-- Join the square-factor prefix at coefficient 0.16 to the cell at
coefficient 0.17, covering the closed logarithmic interval [8, 27.4]. -/
public theorem square_bound_eight_to_274 : BoundOn SquareFactor (17 / 100) 8 (137 / 5) := by
  exact (square_bound_eight_to_245.weaken (by norm_num only)).join square_bound_245_to_274 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
