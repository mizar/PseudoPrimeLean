/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquare425
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquare63

/-! # Square-factor bounds through log 55 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The fixed cutoff 89 covers square divisors from log 34.6 through 42.5. -/
private theorem square_346_to_425 : BoundOn SquareFactor (21 / 100) (173 / 5) (85 / 2) := by
  apply
    BoundOn.of_fixed (B := 89) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hs _ hL
  obtain ⟨p, hp, hd⟩ := hs
  exact square_witness_89_to_425 hn ho hp hd (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hL)

/-- The fixed cutoff 373 covers square divisors from log 42.5 through 55. -/
private theorem square_425_to_55 : BoundOn SquareFactor (21 / 100) (85 / 2) 55 := by
  apply
    BoundOn.of_fixed (B := 373) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hs _ hL
  obtain ⟨p, hp, hd⟩ := hs
  exact square_witness_373_to_63 hn ho hp hd (hL.trans (by norm_num only [Rat.cast_ofNat]))

/-- Odd composites with a square factor admit coefficient 0.21 on [8, 55].
The prefix uses cutoffs 89 and 373 above log 34.6. -/
public theorem square_bound_eight_to_55 : BoundOn SquareFactor (21 / 100) 8 55 := by
  exact
    ((square_bound_eight_to_346.weaken (by norm_num only)).join square_346_to_425 le_rfl).join
      square_425_to_55 le_rfl

/-- Restrict the square-factor prefix to the endpoint used by the other
classes at coefficient 0.21. -/
public theorem square_bound_eight_to_466 : BoundOn SquareFactor (21 / 100) 8 (233 / 5) := by
  exact square_bound_eight_to_55.restrict le_rfl (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
