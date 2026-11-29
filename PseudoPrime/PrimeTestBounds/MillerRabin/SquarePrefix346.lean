/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix274
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFactorBound35

/-! # Square-factor coverage for the next two adopted coefficients -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The fixed rejecting cutoff 89 gives coefficient 0.18 from 27.4
through 35. Adjoin the preceding square-factor prefix. -/
public theorem square_bound_eight_to_35 : BoundOn SquareFactor (9 / 50) 8 35 := by
  have h : BoundOn SquareFactor (9 / 50) (137 / 5) 35 := by
    apply
      BoundOn.of_fixed (B := 89) (by norm_num only) (by norm_num only)
        (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
    intro n hn ho _ hs _ hL
    obtain ⟨p, hp, hd⟩ := hs
    exact square_witness_89_to_35 hn ho hp hd (by simpa only [Rat.cast_ofNat] using hL)
  exact (square_bound_eight_to_274.weaken (by norm_num only)).join h le_rfl

/-- The square-factor class admits coefficient 0.18 on [8, 30.6]. -/
public theorem square_bound_eight_to_306 : BoundOn SquareFactor (9 / 50) 8 (153 / 5) := by
  exact square_bound_eight_to_35.restrict le_rfl (by norm_num only)

/-- The same square-factor estimates give coefficient 0.20 on [8, 34.6]. -/
public theorem square_bound_eight_to_346 : BoundOn SquareFactor (1 / 5) 8 (173 / 5) := by
  exact (square_bound_eight_to_35.weaken (by norm_num only)).restrict le_rfl (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
