/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53

/-! # Moving comparisons on row 59 from knot 1543 through 1544 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1543 : ArcPoint 1543 (43394409 / 10000) (224172289779 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1544 : ArcPoint 1544 (43610399 / 10000) (225295958057 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1543 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((43394409 / 10000 : ℚ) : ℝ) ((43610399 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_59_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_59_prefix le_rfl)) point1543 point1544 332 555 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 59 give the continuous
comparison from 4339.4409 through 4361.0399. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1543_through_1544 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4339.4409 4361.0399 := by
  have h := cell1543 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
