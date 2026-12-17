/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix60
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow60

/-! # Moving comparisons on row 60 from knot 1544 through 1545 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1544 : ArcPoint 1544 (43610399 / 10000) (225295958057 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1545 : ArcPoint 1545 (4382747 / 1000) (226425258747 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1544 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((43610399 / 10000 : ℚ) : ℝ) ((4382747 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_60_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_60_prefix le_rfl)) point1544 point1545 333 554 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 60 give the continuous
comparison from 4361.0399 through 4382.747. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1544_through_1545 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4361.0399 4382.747 := by
  have h := cell1544 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
