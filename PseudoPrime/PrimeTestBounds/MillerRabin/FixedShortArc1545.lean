/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix60
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow60

/-! # Moving comparisons on row 61 from knot 1545 through 1546 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1545 : ArcPoint 1545 (4382747 / 1000) (226425258747 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1546 : ArcPoint 1546 (44045629 / 10000) (227560220079 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1545 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4382747 / 1000 : ℚ) : ℝ) ((44045629 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_61_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_61_prefix le_rfl)) point1545 point1546 334 553 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 61 give the continuous
comparison from 4382.747 through 4404.5629. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1545_through_1546 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4382.747 4404.5629 := by
  have h := cell1545 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
