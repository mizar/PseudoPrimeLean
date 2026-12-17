/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65

/-! # Moving comparisons on row 67 from knot 1554 through 1557 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1554 : ArcPoint 1554 (1145767 / 250) (59211782209 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1555 : ArcPoint 1555 (11514717 / 2500) (23803433001 / 10000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1556 : ArcPoint 1556 (23144099 / 5000) (119613741027 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1557 : ArcPoint 1557 (46518677 / 10000) (120213307399 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1554 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1145767 / 250 : ℚ) : ℝ) ((11514717 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_67_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_67_prefix le_rfl)) point1554 point1555 343 544 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1555 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11514717 / 2500 : ℚ) : ℝ) ((23144099 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_67_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_67_prefix le_rfl)) point1555 point1556 344 543 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1556 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((23144099 / 5000 : ℚ) : ℝ) ((46518677 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_67_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_67_prefix le_rfl)) point1556 point1557 345 542 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 67 give the continuous
comparison from 4583.068 through 4651.8677. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1554_through_1557 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4583.068 4651.8677 := by
  have h := cell1554 hrh
  have h := h.join (cell1555 hrh)
  have h := h.join (cell1556 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
