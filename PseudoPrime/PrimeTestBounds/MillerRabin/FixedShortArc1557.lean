/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65

/-! # Moving comparisons on row 68 from knot 1557 through 1559 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1557 : ArcPoint 1557 (46518677 / 10000) (120213307399 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1558 : ArcPoint 1558 (4675031 / 1000) (12081587911 / 5000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1559 : ArcPoint 1559 (23491551 / 5000) (15177683903 / 6250000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1557 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((46518677 / 10000 : ℚ) : ℝ) ((4675031 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_68_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_68_prefix le_rfl)) point1557 point1558 346 541 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1558 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4675031 / 1000 : ℚ) : ℝ) ((23491551 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_68_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_68_prefix le_rfl)) point1558 point1559 347 540 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 68 give the continuous
comparison from 4651.8677 through 4698.3102. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1557_through_1559 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4651.8677 4698.3102 := by
  have h := cell1557 hrh
  have h := h.join (cell1558 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
