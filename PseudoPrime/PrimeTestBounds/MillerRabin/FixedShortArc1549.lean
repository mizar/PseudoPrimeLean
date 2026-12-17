/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65

/-! # Moving comparisons on row 65 from knot 1549 through 1550 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1549 : ArcPoint 1549 (44706679 / 10000) (230999352389 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1550 : ArcPoint 1550 (44929239 / 10000) (116078620731 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1549 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44706679 / 10000 : ℚ) : ℝ) ((44929239 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_65_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_65_prefix le_rfl)) point1549 point1550 338 549 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 65 give the continuous
comparison from 4470.6679 through 4492.9239. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1549_through_1550 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4470.6679 4492.9239 := by
  have h := cell1549 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
