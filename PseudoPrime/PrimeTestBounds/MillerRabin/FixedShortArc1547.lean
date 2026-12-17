/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix60
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow60

/-! # Moving comparisons on row 63 from knot 1547 through 1549 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1547 : ArcPoint 1547 (44264879 / 10000) (228700870429 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1548 : ArcPoint 1548 (44485227 / 10000) (229847238313 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1549 : ArcPoint 1549 (44706679 / 10000) (230999352389 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1547 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44264879 / 10000 : ℚ) : ℝ) ((44485227 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_63_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_63_prefix le_rfl)) point1547 point1548 336 551 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1548 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44485227 / 10000 : ℚ) : ℝ) ((44706679 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_63_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_63_prefix le_rfl)) point1548 point1549 337 550 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 63 give the continuous
comparison from 4426.4879 through 4470.6679. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1547_through_1549 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4426.4879 4470.6679 := by
  have h := cell1547 hrh
  have h := h.join (cell1548 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
