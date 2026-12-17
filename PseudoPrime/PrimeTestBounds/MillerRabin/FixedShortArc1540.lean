/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33

/-! # Moving comparisons on row 35 from knot 1540 through 1541 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1540 : ArcPoint 1540 (42752873 / 10000) (220834799189 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1541 : ArcPoint 1541 (42965651 / 10000) (221941738227 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1540 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42752873 / 10000 : ℚ) : ℝ) ((42965651 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_35_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_35_prefix le_rfl)) point1540 point1541 329 558 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 35 give the continuous
comparison from 4275.2873 through 4296.5651. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1540_through_1541 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4275.2873 4296.5651 := by
  have h := cell1540 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
