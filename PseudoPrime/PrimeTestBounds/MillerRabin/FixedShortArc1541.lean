/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53

/-! # Moving comparisons on row 57 from knot 1541 through 1542 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1541 : ArcPoint 1541 (42965651 / 10000) (221941738227 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1542 : ArcPoint 1542 (21589747 / 5000) (223054225819 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1541 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42965651 / 10000 : ℚ) : ℝ) ((21589747 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_57_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_57_prefix le_rfl)) point1541 point1542 330 557 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 57 give the continuous
comparison from 4296.5651 through 4317.9494. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1541_through_1542 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4296.5651 4317.9494 := by
  have h := cell1541 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
