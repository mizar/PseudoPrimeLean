/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53

/-! # Moving comparisons on row 58 from knot 1542 through 1543 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1542 : ArcPoint 1542 (21589747 / 5000) (223054225819 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1543 : ArcPoint 1543 (43394409 / 10000) (224172289779 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1542 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((21589747 / 5000 : ℚ) : ℝ) ((43394409 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_58_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_58_prefix le_rfl)) point1542 point1543 331 556 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 58 give the continuous
comparison from 4317.9494 through 4339.4409. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1542_through_1543 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4317.9494 4339.4409 := by
  have h := cell1542 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
