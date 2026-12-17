/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix60
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow60

/-! # Moving comparisons on row 62 from knot 1546 through 1547 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1546 : ArcPoint 1546 (44045629 / 10000) (227560220079 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1547 : ArcPoint 1547 (44264879 / 10000) (228700870429 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1546 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44045629 / 10000 : ℚ) : ℝ) ((44264879 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_62_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_62_prefix le_rfl)) point1546 point1547 335 552 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 62 give the continuous
comparison from 4404.5629 through 4426.4879. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1546_through_1547 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4404.5629 4426.4879 := by
  have h := cell1546 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
