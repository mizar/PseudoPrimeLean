/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70

/-! # Moving comparisons on row 71 from knot 1583 through 1588 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1583 : ArcPoint 1583 (52933621 / 10000) (273804653039 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1584 : ArcPoint 1584 (425579 / 80) (137588552287 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1585 : ArcPoint 1585 (53462451 / 10000) (5531128711 / 2000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1586 : ArcPoint 1586 (26864427 / 5000) (69485670113 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1587 : ArcPoint 1587 (53996591 / 10000) (17458492121 / 6250000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1588 : ArcPoint 1588 (13566417 / 2500) (280736050831 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1583 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((52933621 / 10000 : ℚ) : ℝ) ((425579 / 80 : ℚ) : ℝ) := by
  exact
    mid_row_71_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_71_prefix le_rfl)) point1583 point1584 372 515 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1584 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((425579 / 80 : ℚ) : ℝ) ((53462451 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_71_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_71_prefix le_rfl)) point1584 point1585 373 514 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1585 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((53462451 / 10000 : ℚ) : ℝ) ((26864427 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_71_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_71_prefix le_rfl)) point1585 point1586 374 513 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1586 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26864427 / 5000 : ℚ) : ℝ) ((53996591 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_71_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_71_prefix le_rfl)) point1586 point1587 375 512 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1587 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((53996591 / 10000 : ℚ) : ℝ) ((13566417 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_71_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_71_prefix le_rfl)) point1587 point1588 376 511 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 71 give the continuous
comparison from 5293.3621 through 5426.5668. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1583_through_1588 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5293.3621 5426.5668 := by
  have h := cell1583 hrh
  have h := h.join (cell1584 hrh)
  have h := h.join (cell1585 hrh)
  have h := h.join (cell1586 hrh)
  have h := h.join (cell1587 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
