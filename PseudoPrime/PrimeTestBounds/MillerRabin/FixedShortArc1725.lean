/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53

/-! # Moving comparisons on row 54 from knot 1725 through 1730 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1725 : ArcPoint 1725 (21464973 / 2000) (556916270857 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1726 : ArcPoint 1726 (107861073 / 10000) (279853912641 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1727 : ArcPoint 1727 (6774998 / 625) (562513372431 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1728 : ArcPoint 1728 (108941563 / 10000) (141333245611 / 25000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1729 : ArcPoint 1729 (109485871 / 10000) (568166725811 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1730 : ArcPoint 1730 (110032907 / 10000) (17844208543 / 3125000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1725 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((21464973 / 2000 : ℚ) : ℝ) ((107861073 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_54_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_54_prefix le_rfl)) point1725 point1726 514 373 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1726 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((107861073 / 10000 : ℚ) : ℝ) ((6774998 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_54_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_54_prefix le_rfl)) point1726 point1727 515 372 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1727 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6774998 / 625 : ℚ) : ℝ) ((108941563 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_54_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_54_prefix le_rfl)) point1727 point1728 516 371 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1728 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((108941563 / 10000 : ℚ) : ℝ) ((109485871 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_54_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_54_prefix le_rfl)) point1728 point1729 517 370 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1729 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((109485871 / 10000 : ℚ) : ℝ) ((110032907 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_54_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_54_prefix le_rfl)) point1729 point1730 518 369 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 54 give the continuous
comparison from 10732.4865 through 11003.2907. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1725_through_1730 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 10732.4865 11003.2907 := by
  have h := cell1725 hrh
  have h := h.join (cell1726 hrh)
  have h := h.join (cell1727 hrh)
  have h := h.join (cell1728 hrh)
  have h := h.join (cell1729 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
