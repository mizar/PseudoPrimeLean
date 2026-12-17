/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcExp
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # The first moving cell above log height 7999.435 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left_exp :
    4146.41755226 ≤ Real.exp (16.66 / 2) ∧ Real.exp (16.66 / 2) ≤ 4146.41755227 := by
  have h :=
    arc_grid_exp 1666 (414641755226 / 100000000) (414641755227 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_exp :
    4167.20155673 ≤ Real.exp (16.67 / 2) ∧ Real.exp (16.67 / 2) ≤ 4167.20155674 := by
  have h :=
    arc_grid_exp 1667 (416720155673 / 100000000) (416720155674 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem left_cutoff : Real.exp 16.66 ≤ 7999.435 ^ 2 * fixedShortCoeff 7999.435 := by
  have h :=
    arc_cutoff (A := 1599887 / 200) (h := 414641755227 / 100000000) (t := 16.66) (by decide +kernel)
      10
      (by
        have hx := left_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_cutoff : Real.exp 16.67 ≤ 8039.364 ^ 2 * fixedShortCoeff 8039.364 := by
  have h :=
    arc_cutoff (A := 2009841 / 250) (h := 416720155674 / 100000000) (t := 16.67) (by decide +kernel)
      10
      (by
        have hx := right_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Row 48 covers the first complete moving cell in the late range.
Both endpoint tests use the same corrected bound on the psi error.
The moving primitive is concave here, so no curvature loss is needed. -/
theorem arc_1666 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 7999.435 8039.364 := by
  have hl : midRow48.s * midRow48.n = 2100 := by decide +kernel
  refine
    mid_row_48_valid.arc_grid (a := 16.66) (b := 16.67) hl hrh 1666 455 432 (by decide) (by decide)
      (by norm_num only) (by norm_num only) (by norm_num only) (mid_48_prefix le_rfl)
      (fun _ ht ↦ corrected_cell hrh (by norm_num only : (15.395 : ℝ) ≤ 16.66) ht.1 ht.2)
      (by norm_num only) (by norm_num only) left_cutoff right_cutoff (U := 0) le_rfl ?_
  have h0 :=
    midRow48.test_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at h0
  have h1 :=
    at_grid_knot (n := midRow48.s * midRow48.n) (k := 1667)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow48.midNode true i : ℝ) / midRow48.W)
  have h2 :=
    at_grid_knot (n := midRow48.s * midRow48.n) (k := 1666)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow48.midNode false i : ℝ) / midRow48.W)
  dsimp only [ShortRow.arcBase, ShortRow.arcLeft, ShortRow.arcRight, ShortRow.arcSum,
    ShortRow.arcIntercept, ShortRow.arcSlope, ShortRow.midSpline]
  rw [h0, show (↑(1666 : ℕ) : ℝ) + 1 = ↑(1667 : ℕ) by norm_num only, h1, h2, fixedPsiLogFloor,
    ite_eq_left le_rfl]
  have e0 :
    midRow48.midSum true 1210 (455 + 1) = 1702748521734663100604021590345661192822450958664 := by
    decide +kernel
  have e1 :
    midRow48.midSum false (1666 + 1) 432 = -186837649437835918264991288440882030747599946944 := by
    decide +kernel
  have e2 : midRow48.midSum false 1666 0 = -2061995333997428436550493219103289308259599296 := by
    decide +kernel
  have e3 : midRow48.midSlope true 1210 = 231363246297458912860200 := by decide +kernel
  have e4 : midRow48.midSlope true 1666 = -629189908245811228433100 := by decide +kernel
  have e5 : midRow48.midSlope false 1666 = 209729969415270409477700 := by decide +kernel
  have e6 : midRow48.midSlope false (1666 + 1) = 209729969415270409477700 := by decide +kernel
  have e7 : midRow48.midSlope false 2099 = 9791286547864900 := by decide +kernel
  have e8 : midRow48.midNode true 1666 = 747219094564915757207934 := by decide +kernel
  have e9 : midRow48.midNode true 1667 = 740927195482457644923603 := by decide +kernel
  have e10 : midRow48.midNode false 1666 = -249073031521638585735978 := by decide +kernel
  have e11 : midRow48.lag 1210 = 271927188452350416582420 := by decide +kernel
  have e12 : midRow48.W = 999654264832111895783760 := by decide +kernel
  have e13 : midRow48.G = -3880382904748767814864983 := by decide +kernel
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have ha := left_exp
  have hb := right_exp
  constructor
  · apply arc_curvature hb.2 le_rfl <;> norm_num only
  norm_num only [arcValue, cellMain, gammaScale, abs_eq_max_neg, min_def, max_def, ite_true,
    ite_false] at ha hb ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

end PseudoPrime.PrimeTestBounds.MillerRabin
