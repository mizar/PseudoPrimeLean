/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcInitial
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # Partial moving cell from 15.395 to 15.4 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem grid_exp :
    2197.33381032 ≤ Real.exp (15.39 / 2) ∧ Real.exp (15.39 / 2) ≤ 2197.33381033 := by
  have h :=
    arc_grid_exp 1539 (219733381032 / 100000000) (219733381033 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_exp :
    2208.34799188 ≤ Real.exp (15.4 / 2) ∧ Real.exp (15.4 / 2) ≤ 2208.34799189 := by
  have h :=
    arc_grid_exp 1540 (220834799188 / 100000000) (220834799189 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem left_exp :
    2202.83400 ≤ Real.exp (15.395 / 2) ∧ Real.exp (15.395 / 2) ≤ 2202.83404 := by
  have h :=
    arc_exp (t := 3079 / 200) (l := 220283400 / 100000) (h := 220283404 / 100000) 11
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem left_cutoff : Real.exp 15.395 ≤ 4264.6881 ^ 2 * fixedShortCoeff 4264.6881 := by
  have h :=
    arc_cutoff (A := 42646881 / 10000) (h := 220283404 / 100000) (t := 15.395) (by decide +kernel)
      10
      (by
        have hx := left_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_cutoff : Real.exp 15.4 ≤ 4275.2873 ^ 2 * fixedShortCoeff 4275.2873 := by
  have h :=
    arc_cutoff (A := 42752873 / 10000) (h := 220834799189 / 100000000) (t := 15.4)
      (by decide +kernel) 10
      (by
        have hx := right_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Row 35 covers log heights 4264.6881 through 4275.2873. Bound the moving
primitive on the shortened interval, charging the entire grid cell for both errors. -/
theorem arc_1539 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 4264.6881 4275.2873 := by
  have hl : midRow35.s * midRow35.n = 2100 := by decide +kernel
  refine
    mid_row_35_valid.arc_grid (a := 15.395) (b := 15.4) hl hrh 1539 328 559 (by decide) (by decide)
      (by norm_num only) (by norm_num only) (by norm_num only) (mid_35_prefix le_rfl)
      (fun _ ht ↦ corrected_cell hrh (by norm_num only : (15.395 : ℝ) ≤ 15.395) ht.1 ht.2)
      (by norm_num only) (by norm_num only) left_cutoff right_cutoff (U := 0) le_rfl ?_
  have h0 :=
    midRow35.test_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at h0
  have h1 :=
    at_grid_knot (n := midRow35.s * midRow35.n) (k := 1540)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow35.midNode true i : ℝ) / midRow35.W)
  have h2 :=
    at_grid_knot (n := midRow35.s * midRow35.n) (k := 1539)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow35.midNode false i : ℝ) / midRow35.W)
  dsimp only [ShortRow.arcBase, ShortRow.arcLeft, ShortRow.arcRight, ShortRow.arcSum,
    ShortRow.arcIntercept, ShortRow.arcSlope, ShortRow.midSpline]
  rw [h0, show (↑(1539 : ℕ) : ℝ) + 1 = ↑(1540 : ℕ) by norm_num only, h1, h2, fixedPsiLogFloor,
    ite_eq_right (by norm_num only), ite_eq_right (by norm_num only)]
  have e0 :
    midRow35.midSum true 1210 (328 + 1) = 73607158949183168073487894496542650028190816948 := by
    decide +kernel
  have e1 :
    midRow35.midSum false (1539 + 1) 559 = -8526927467906803920814963044497587974781556620 := by
    decide +kernel
  have e2 : midRow35.midSum false 1539 0 = -95892220720538464934619844490677460075302876 := by
    decide +kernel
  have e3 : midRow35.midSlope true 1210 = 21085315326189028293300 := by decide +kernel
  have e4 : midRow35.midSlope true 1539 = -56682852298163350155000 := by decide +kernel
  have e5 : midRow35.midSlope false 1539 = 18894284099387783385000 := by decide +kernel
  have e6 : midRow35.midSlope false (1539 + 1) = 18894284099387783385000 := by decide +kernel
  have e7 : midRow35.midSlope false 2099 = 346457170489600 := by decide +kernel
  have e8 : midRow35.midNode true 1539 = 65578901614205921249436 := by decide +kernel
  have e9 : midRow35.midNode true 1540 = 65012073091224287747886 := by decide +kernel
  have e10 : midRow35.midNode false 1539 = -21859633871401973749812 := by decide +kernel
  have e11 : midRow35.lag 1210 = 33953858421060425137938 := by decide +kernel
  have e12 : midRow35.W = 89997509554098099868248 := by decide +kernel
  have e13 : midRow35.G = -351338836413921535954990 := by decide +kernel
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have ha := left_exp
  have hb := right_exp
  have hg := grid_exp
  constructor
  · apply arc_curvature hb.2 le_rfl <;> norm_num only
  norm_num only [arcValue, cellMain, gammaScale, abs_eq_max_neg, min_def, max_def, ite_true,
    ite_false] at ha hb hg ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hg.1, hg.2]

end PseudoPrime.PrimeTestBounds.MillerRabin
