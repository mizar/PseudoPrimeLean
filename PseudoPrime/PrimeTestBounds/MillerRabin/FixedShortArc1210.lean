/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcInitial
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # Partial moving cell from 12.101 to 12.11 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem grid_exp :
    424.11303004 ≤ Real.exp (12.10 / 2) ∧ Real.exp (12.10 / 2) ≤ 424.11303005 := by
  have h :=
    arc_grid_exp 1210 (42411303004 / 100000000) (42411303005 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_exp :
    426.23890545 ≤ Real.exp (12.11 / 2) ∧ Real.exp (12.11 / 2) ≤ 426.23890546 := by
  have h :=
    arc_grid_exp 1211 (42623890545 / 100000000) (42623890546 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem left_exp :
    424.32512 ≤ Real.exp (12.101 / 2) ∧ Real.exp (12.101 / 2) ≤ 424.32516 := by
  have h :=
    arc_exp (t := 12101 / 1000) (l := 42432512 / 100000) (h := 42432516 / 100000) 9
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem left_cutoff : Real.exp 12.101 ≤ 841.8398 ^ 2 * fixedShortCoeff 841.8398 := by
  have h :=
    arc_cutoff (A := 8418398 / 10000) (h := 42432516 / 100000) (t := 12.101) (by decide +kernel) 7
      (by
        have hx := left_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_cutoff : Real.exp 12.11 ≤ 845.536 ^ 2 * fixedShortCoeff 845.536 := by
  have h :=
    arc_cutoff (A := 845536 / 1000) (h := 42623890546 / 100000000) (t := 12.11) (by decide +kernel)
      7
      (by
        have hx := right_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Row 2 covers log heights 841.8398 through 845.536. Bound the moving
primitive on the shortened interval, charging the entire grid cell for both errors. -/
theorem arc_1210 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 841.8398 845.536 := by
  have hl : midRow2.s * midRow2.n = 2100 := by decide +kernel
  refine
    mid_row_2_valid.arc_initial (a := 12.101) (b := 12.11) hl hrh 1210 888 (by decide) (by decide)
      (by norm_num only) (by norm_num only) (by norm_num only) (mid_2_prefix le_rfl)
      (fun _ ht ↦
        corrected_million (le_trans (by norm_num only) ht.1) (le_trans ht.2 (by norm_num only)))
      (by norm_num only) (by norm_num only) left_cutoff right_cutoff (U := 0) le_rfl ?_
  have h0 :=
    midRow2.test_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at h0
  have h1 :=
    at_grid_knot (n := midRow2.s * midRow2.n) (k := 1211)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow2.midNode true i : ℝ) / midRow2.W)
  have h2 :=
    at_grid_knot (n := midRow2.s * midRow2.n) (k := 1210)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow2.midNode false i : ℝ) / midRow2.W)
  dsimp only [ShortRow.arcBase, ShortRow.arcInitial, ShortRow.arcRight, ShortRow.arcSum,
    ShortRow.arcIntercept, ShortRow.arcSlope, ShortRow.midSpline]
  rw [h0, show (↑(1210 : ℕ) : ℝ) + 1 = ↑(1211 : ℕ) by norm_num only, h1, h2]
  have e0 : midRow2.midSum true 1210 0 = 6151899390832430749722178842825023826104832 := by
    decide +kernel
  have e1 :
    midRow2.midSum false (1210 + 1) 888 = -190676979433806440680038073879758451577704032 := by
    decide +kernel
  have e2 : midRow2.midSum false 1210 0 = -2051148252830758591131624094924153156375936 := by
    decide +kernel
  have e3 : midRow2.midSlope true 1210 = -6068073177115270589100 := by decide +kernel
  have e5 : midRow2.midSlope false 1210 = 2022691059038423529700 := by decide +kernel
  have e6 : midRow2.midSlope false (1210 + 1) = 2023958149530234146300 := by decide +kernel
  have e7 : midRow2.midSlope false 2099 = 6508099046384100 := by decide +kernel
  have e8 : midRow2.midNode true 1210 = 7265822683089216734046 := by decide +kernel
  have e9 : midRow2.midNode true 1211 = 7205141951318064028155 := by decide +kernel
  have e10 : midRow2.midNode false 1210 = -2421940894363072244682 := by decide +kernel
  have e11 : midRow2.lag 1210 = 2421940894363072244682 := by decide +kernel
  have e12 : midRow2.W = 9999999999832554227536 := by decide +kernel
  have e13 : midRow2.G = -40230777833865221678170 := by decide +kernel
  rw [e0, e1, e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have ha := left_exp
  have hb := right_exp
  have hg := grid_exp
  constructor
  · apply arc_curvature hb.2 le_rfl <;> norm_num only
  norm_num only [arcValue, cellMain, gammaScale, abs_eq_max_neg, min_def, max_def, ite_true,
    ite_false] at ha hb hg ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hg.1, hg.2]

end PseudoPrime.PrimeTestBounds.MillerRabin
