/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcInitial
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # Partial moving cell from 13.81 to 13.8155 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left_exp :
    997.24851331 ≤ Real.exp (13.81 / 2) ∧ Real.exp (13.81 / 2) ≤ 997.24851332 := by
  have h :=
    arc_grid_exp 1381 (99724851331 / 100000000) (99724851332 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem grid_exp :
    1002.24724229 ≤ Real.exp (13.82 / 2) ∧ Real.exp (13.82 / 2) ≤ 1002.24724230 := by
  have h :=
    arc_grid_exp 1382 (100224724229 / 100000000) (100224724230 / 100000000) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_exp :
    999.99470 ≤ Real.exp (13.8155 / 2) ∧ Real.exp (13.8155 / 2) ≤ 999.99475 := by
  have h :=
    arc_exp (t := 27631 / 2000) (l := 99999470 / 100000) (h := 99999475 / 100000) 10
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem left_cutoff : Real.exp 13.81 ≤ 1946.0418 ^ 2 * fixedShortCoeff 1946.0418 := by
  have h :=
    arc_cutoff (A := 19460418 / 10000) (h := 99724851332 / 100000000) (t := 13.81)
      (by decide +kernel) 8
      (by
        have hx := left_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

private theorem right_cutoff : Real.exp 13.8155 ≤ 1951.3281 ^ 2 * fixedShortCoeff 1951.3281 := by
  have h :=
    arc_cutoff (A := 19513281 / 10000) (h := 99999475 / 100000) (t := 13.8155) (by decide +kernel) 8
      (by
        have hx := right_exp.2
        norm_num only at hx ⊢
        exact hx)
      (by decide +kernel)
  norm_num only at h ⊢
  exact h

/-- Row 19 covers log heights 1946.0418 through 1951.3281. Bound the moving
primitive on the shortened interval, charging the entire grid cell for both errors. -/
theorem arc_1381 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 1946.0418 1951.3281 := by
  have hl : midRow19.s * midRow19.n = 2100 := by decide +kernel
  refine
    mid_row_19_valid.arc_grid (a := 13.81) (b := 13.8155) hl hrh 1381 170 717 (by decide)
      (by decide) (by norm_num only) (by norm_num only) (by norm_num only) (mid_19_prefix le_rfl)
      (fun _ ht ↦
        corrected_million (le_trans (by norm_num only) ht.1) (le_trans ht.2 (by norm_num only)))
      (by norm_num only) (by norm_num only) left_cutoff right_cutoff (U := 0) le_rfl ?_
  have h0 :=
    midRow19.test_knot (k := 1210)
      (by
        rw [hl]; decide)
  rw [show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at h0
  have h1 :=
    at_grid_knot (n := midRow19.s * midRow19.n) (k := 1382)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow19.midNode true i : ℝ) / midRow19.W)
  have h2 :=
    at_grid_knot (n := midRow19.s * midRow19.n) (k := 1381)
      (by
        rw [hl]; decide)
      (fun i ↦ (midRow19.midNode false i : ℝ) / midRow19.W)
  dsimp only [ShortRow.arcBase, ShortRow.arcLeft, ShortRow.arcRight, ShortRow.arcSum,
    ShortRow.arcIntercept, ShortRow.arcSlope, ShortRow.midSpline]
  rw [h0, show (↑(1381 : ℕ) : ℝ) + 1 = ↑(1382 : ℕ) by norm_num only, h1, h2]
  have e0 :
    midRow19.midSum true 1210 (170 + 1) = 62184712401989014866678036837043372415723469904 := by
    decide +kernel
  have e1 :
    midRow19.midSum false (1381 + 1) 717 = -10603261653360665647069331278294191033407419464 := by
    decide +kernel
  have e2 : midRow19.midSum false 1381 0 = -118988159932361447411597732258292852622315192 := by
    decide +kernel
  have e3 : midRow19.midSlope true 1210 = -12525787951014300387600 := by decide +kernel
  have e4 : midRow19.midSlope true 1381 = -155647190511424877355900 := by decide +kernel
  have e5 : midRow19.midSlope false 1381 = 51882396837141625785300 := by decide +kernel
  have e6 : midRow19.midSlope false (1381 + 1) = 51882396837141625785300 := by decide +kernel
  have e7 : midRow19.midSlope false 2099 = 1014458809324900 := by decide +kernel
  have e8 : midRow19.midNode true 1381 = 179296681400496055215471 := by decide +kernel
  have e9 : midRow19.midNode true 1382 = 177740209495381806441912 := by decide +kernel
  have e10 : midRow19.midNode false 1381 = -59765560466832018405157 := by decide +kernel
  have e11 : midRow19.lag 1210 = 112816937919200424244240 := by decide +kernel
  have e12 : midRow19.W = 249979806144600038038460 := by decide +kernel
  have e13 : midRow19.G = -986587877854102614638173 := by decide +kernel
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
