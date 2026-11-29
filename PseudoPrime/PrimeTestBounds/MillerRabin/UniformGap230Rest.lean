/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Certificates
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

/-! # Central gap on the three remaining coefficient-0.23 radius cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational certificate for endpoint 1 of the four-fifths comparison. -/
private theorem gap230_end_1 :
    (1.59667 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 69.77934866420007 := by
  let r : ℝ := 69.77934866420007
  have hl : Real.log (r ^ 2) ≤ 8.4906764 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 486915751 / 100000) (j := 13) (n := 24) (lo :=
          6) (hi := 8.4906764) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (486915751 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000104123768 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.007265688641 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000869787832 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The rational certificate for endpoint 2 of the four-fifths comparison. -/
private theorem gap230_end_2 :
    (0.76008 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 91.9600694595214 := by
  let r : ℝ := 91.9600694595214
  have hl : Real.log (r ^ 2) ≤ 9.0427091 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 845665439 / 100000) (j := 14) (n := 24) (lo :=
          6) (hi := 9.0427091) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (845665439 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000057362166 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.005275028653 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000550079143 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The rational certificate for endpoint 3 of the four-fifths comparison. -/
private theorem gap230_end_3 :
    (0.27565 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 103.05042985718206 := by
  let r : ℝ := 103.05042985718206
  have hl : Real.log (r ^ 2) ≤ 9.2704371 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1061939111 / 100000) (j := 14) (n := 24) (lo :=
          6) (hi := 9.2704371) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (1061939111 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000044855162 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.004622343576 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000455341591 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The rational certificate for endpoint 4 of the four-fifths comparison. -/
private theorem gap230_end_4 :
    (-0.23889 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 114.14079025484273 := by
  let r : ℝ := 114.14079025484273
  have hl : Real.log (r ^ 2) ≤ 9.4748655 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1302812001 / 100000) (j := 14) (n := 24) (lo :=
          6) (hi := 9.4748655) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (1302812001 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000035968947 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.004105523904 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000384280325 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Concavity extends a common strict endpoint lower bound to the whole cell. -/
private theorem gap230_cell {a b r g : ℝ} (ha : 25 ≤ a) (hb : 25 ≤ b) (hr : r ∈ Set.Icc a b)
    (hl : g < uniformAnalyticGap (4 / 5) 2.08514414057075 a)
    (hu : g < uniformAnalyticGap (4 / 5) 2.08514414057075 b) :
    g < uniformAnalyticGap (4 / 5) 2.08514414057075 r := by
  have h :=
    uniform_analytic_gap_concave_25 (η := 4 / 5) (τ := 2.08514414057075) (by norm_num only)
      (by norm_num only)
  exact (lt_min hl hu).trans_le (h.min_le_of_mem_Icc ha hb hr)

/-- A lower bound on the entire analytic radius cell A230_2. -/
public theorem uniform_gap_230_cell2 {r : ℝ} (hr : r ∈ Set.Icc 69.77934866420007 91.9600694595214) :
    (0.76008 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 r := by
  exact
    gap230_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (0.76008 : ℝ) < 1.59667).trans gap230_end_1) gap230_end_2

/-- A lower bound on the entire analytic radius cell A230_3. -/
public theorem uniform_gap_230_cell3 {r : ℝ}
    (hr : r ∈ Set.Icc 91.9600694595214 103.05042985718206) :
    (0.27565 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 r := by
  exact
    gap230_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (0.27565 : ℝ) < 0.76008).trans gap230_end_2) gap230_end_3

/-- A lower bound on the entire analytic radius cell A230_4. -/
public theorem uniform_gap_230_cell4 {r : ℝ}
    (hr : r ∈ Set.Icc 103.05042985718206 114.14079025484273) :
    (-0.23889 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 r := by
  exact
    gap230_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (-0.23889 : ℝ) < 0.27565).trans gap230_end_3) gap230_end_4

/-- The endpoint 106 is sufficient for the logarithmic prefix through 220. -/
private theorem gap230_end_106 : (0.13 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 106 := by
  have hl : Real.log ((106 : ℝ) ^ 2) ≤ 9.3268783 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 11236) (j := 14) (n := 24) (lo := 9) (hi :=
          9.3268783) (by decide +kernel)).2
    norm_num only [Rat.cast_ofNat, Rat.cast_ofScientific] at h ⊢
    exact h
  have hP : ((106 : ℝ) ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000042202613 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := (106 : ℝ) ^ 2) (p := 27) (q := 25) (by norm_num only)
        (by norm_num only) (by decide) (by norm_num only)
  have hS : ((106 : ℝ) ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.004473476873 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := (106 : ℝ) ^ 2) (p := 29) (q := 50) (by norm_num only)
        (by norm_num only) (by decide) (by norm_num only)
  have hT : ((106 : ℝ) ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000434502486 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := (106 : ℝ) ^ 2) (p := 83) (q := 100) (by norm_num only)
        (by norm_num only) (by decide) (by norm_num only)
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.08514414057075) (a := 106) (b := 106)
      (by norm_num only) (by norm_num only) le_rfl le_rfl (by norm_num only) hl hP hS hT
  norm_num only [quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The four-fifths gap stays positive through radius 106, which covers
the part of A230_4 needed for the coefficient 0.235 prefix. -/
public theorem uniform_gap_230_to_106 {r : ℝ} (hr : r ∈ Set.Icc 69.77934866420007 106) :
    (0.13 : ℝ) < uniformAnalyticGap (4 / 5) 2.08514414057075 r := by
  exact
    gap230_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (0.13 : ℝ) < 1.59667).trans gap230_end_1) gap230_end_106

end PseudoPrime.PrimeTestBounds.MillerRabin
