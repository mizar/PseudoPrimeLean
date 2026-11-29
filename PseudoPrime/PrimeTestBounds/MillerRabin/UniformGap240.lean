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

/-! # Central gaps for the three coefficient-0.24 analytic cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified lower bound for the comparison at endpoint 1. -/
private theorem gap_end_1 :
    (2.24377 : ℝ) < uniformAnalyticGap (0.81) 2.04124145231932 25.47469332494505 := by
  let r : ℝ := 25.47469332494505
  have hl : Real.log (r ^ 2) ≤ 6.4753713 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 64896001 / 100000) (j := 10) (n := 24) (lo :=
          6) (hi := 6.4753713) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (64896001 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000917919588 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.023383719954 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.004632966064 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.04124145231932) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Certified lower bound for the comparison at endpoint 2. -/
private theorem gap_end_2 :
    (2.22175 : ℝ) < uniformAnalyticGap (0.81) 2.04124145231932 96.50989586565722 := by
  let r : ℝ := 96.50989586565722
  have hl : Real.log (r ^ 2) ≤ 9.1392914 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 931416001 / 100000) (j := 14) (n := 24) (lo :=
          6) (hi := 9.1392914) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (931416001 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000051680276 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.004987657897 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000507704176 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.04124145231932) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Certified lower bound for the comparison at endpoint 3. -/
private theorem gap_end_3 :
    (1.12097 : ℝ) < uniformAnalyticGap (4 / 5) 2.04124145231932 132.0274971360133 := by
  let r : ℝ := 132.0274971360133
  have hl : Real.log (r ^ 2) ≤ 9.7660207 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1743126001 / 100000) (j := 15) (n := 24) (lo :=
          6) (hi := 9.7660207) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (1743126001 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000026264246 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.003467602500 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000301784628 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.04124145231932) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Certified lower bound for the comparison at endpoint 4. -/
private theorem gap_end_4 :
    (-0.16230 : ℝ) < uniformAnalyticGap (4 / 5) 2.04124145231932 167.54509840636939 := by
  let r : ℝ := 167.54509840636939
  have hl : Real.log (r ^ 2) ≤ 10.2425054 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 2807136002 / 100000) (j := 15) (n := 24) (lo :=
          6) (hi := 10.2425054) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (1403568001 : ℝ) / 50000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000015699127 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.002630311580 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.000203208250 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.04124145231932) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Reducing the Chebyshev error from 0.81 to four fifths increases the gap. -/
private theorem gap_end_2_four_fifths :
    (2.22175 : ℝ) < uniformAnalyticGap (4 / 5) 2.04124145231932 96.50989586565722 := by
  have h := gap_end_2
  unfold uniformAnalyticGap at h ⊢
  linarith only [h]

/-- Concavity propagates a common lower bound across a radius cell. -/
private theorem gap240_cell {η a b r g : ℝ} (ha : 25 ≤ a) (hb : 25 ≤ b) (hr : r ∈ Set.Icc a b)
    (hl : g < uniformAnalyticGap η 2.04124145231932 a)
    (hu : g < uniformAnalyticGap η 2.04124145231932 b) :
    g < uniformAnalyticGap η 2.04124145231932 r := by
  have h :=
    uniform_analytic_gap_concave_25 (η := η) (τ := 2.04124145231932) (by norm_num only)
      (by norm_num only)
  exact (lt_min hl hu).trans_le (h.min_le_of_mem_Icc ha hb hr)

/-- The first cell has positive gap with Chebyshev coefficient 0.81. -/
public theorem uniform_gap_240_cell1 {r : ℝ}
    (hr : r ∈ Set.Icc 25.47469332494505 96.50989586565722) :
    (2.22175 : ℝ) < uniformAnalyticGap 0.81 2.04124145231932 r := by
  exact
    gap240_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (2.22175 : ℝ) < 2.24377).trans gap_end_1) gap_end_2

/-- The second cell has positive gap with Chebyshev coefficient four fifths. -/
public theorem uniform_gap_240_cell2 {r : ℝ}
    (hr : r ∈ Set.Icc 96.50989586565722 132.0274971360133) :
    (1.12097 : ℝ) < uniformAnalyticGap (4 / 5) 2.04124145231932 r := by
  exact
    gap240_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (1.12097 : ℝ) < 2.22175).trans gap_end_2_four_fifths) gap_end_3

/-- The third cell has gap greater than -0.16230 throughout, before credits. -/
public theorem uniform_gap_240_cell3 {r : ℝ}
    (hr : r ∈ Set.Icc 132.0274971360133 167.54509840636939) :
    (-0.16230 : ℝ) < uniformAnalyticGap (4 / 5) 2.04124145231932 r := by
  exact
    gap240_cell (by norm_num only) (by norm_num only) hr
      ((by norm_num only : (-0.16230 : ℝ) < 1.12097).trans gap_end_3) gap_end_4

end PseudoPrime.PrimeTestBounds.MillerRabin
