/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
import PseudoPrime.PrimeTestBounds.MillerRabin.GammaRadiusLogs
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusInputs

/-! # Square recovery through log 522 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first-pole correction exceeds the shared budget credit over both radius cells. -/
private theorem gamma_credit {r : ℝ} (hr : r ∈ Set.Icc (515 / 2 : ℝ) (521 / 2 : ℝ)) :
    (4 / 125 : ℝ) ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have hlo :=
    (Analysis.rationalLogIntervalCheck_sound (N := 265225 / 4) (j := 16) (n := 48) (lo :=
        1110203943 / 100000000) (hi := 16) (by decide +kernel)).1
  have hhi :=
    (Analysis.rationalLogIntervalCheck_sound (N := 271441 / 4) (j := 16) (n := 48) (lo := 0) (hi :=
        1112520573 / 100000000) (by decide +kernel)).2
  have he :=
    (Analysis.rationalLogIntervalCheck_sound (N := 1000000000000 / 1033191351) (j := 10) (n := 48)
        (lo := 1375020573 / 200000000) (hi := 16) (by decide +kernel)).1
  have hf :=
    (Analysis.rationalLogIntervalCheck_sound (N := 500000000000 / 174283017) (j := 12) (n := 48)
        (lo := 0) (hi := 39808414347 / 5000000000) (by decide +kernel)).2
  simp only [Rat.cast_div, Rat.cast_ofNat] at hlo hhi he hf
  apply
    gamma_on_radius_of_logs (z₀ := 1372703943 / 100000000) (z₁ := 1375020573 / 100000000) (E :=
      1033191351 / 1000000000000) (F := 174283017 / 500000000000) (by norm_num only) hr
      (by norm_num only) (by linarith only [hlo]) (by linarith only [hhi]) (by norm_num only)
      (by norm_num only)
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- Rational endpoint enclosures for the 257.5 to 259 square recovery box. -/
private theorem box_1 :
    SquareRadiusBox (515 / 2) (259) (1111365613 / 100000000) (3102353 / 500000000000)
      (798855839 / 500000000000) (9956571 / 100000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 67081) (j := 16) (n := 32) (lo := 0) (hi :=
          1111365613 / 100000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 265225 / 4) (p := 27)
          (d := 25) (lo := 0) (hi := 3102353 / 500000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 265225 / 4) (p := 29)
          (d := 50) (lo := 0) (hi := 798855839 / 500000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 265225 / 4) (p := 83)
          (d := 100) (lo := 0) (hi := 9956571 / 100000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The rational budget at radius 259 supplies all witnesses in this box. -/
private theorem cell_1 :
    UniformRadiusBound (200401204014051 / 100000000000000) (515 / 2) (259) := by
  apply
    box_1.bound (η := 7 / 10) (g := 4 / 125) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 515 / 2).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      gamma_credit
        ⟨(by norm_num only : (515 / 2 : ℝ) ≤ 515 / 2).trans hr.1, hr.2.trans (by norm_num only)⟩
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- Rational endpoint enclosures for the 259 to 260.5 square recovery box. -/
private theorem box_2 :
    SquareRadiusBox (259) (521 / 2) (1112520573 / 100000000) (1531837 / 250000000000)
      (1586982997 / 1000000000000) (49305163 / 500000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 271441 / 4) (j := 16) (n := 32) (lo := 0)
          (hi := 1112520573 / 100000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 67081) (p := 27) (d :=
          25) (lo := 0) (hi := 1531837 / 250000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 67081) (p := 29) (d :=
          50) (lo := 0) (hi := 1586982997 / 1000000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 67081) (p := 83) (d :=
          100) (lo := 0) (hi := 49305163 / 500000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The rational budget at radius 260.5 supplies all witnesses in this box. -/
private theorem cell_2 :
    UniformRadiusBound (200401204014051 / 100000000000000) (259) (521 / 2) := by
  apply
    box_2.bound (η := 7 / 10) (g := 4 / 125) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 259).trans hr.1) (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      gamma_credit
        ⟨(by norm_num only : (515 / 2 : ℝ) ≤ 259).trans hr.1, hr.2.trans (by norm_num only)⟩
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- Under GRH, the two square-recovery cells give the uniform bound from log 516.1
to log 522. Squared endpoint checks cover the entire conductor band. -/
public theorem uniform_square_522 :
    BoundOn UniformKorseltTriple (249 / 1000) (5161 / 10) (522) := by
  have cell : UniformRadiusBound (200401204014051 / 100000000000000) (515 / 2) (521 / 2) :=
    UniformRadiusBound.join cell_1 cell_2 le_rfl
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
