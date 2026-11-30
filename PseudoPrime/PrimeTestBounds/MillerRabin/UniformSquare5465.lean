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

/-! # Square recovery through log 546.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first-pole correction exceeds the shared budget credit over both radius cells. -/
private theorem gamma_credit {r : ℝ} (hr : r ∈ Set.Icc (2713 / 10 : ℝ) (273 : ℝ)) :
    (77 / 2500 : ℝ) ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have hlo :=
    (Analysis.rationalLogIntervalCheck_sound (N := 7360369 / 100) (j := 16) (n := 48) (lo :=
        1120645043 / 100000000) (hi := 16) (by decide +kernel)).1
  have hhi :=
    (Analysis.rationalLogIntervalCheck_sound (N := 74529) (j := 16) (n := 48) (lo := 0) (hi :=
        28047359 / 2500000) (by decide +kernel)).2
  have he :=
    (Analysis.rationalLogIntervalCheck_sound (N := 1000000000000 / 985884053) (j := 10) (n := 48)
        (lo := 34609859 / 5000000) (hi := 16) (by decide +kernel)).1
  have hf :=
    (Analysis.rationalLogIntervalCheck_sound (N := 500000000000 / 164041941) (j := 12) (n := 48)
        (lo := 0) (hi := 40111206247 / 5000000000) (by decide +kernel)).2
  simp only [Rat.cast_div, Rat.cast_ofNat] at hlo hhi he hf
  apply
    gamma_on_radius_of_logs (z₀ := 1383145043 / 100000000) (z₁ := 34609859 / 2500000) (E :=
      985884053 / 1000000000000) (F := 164041941 / 500000000000) (by norm_num only) hr
      (by norm_num only) (by linarith only [hlo]) (by linarith only [hhi]) (by norm_num only)
      (by norm_num only)
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- Rational endpoint enclosures for the 271.3 to 272.5 square recovery box. -/
private theorem box_1 :
    SquareRadiusBox (2713 / 10) (545 / 2) (280381931 / 25000000) (2771523 / 500000000000)
      (1503828251 / 1000000000000) (4565027 / 50000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 297025 / 4) (j := 16) (n := 32) (lo := 0)
          (hi := 280381931 / 25000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7360369 / 100) (p :=
          27) (d := 25) (lo := 0) (hi := 2771523 / 500000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7360369 / 100) (p :=
          29) (d := 50) (lo := 0) (hi := 1503828251 / 1000000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7360369 / 100) (p :=
          83) (d := 100) (lo := 0) (hi := 4565027 / 50000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The rational budget at radius 272.5 supplies all witnesses in this box. -/
private theorem cell_1 :
    UniformRadiusBound (200200300500877 / 100000000000000) (2713 / 10) (545 / 2) := by
  apply
    box_1.bound (η := 1 / 3) (g := 77 / 2500) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 2713 / 10).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      gamma_credit
        ⟨(by norm_num only : (2713 / 10 : ℝ) ≤ 2713 / 10).trans hr.1, hr.2.trans (by norm_num only)⟩
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- Rational endpoint enclosures for the 272.5 to 273 square recovery box. -/
private theorem box_2 :
    SquareRadiusBox (545 / 2) (273) (28047359 / 2500000) (686307 / 125000000000)
      (74807451 / 50000000000) (18126819 / 200000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 74529) (j := 16) (n := 32) (lo := 0) (hi :=
          28047359 / 2500000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 297025 / 4) (p := 27)
          (d := 25) (lo := 0) (hi := 686307 / 125000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 297025 / 4) (p := 29)
          (d := 50) (lo := 0) (hi := 74807451 / 50000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 297025 / 4) (p := 83)
          (d := 100) (lo := 0) (hi := 18126819 / 200000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The rational budget at radius 273 supplies all witnesses in this box. -/
private theorem cell_2 :
    UniformRadiusBound (200200300500877 / 100000000000000) (545 / 2) (273) := by
  apply
    box_2.bound (η := 1 / 3) (g := 77 / 2500) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 545 / 2).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      gamma_credit
        ⟨(by norm_num only : (2713 / 10 : ℝ) ≤ 545 / 2).trans hr.1, hr.2.trans (by norm_num only)⟩
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- Under GRH, the two square-recovery cells give the uniform bound from log 543.3
to log 546.5. Squared endpoint checks cover the entire conductor band. -/
public theorem uniform_square_5465 :
    BoundOn UniformKorseltTriple (2495 / 10000) (5433 / 10) (1093 / 2) := by
  have cell : UniformRadiusBound (200200300500877 / 100000000000000) (2713 / 10) (273) :=
    UniformRadiusBound.join cell_1 cell_2 le_rfl
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
