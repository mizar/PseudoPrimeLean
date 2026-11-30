/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Psi70Window
import PseudoPrime.PrimeTestBounds.MillerRabin.GammaLowerCore
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterGammaFirstNumerics
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusBoxes
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusBudget

/-! # The Chebyshev and Gamma inputs for the square recovery cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On [256, 278], the square of the radius is in the seven-tenths psi window. -/
public theorem square_psi70 {r : ℝ} (hl : 256 ≤ r) (hu : r ≤ 278) :
    r ^ 2 - (7 / 10 : ℝ) * r ≤ Chebyshev.psi (r ^ 2) := by
  have h0 : 0 ≤ r := (by norm_num only : (0 : ℝ) ≤ 256).trans hl
  have h :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.psi70_window
      ((by norm_num only : (51539 : ℝ) ≤ 256 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hl 2))
      ((pow_le_pow_left₀ h0 hu 2).trans_lt (by norm_num only))
  rwa [Real.sqrt_sq h0] at h

/-- From radius 267.47 onward, the square is in the one-third psi window. -/
public theorem square_psi_third {r : ℝ} (hl : 26747 / 100 ≤ r) (hu : r ≤ 278) :
    r ^ 2 - (1 / 3 : ℝ) * r ≤ Chebyshev.psi (r ^ 2) := by
  have h0 : 0 ≤ r := (by norm_num only : (0 : ℝ) ≤ 26747 / 100).trans hl
  have h :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.psi_third_window
      ((by norm_num only : (71539 : ℝ) ≤ (26747 / 100) ^ 2).trans
        (pow_le_pow_left₀ (by norm_num only) hl 2))
      ((pow_le_pow_left₀ h0 hu 2).trans_lt (by norm_num only))
  rwa [Real.sqrt_sq h0] at h

/-- The first-pole correction is at least 0.026 on the entire square radius band. -/
public theorem square_gamma26 {r : ℝ} (hl : 256 ≤ r) (hu : r ≤ 278) :
    (26 / 1000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 256).trans_le hl
  have hlow :=
    (Analysis.rationalLogIntervalCheck_sound (N := 65536) (j := 16) (n := 32) (lo := 11) (hi := 12)
        (by decide +kernel)).1
  have hhigh :=
    (Analysis.rationalLogIntervalCheck_sound (N := 77284) (j := 16) (n := 32) (lo := 11) (hi :=
        113 / 10) (by decide +kernel)).2
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at hlow hhigh
  have hlo :=
    Real.log_le_log (by norm_num only : (0 : ℝ) < 65536)
      (show (65536 : ℝ) ≤ r ^ 2 by nlinarith only [hl, sq_nonneg (r - 256)])
  have hhi :=
    Real.log_le_log (sq_pos_of_pos h0)
      (show r ^ 2 ≤ (77284 : ℝ) by nlinarith only [pow_le_pow_left₀ h0.le hu 2])
  exact
    quarter_first_correction_13_14 (by linarith only [hlow, hlo]) (by linarith only [hhigh, hhi])

/-- The sharper Gamma lower bound on [266, 268] covers the join of the
seven-tenths and one-third Chebyshev windows. -/
public theorem square_gamma31 {r : ℝ} (hr : r ∈ Set.Icc (266 : ℝ) 268) :
    (31 / 1000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 266).trans_le hr.1
  have hleft :=
    (Analysis.rationalLogIntervalCheck_sound (N := 70756) (j := 16) (n := 48) (lo :=
        1116699261 / 100000000) (hi := 16) (by decide +kernel)).1
  have hright :=
    (Analysis.rationalLogIntervalCheck_sound (N := 71824) (j := 16) (n := 48) (lo := 0) (hi :=
        1118197397 / 100000000) (by decide +kernel)).2
  have hE :=
    (Analysis.rationalLogIntervalCheck_sound (N := 10000000000 / 10042773) (j := 10) (n := 48)
        (lo := 1380697397 / 200000000) (hi := 16) (by decide +kernel)).1
  have hF :=
    (Analysis.rationalLogIntervalCheck_sound (N := 10000000000 / 3356789) (j := 12) (n := 48) (lo :=
        0) (hi := 39996778569 / 5000000000) (by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hleft hright hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (10000000000 / 10042773)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 10000000000 / 10042773)] at he
  rw [Real.exp_neg (Real.log (10000000000 / 3356789)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 10000000000 / 3356789)] at hf
  have hlo :=
    Real.log_le_log (by norm_num only : (0 : ℝ) < 70756)
      (show (70756 : ℝ) ≤ r ^ 2 by nlinarith only [hr.1, sq_nonneg (r - 266)])
  have hhi :=
    Real.log_le_log (sq_pos_of_pos h0)
      (show r ^ 2 ≤ (71824 : ℝ) by nlinarith only [pow_le_pow_left₀ h0.le hr.2 2])
  apply
    gamma_lower_of_bounds (a := 1379199261 / 100000000) (b := 1380697397 / 100000000) (E :=
      10042773 / 10000000000) (F := 3356789 / 10000000000) (by norm_num only)
      (by linarith only [hleft, hlo]) (by linarith only [hright, hhi])
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- Combine a certified box with Chebyshev and Gamma inputs on a subinterval.
The budget can use the smaller subinterval endpoint without recomputing the box. -/
public theorem SquareRadiusBox.bound {a u L P Q V b c τ η g : ℝ} (h : SquareRadiusBox a u L P Q V)
    (ha : 1 ≤ a) (hc : a ≤ c) (hcu : b ≤ u) (hl : 465 / 2 ≤ c) (hb : b ≤ 278) (hτ : 2 ≤ τ)
    (hη : 0 ≤ η) (hψ : ∀ r ∈ Set.Icc c b, r ^ 2 - η * r ≤ Chebyshev.psi (r ^ 2))
    (hΓ : ∀ r ∈ Set.Icc c b, g ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8))
    (hbudget :
      let k := (27 / 25 : ℝ) ^ 5 / 120 * (58721 / 1000000) * P
      let z := 21 / 8 + L
      squareCellBudget τ b η g (k * z ^ 5) (k * quarterMomentPolynomial z)
          (quarterEulerClosedUpper L Q V) ≤
        (3117 / 400) * (27 / 25) ^ 5) :
    UniformRadiusBound τ c b :=
  square_radius_of_budget hl hb hτ hη hψ hΓ (fun _ hr ↦ h.costs ha ⟨hc.trans hr.1, hr.2.trans hcu⟩)
    hbudget

/-- Combine a certified box with Chebyshev and Gamma inputs and a boundary credit on a subinterval.
The budget can use the smaller subinterval endpoint without recomputing the box. -/
public theorem SquareRadiusBox.credit_bound {a u L P Q V b c τ η g β : ℝ}
    (h : SquareRadiusBox a u L P Q V) (ha : 1 ≤ a) (hc : a ≤ c) (hcu : b ≤ u) (hl : 465 / 2 ≤ c)
    (hb : b ≤ 280) (hβ0 : 0 ≤ β) (hβ : β * b < 4 * (896 / 10000) * (1837 / 1000)) (hτ : 2 ≤ τ)
    (hη : 0 ≤ η) (hψ : ∀ r ∈ Set.Icc c b, r ^ 2 - η * r ≤ Chebyshev.psi (r ^ 2))
    (hΓ : ∀ r ∈ Set.Icc c b, g ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8))
    (hbudget :
      let k := (27 / 25 : ℝ) ^ 5 / 120 * (58721 / 1000000) * P
      let z := 21 / 8 + L
      squareCellBudgetWithCredit τ b η g (k * z ^ 5) (k * quarterMomentPolynomial z)
          (quarterEulerClosedUpper L Q V) β ≤
        (3117 / 400) * (27 / 25) ^ 5) :
    UniformRadiusBound τ c b :=
  square_radius_of_credit hl hb hβ0 hβ hτ hη hψ hΓ
    (fun _ hr ↦ h.costs ha ⟨hc.trans hr.1, hr.2.trans hcu⟩) hbudget

end PseudoPrime.PrimeTestBounds.MillerRabin
