/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.ResidueSubgroup
public import PseudoPrime.AnalyticNumberTheory.Gamma.NumericalDigammaBounds

/-! # Signed central Gamma bound for the alpha-18 triangular kernel

Retain the negative real-axis baseline and add the positive vertical correction.
The normalized real Gamma integral is at most minus eighteen for every character.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- For positive b at most one, the real Gamma baseline is at most minus three quarters.
Use monotonicity of the real digamma value, its value at one, and log pi greater than one.
This supplies the negative constant retained in the signed integral bound. -/
theorem gamma_real_baseline_le_neg_three_quarters {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (-Real.log Real.pi + (Complex.digamma (b : ℂ)).re) / 2 ≤ -3 / 4 := by
  have hd := AnalyticNumberTheory.Gamma.re_digamma_mono_of_pos hb0 hb1
  norm_num only [Complex.ofReal_one, Complex.digamma_one, Complex.neg_re, Complex.ofReal_re] at hd
  have hl := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans Real.pi_gt_three).le
  rw [Real.log_exp] at hl
  linarith only [hd, hl, Real.one_half_lt_eulerMascheroniConstant]

/-- For a complex number, division by two divides its real part by two.
Expand complex division and the real and imaginary parts of the denominator.
This supports the parity conversion of the central Gamma factor. -/
theorem complex_div_two_re (z : ℂ) : (z / 2).re = z.re / 2 := by
  norm_num only [Complex.div_re, show (2 : ℂ).re = (2 : ℝ) from rfl,
    show (2 : ℂ).im = (0 : ℝ) from rfl, Complex.normSq_ofNat, mul_zero, zero_div, add_zero]
  ring

end PseudoPrime.LLS.PaperStatements
