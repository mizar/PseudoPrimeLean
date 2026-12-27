/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.DigammaRationalCertificate
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! # Fixed rational certificates for the signed even Gamma nodes -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- The logarithm of the rational lower pi endpoint lies in the
stated rational interval. Exact Taylor reduction proves the certificate in the kernel. -/
theorem gamma_log_pi_lower_check :
    Analysis.rationalLogIntervalCheck (157079632679489661923 / 50000000000000000000 : ℚ) 2 24
        (286182471 / 250000000 : ℚ) (35772809 / 31250000 : ℚ) =
      true := by
  decide +kernel

/-- The logarithm of the rational upper pi endpoint lies in the
stated rational interval. Exact Taylor reduction proves the certificate in the kernel. -/
theorem gamma_log_pi_upper_check :
    Analysis.rationalLogIntervalCheck (314159265358979323847 / 100000000000000000000 : ℚ) 2 24
        (286182471 / 250000000 : ℚ) (35772809 / 31250000 : ℚ) =
      true := by
  decide +kernel

/-- The two rational pi endpoints and logarithm monotonicity enclose log pi.
The interval is used with both signs in the signed Gamma-factor sum. -/
theorem gamma_log_pi_bounds :
    ((286182471 / 250000000 : ℚ) : ℝ) ≤ Real.log Real.pi ∧
      Real.log Real.pi ≤ ((35772809 / 31250000 : ℚ) : ℝ) := by
  have hl := Analysis.rationalLogIntervalCheck_sound gamma_log_pi_lower_check
  have hu := Analysis.rationalLogIntervalCheck_sound gamma_log_pi_upper_check
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl hu ⊢
  have hp : (157079632679489661923 / 50000000000000000000 : ℝ) ≤ Real.pi := by
    convert Real.pi_gt_d20.le using 1
    norm_num only
  have hq : Real.pi ≤ (314159265358979323847 / 100000000000000000000 : ℝ) := by
    convert Real.pi_lt_d20.le using 1
    norm_num only
  exact
    ⟨hl.1.trans (Real.log_le_log (by norm_num only) hp),
      (Real.log_le_log Real.pi_pos hq).trans hu.2⟩

end PseudoPrime.AnalyticNumberTheory.Gamma
