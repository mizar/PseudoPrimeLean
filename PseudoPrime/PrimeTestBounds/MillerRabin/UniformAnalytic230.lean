/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply11539
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Certificates
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefixAnalyticCell

/-! # Uniform Korselt analytic cell at coefficient 0.230 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The analytic gap is positive at the left endpoint. -/
private theorem left_pos : 0 < uniformAnalyticGap 0.81 2.08514414057075 62.34580980306535 := by
  let r : ℝ := 62.34580980306535
  have hlog : Real.log (r ^ 2) ≤ (8265394 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 388700000 / 100000) (j := 12) (n := 32) (lo :=
          6) (hi := 8265394 / 1000000) (by decide +kernel)).2
    have hu : Real.log (388700000 / 100000 : ℝ) ≤ 8265394 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (388700000 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 132805573 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 8279870923 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 1048624335 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The analytic gap is positive at the right endpoint. -/
private theorem right_pos : 0 < uniformAnalyticGap 0.81 2.08514414057075 91.12079894294168 := by
  let r : ℝ := 91.12079894294168
  have hlog : Real.log (r ^ 2) ≤ (9024374 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 830300001 / 100000) (j := 14) (n := 32) (lo :=
          6) (hi := 9024374 / 1000000) (by decide +kernel)).2
    have hu : Real.log (830300001 / 100000 : ℝ) ≤ 9024374 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (830300001 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 58509471 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 5331429591 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 558515101 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Under GRH, the analytic cell supplies a prime rejection at coefficient
`23 / 100` for uniform Korselt inputs with log in `[130, 190]`. -/
public theorem uniform_analytic_230 : BoundOn UniformKorseltTriple (23 / 100) 130 190 := by
  apply
    uniform_bound_of_gap_cell (r₀ := 62.34580980306535) (r₁ := 91.12079894294168) (τ :=
      2.08514414057075) (η := 0.81) (cap := 11539)
  case hpsi =>
    intro x h₁ h₂
    simpa only [show (0.81 : ℝ) = 81 / 100 by norm_num only] using (psi81_before11539 h₁ h₂)
  case hgap =>
    intro r hr
    have hc :=
      uniform_analytic_gap_concave_25 (η := 0.81) (τ := 2.08514414057075) (by norm_num only)
        (by norm_num only)
    exact
      (lt_min left_pos right_pos).trans_le
        (hc.min_le_of_mem_Icc (by norm_num only [Set.mem_Ici]) (by norm_num only [Set.mem_Ici]) hr)
  all_goals norm_num only [Rat.cast_ofNat, Rat.cast_div]

end PseudoPrime.PrimeTestBounds.MillerRabin
