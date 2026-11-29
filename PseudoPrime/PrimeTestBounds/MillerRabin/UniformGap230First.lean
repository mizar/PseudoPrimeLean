/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Certificates
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

/-! # Gap certification for the first coefficient-0.23 analytic cell -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified lower bound at the left endpoint of the first coefficient-0.23 radius cell. -/
private theorem gap230_left :
    (1.7286 : ℝ) < uniformAnalyticGap 0.81 2.08514414057075 25.41790707355741 := by
  let r : ℝ := 25.41790707355741
  have hl : Real.log (r ^ 2) ≤ 6.47090789 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 64607001 / 100000) (j := 10) (n := 24) (lo :=
          6) (hi := 6.47090789) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at h
    have hh :=
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (64607001 : ℝ) / 100000 by norm_num only [r])).trans
        h
    norm_num only at hh ⊢
    exact hh
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 0.000922354900 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 0.023444331110 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 0.004650160606 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Certified lower bound at the right endpoint of the first coefficient-0.23 radius cell. -/
private theorem gap230_right :
    (1.59309 : ℝ) < uniformAnalyticGap 0.81 2.08514414057075 69.77934866420007 := by
  let r : ℝ := 69.77934866420007
  have hl : Real.log (r ^ 2) ≤ 8.49067623 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 486915751 / 100000) (j := 13) (n := 24) (lo :=
          6) (hi := 8.49067623) (by decide +kernel)).2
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
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.08514414057075) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hl hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The first coefficient-0.23 radius cell has a positive central gap before
adding the nonnegative Gamma and finite reflected corrections. -/
public theorem uniform_gap_230_first {r : ℝ}
    (hr : r ∈ Set.Icc 25.41790707355741 69.77934866420007) :
    (1.59309 : ℝ) < uniformAnalyticGap 0.81 2.08514414057075 r := by
  have h :=
    uniform_analytic_gap_concave_25 (η := 0.81) (τ := 2.08514414057075) (by norm_num only)
      (by norm_num only)
  exact
    (lt_min gap230_left_lower gap230_right).trans_le
      (h.min_le_of_mem_Icc (by norm_num only [Set.mem_Ici]) (by norm_num only [Set.mem_Ici]) hr)
where gap230_left_lower := (show (1.59309 : ℝ) < 1.7286 by norm_num only).trans gap230_left

/-- Logarithms from 53 to 120 inherit the strictly positive central gap
at radius `√(23/100) * L`, together with the certified conductor slope. -/
public theorem uniform_gap_230_log {L : ℝ} (hL : L ∈ Set.Icc 53 120) :
    let r := Real.sqrt (23 / 100) * L
    (1.59309 : ℝ) < uniformAnalyticGap 0.81 2.08514414057075 r ∧ L ≤ 2.08514414057075 * r := by
  obtain ⟨hr, hτ⟩ := radius_230_first hL
  exact ⟨uniform_gap_230_first hr, hτ⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
