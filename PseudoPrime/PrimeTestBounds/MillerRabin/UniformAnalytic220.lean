/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Certificates
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefixAnalyticCell

/-! # Uniform Korselt analytic cell at coefficient 0.220 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The analytic gap is positive at the left endpoint. -/
private theorem left_pos : 0 < uniformAnalyticGap 0.81 2.13200716355611 25.79728667902886 := by
  let r : ℝ := 25.79728667902886
  have hlog : Real.log (r ^ 2) ≤ (6500540 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 66550000 / 100000) (j := 10) (n := 32) (lo :=
          6) (hi := 6500540 / 1000000) (by decide +kernel)).2
    have hu : Real.log (66550000 / 100000 : ℝ) ≤ 6500540 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (66550000 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 893305681 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 23044862720 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 4537191507 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.13200716355611) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The analytic gap is positive at the right endpoint. -/
private theorem right_pos : 0 < uniformAnalyticGap 0.81 2.13200716355611 42.21374183841087 := by
  let r : ℝ := 42.21374183841087
  have hlog : Real.log (r ^ 2) ≤ (7485493 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 178200001 / 100000) (j := 11) (n := 32) (lo :=
          6) (hi := 7485493 / 1000000) (by decide +kernel)).2
    have hu : Real.log (178200001 / 100000 : ℝ) ≤ 7485493 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (178200001 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 308332771 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 13015879948 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 2003302853 / 1000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 0.81) (τ := 2.13200716355611) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Under GRH, the analytic cell supplies a prime rejection at coefficient
`11 / 50` for uniform Korselt inputs with log in `[55, 90]`. -/
public theorem uniform_analytic_220 : BoundOn UniformKorseltTriple (11 / 50) 55 90 := by
  apply
    uniform_bound_of_gap_cell (r₀ := 25.79728667902886) (r₁ := 42.21374183841087) (τ :=
      2.13200716355611) (η := 0.81) (cap := 2657)
  case hpsi =>
    intro x h₁ h₂
    simpa only [show (0.81 : ℝ) = 81 / 100 by norm_num only] using (psi81_before2657 h₁ h₂)
  case hgap =>
    intro r hr
    have hc :=
      uniform_analytic_gap_concave_25 (η := 0.81) (τ := 2.13200716355611) (by norm_num only)
        (by norm_num only)
    exact
      (lt_min left_pos right_pos).trans_le
        (hc.min_le_of_mem_Icc (by norm_num only [Set.mem_Ici]) (by norm_num only [Set.mem_Ici]) hr)
  all_goals norm_num only [Rat.cast_ofNat, Rat.cast_div]

end PseudoPrime.PrimeTestBounds.MillerRabin
