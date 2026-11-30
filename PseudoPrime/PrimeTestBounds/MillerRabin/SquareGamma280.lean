/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.GammaRadiusLogs

/-! # The shared first-pole Gamma estimate through radius 280 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Gamma correction is at least 0.0301 throughout the final six radius cells. -/
public theorem square_gamma280 {r : ℝ} (hr : r ∈ Set.Icc (2779 / 10 : ℝ) 280) :
    (301 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have hlo :=
    (Analysis.rationalLogIntervalCheck_sound (N := 7722841 / 100) (j := 16) (n := 32) (lo :=
        562726133 / 50000000) (hi := 12) (by decide +kernel)).1
  have hhi :=
    (Analysis.rationalLogIntervalCheck_sound (N := 78400) (j := 16) (n := 32) (lo := 0) (hi :=
        563478961 / 50000000) (by decide +kernel)).2
  have he :=
    (Analysis.rationalLogIntervalCheck_sound (N := 20000000000 / 19224739) (j := 10) (n := 32)
        (lo := 694728961 / 100000000) (hi := 8) (by decide +kernel)).1
  have hf :=
    (Analysis.rationalLogIntervalCheck_sound (N := 1000000000000 / 319062631) (j := 12) (n := 32)
        (lo := 0) (hi := 20125307857 / 2500000000) (by decide +kernel)).2
  simp only [Rat.cast_div, Rat.cast_ofNat] at hlo hhi he hf
  apply
    gamma_on_radius_of_logs (z₀ := 693976133 / 50000000) (z₁ := 694728961 / 50000000) (E :=
      19224739 / 20000000000) (F := 319062631 / 1000000000000) (by norm_num only) hr
      (by norm_num only) (by linarith only [hlo]) (by linarith only [hhi]) (by norm_num only)
      (by norm_num only)
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

end PseudoPrime.PrimeTestBounds.MillerRabin
