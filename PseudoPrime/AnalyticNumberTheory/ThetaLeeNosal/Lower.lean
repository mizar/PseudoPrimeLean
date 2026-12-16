/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaFinitePrefix
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaMiddleSinc
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevThetaHighRH
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Global lower Lee–Nosal bound for theta -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Up to log height 22 the Lee–Nosal bound with margin 0.035 implies
the logarithmic bound with constant 9.25. Bound log L by log 22. -/
theorem theta_log_comparison {L : ℝ} (hl : 0 < L) (hu : L ≤ 22) :
    RiemannZeta.leeNosalPsiLog L - 35 / 1000 ≤ RiemannZeta.sincLogBound (37 / 4) L := by
  have hb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 22 4 18 3 (309105 / 100000) = true from by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hb
  have ht := mul_le_mul_of_nonneg_left ((Real.log_le_log hl hu).trans hb) hl.le
  unfold RiemannZeta.leeNosalPsiLog RiemannZeta.sincLogBound
  rw [sub_le_comm, ← sub_div]
  apply (div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).2
  linarith only [ht, hu, Real.pi_gt_d4]

/-- Under RH both lower estimates hold from 2657. Use the finite sieve
through 42488128, the shared phase band through log height 22, and the
prime-power comparison above that height. -/
theorem theta_lower_sinc_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2657 ≤ x) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      min (RiemannZeta.leeNosalPsiLog (Real.log x) - 35 / 1000)
        (RiemannZeta.sincLogBound (37 / 4) (Real.log x)) := by
  have hp : 0 < x := by linarith only [hx]
  have hc :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 42488128 25 12 (35 / 2) 18 = true from by
        decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hc
  rcases le_total (Real.log x) 22 with hu | hu
  · have he := theta_log_comparison (Real.log_pos (by linarith only [hx] : 1 < x)) hu
    rw [min_eq_left he]
    rcases le_total x 42488128 with h | h
    · exact theta_lower_margin_finite hx h
    have hl := hc.1.trans (Real.log_le_log (by norm_num only) h)
    simpa only [Real.exp_log hp, RiemannZeta.leeNosalPsiLog] using middleTheta_le hRH hl hu
  have hh : 42488128 ≤ x :=
    (Real.log_le_log_iff (by norm_num only) hp).mp (by linarith only [hc.2, hu])
  exact Arithmetic.theta_lower_sinc_high hRH (by linarith only [hh]) hu

/-- Under RH, the lower Lee–Nosal estimate for theta holds for every real x at least 2657.
Drop the margin from the first simultaneous estimate. -/
theorem theta_lower_lee_nosal_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2657 ≤ x) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact
    ((theta_lower_sinc_of_RH hRH hx).trans (min_le_left _ _)).trans
      (sub_le_self _ (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
