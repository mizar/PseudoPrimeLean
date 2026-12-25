/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogMoments
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiOptimalReduction
public import PseudoPrime.Analysis.EulerHarmonicBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The five histogram moments in the averaged psi bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The two logarithmic statistics and the lower bound for Euler's
constant supply the remaining three inequalities in the moment check. -/
theorem optimal_moments :
    MomentBounds densityShift densityVariance densityMean densityNeg densityProb := by
  apply density_moments
  · rw [densityShift]
    linarith only [first_log_stat.1, Real.eulerMascheroniConstant_lt_two_thirds]
  · rw [densityShift]
    linarith only [first_log_stat.2, Analysis.gamma_lower_4096]
  · rw [densityVariance]
    linarith only [second_log_stat, pow_le_pow_left₀ (by norm_num only) first_log_stat.1 2,
      pow_le_pow_left₀ (by norm_num only) Real.pi_gt_d6.le 2]

/-- For x ≥ 101 under RH the optimal minimum follows from the first
3500-pair grid and the two averaged estimates for the fixed histogram
on their respective ranges. The triangular estimate handles log x ≤ 43
and the sharp Lee–Nosal margin supplies the other branch everywhere. -/
theorem psi_optimal_of_density (hRH : RiemannHypothesis) {g : Fin 3500 → ℝ}
    (hg : BandData g 21 200 6.612 1.25 15373000) {x : ℝ} (hx : 101 ≤ x)
    (hmid :
      43 ≤ Real.log x →
        Real.log x ≤ 280 →
        |Chebyshev.psi x - x| / Real.sqrt x ≤
          averagedBound (Real.log x) 0.4 (1 / 4) 0.5 (232 / Real.log x) densityShift densityVariance
            densityMean densityNeg densityProb)
    (hhigh :
      280 ≤ Real.log x →
        |Chebyshev.psi x - x| / Real.sqrt x ≤
          averagedBound (Real.log x) 0.38 (2 / 7) (-9.5) 0.4 densityShift densityVariance
            densityMean densityNeg densityProb) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  exact psi_optimal_of_averages hRH hg optimal_moments hx hmid hhigh

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
