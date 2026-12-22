/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideInterpolation
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideRoots
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideChecks

/-! # Uniform sinc bound with second coefficient 6.598 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH and for every real x ≥ 101, the normalized psi error
satisfies the sharp uniform shift and the bound with coefficient 6.598.
Combine the original and additional sign tests with the enlarged grid. -/
theorem psi_sinc_6598_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.598 (Real.log x)) := by
  exact
    psi_6598_of_grids hRH hx (wide_roots_of_signs extra_signs) (prefix_checked prefix_batches)
      (upper_checked prefix_batches upper_batches)

/-- For every x ≥ 101 the new minimum is at most the old minimum.
The first branch is unchanged, while the second loses 0.051 L/(8π). -/
theorem psi_6598_le_6649 {x : ℝ} (hx : 101 ≤ x) :
    min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.598 (Real.log x)) ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  apply min_le_min le_rfl
  unfold sincLogBound
  exact
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only) (Real.log_nonneg (by linarith only [hx])))
      (mul_pos (by norm_num only) Real.pi_pos).le

/-- Both branches improve strictly over the initial 8.1 and 0.0299
statement. Apply the intermediate comparison at the same x. -/
theorem psi_6598_lt_sinc {x : ℝ} (hx : 101 ≤ x) :
    min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.598 (Real.log x)) <
      min (leeNosalPsiLog (Real.log x) - 299 / 10000) (sincLogBound (81 / 10) (Real.log x)) := by
  exact (psi_6598_le_6649 hx).trans_lt (psi_6649_lt_sinc hx)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
