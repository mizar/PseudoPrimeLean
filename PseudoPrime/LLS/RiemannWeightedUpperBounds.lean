/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.RiemannExplicitFormula
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMassBounds
public import PseudoPrime.Analysis.NumericalLogBounds

/-! # Upper bounds for logarithmically weighted Mangoldt sums

The Riemann explicit formula and a rational zero-mass certificate bound the
arithmetic sum at root cutoffs used in the coset comparison.
-/

@[expose] public section

namespace PseudoPrime.LLS

/-- Under RH, for a real cutoff greater than one, the logarithmically weighted
Mangoldt sum is at most `x + sqrt x / 20`.
Discard the nonnegative trivial-zero series and logarithmic correction, and bound
the zero contribution with mass `1/40`. The remaining constant term is negative.
This bounds the prime-power slices in the coset argument. -/
theorem logWeightedMangoldtSum_le_add_sqrt_twentieth (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1 < x) :
    AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x ≤ x + Real.sqrt x / 20 := by
  have he := (abs_le.mp (abs_logWeightedMangoldtSum_error_le hRH hx)).2
  have ht : 0 ≤ AnalyticNumberTheory.RiemannZeta.riemannZetaLogTrivialZeroSeries x := by
    apply tsum_nonneg
    intro k
    exact
      div_nonneg (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hx).le) _)
        (mul_nonneg (by norm_num only) (sq_nonneg _))
  have hm :=
    mul_le_mul_of_nonneg_right AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_one_fortieth
      (add_nonneg (Real.sqrt_nonneg x) zero_le_one)
  have hl :=
    mul_nonneg (Real.log_nonneg (by nlinarith only [Real.pi_gt_three] : 1 ≤ 2 * Real.pi))
      (Real.log_pos hx).le
  nlinarith only [he, ht, hm, hl, Real.pi_lt_four, Real.pi_pos, sq_nonneg (Real.pi - 4)]

end PseudoPrime.LLS
