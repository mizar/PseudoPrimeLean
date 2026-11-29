/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegratedCompare194
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiSign100RH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiSimpleMain

/-! # RH supply for the elementary integrated ψ comparison -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The existing integrated envelope lies below the elementary expression
once the certified residual bound applies. -/
public theorem integrated_envelope_le_simple {L : ℝ} (hL : (97 / 5 : ℝ) ≤ L) :
    integratedPsiEnvelope L ≤ simpleIntegratedPsiLog L := by
  have h := integrated_envelope_remainder_le hL
  unfold simpleIntegratedPsiLog
  linarith only [h]

/-- The elementary comparison exceeds the integrated envelope by at most
`9/2000`. The integrated residual is nonnegative at the canonical scale. -/
public theorem simple_integrated_gap_bounds {L : ℝ} (hL : (97 / 5 : ℝ) ≤ L) :
    0 ≤ simpleIntegratedPsiLog L - integratedPsiEnvelope L ∧
      simpleIntegratedPsiLog L - integratedPsiEnvelope L ≤ 9 / 2000 := by
  refine ⟨sub_nonneg.mpr (integrated_envelope_le_simple hL), ?_⟩
  let s := Real.exp (L / 2)
  let q := 5 * L / (6 * Real.pi)
  let δ := q / s
  let T := 2 / δ
  let a := L / 2 - Real.log (5 * L / 6)
  let r :=
    ((29 / 27 : ℝ) * (16 + (7 / 5 : ℝ) * Real.log T) +
        (7 / 5 : ℝ) * (37 / 162 + 2 * Real.log 3 / 27) +
        1 / 10) /
      T ^ 2
  obtain ⟨hq, _, _, _, hT⟩ := integrated_scale_conditions hL
  change 4000 ≤ T at hT
  have hs : 0 < s := Real.exp_pos _
  have hδ : 0 ≤ δ := div_nonneg hq.le hs.le
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  have hm : 0 ≤ (a ^ 2 + 2 * a + 2) / (2 * Real.pi) - 317 / 10000 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hp).2
    nlinarith only [sq_nonneg (a + 1), Real.pi_lt_four]
  have hl := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 4000).trans hT)
  have hl3 := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 3)
  have hr : 0 ≤ r := div_nonneg (by linarith only [hl, hl3]) (sq_nonneg T)
  have hc :=
    div_nonneg (Real.log_nonneg (by linarith only [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)) hs.le
  have hw := one_div_nonneg.mpr (mul_nonneg hq.le (Real.exp_pos L).le)
  have hmul := mul_nonneg hδ (add_nonneg hm hr)
  change
    q / 2 + (a ^ 2 + 2 * a + 2) / (2 * Real.pi) - 317 / 10000 + 9 / 2000 -
        (q / 2 + (1 + δ) * ((a ^ 2 + 2 * a + 2) / (2 * Real.pi) - 317 / 10000 + r) +
          Real.log (2 * Real.pi) / s +
          1 / (q * Real.exp L)) ≤
      9 / 2000
  linarith only [hmul, hr, hc, hw]

/-- Under RH, the normalized Chebyshev ψ error is bounded by the elementary
comparison formula for positive inputs with logarithm at least `97/5`. -/
public theorem psi_error_le_simple (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ simpleIntegratedPsiLog (Real.log x) := by
  exact (psi_integrated_of_RH hRH hx hL).1.trans (integrated_envelope_le_simple hL)

/-- Under RH the elementary bound retains the existing Lee–Nosal target
with strict margin `1/200` from logarithmic height `97/5`. -/
public theorem psi_error_lt_leeNosal_194 (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x < leeNosalPsiLog (Real.log x) - 1 / 200 := by
  exact (psi_error_le_simple hRH hx hL).trans_lt (simpleIntegratedPsiLog_lt_target hL)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
