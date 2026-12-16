/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiAllowance
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincLogComparison
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiPiecewiseMillion

/-! # The two simultaneous global psi bounds under RH -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- From a million onward, RH gives the logarithmic psi bound with
constant 8.1 and a margin of 0.001. Compare the three estimates for the
sinc main term before discarding the larger early savings. -/
theorem psi_log_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound (81 / 10) (Real.log x) - 1 / 1000 := by
  have h := sinc_gap_13815 (sinc_log_range hx).1
  rcases le_total (Real.log x) (157 / 10) with ha | ha
  · linarith only [psi_sinc_early hRH hx ha, h]
  rcases le_total (Real.log x) 18 with hb | hb
  · linarith only [psi_sinc_middle hRH hx ha hb, h]
  · linarith only [psi_sinc_high hRH hx hb, sinc_gap_18 hb]

/-- The first phase band stays at least 0.076 below the Lee–Nosal
coefficient from one million up to log height 15.7. -/
theorem psi_margin_early (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x)
    (hu : Real.log x ≤ 157 / 10) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) - 76 / 1000 := by
  have hl := (sinc_log_range hx).1
  linarith only [psi_sinc_early hRH hx hu, sinc_gap_13815 hl, lee_gap_13815 hl]

/-- At log height 15 and above, retain a margin of 0.101 relative to
Lee–Nosal. Before 15.7 the early sinc estimate gives 0.200, and later
the gap to the logarithmic bound supplies the improvement. -/
theorem psi_margin_from15 (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x)
    (hl : 15 ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) - 101 / 1000 := by
  rcases le_total (Real.log x) (157 / 10) with h | h
  · linarith only [psi_sinc_early hRH hx h, sinc_gap_13815 (sinc_log_range hx).1, lee_gap_15 hl]
  · linarith only [psi_log_high hRH hx, lee_gap_157 h]

/-- Under RH the normalized absolute psi error for every real x ≥ 101 is
bounded by the minimum of the Lee–Nosal coefficient minus 0.0299 and
the logarithmic bound with constant 8.1. Use the unconditional certificate
through one million and the two-sided sinc differences above it. -/
theorem psi_sinc_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - 299 / 10000) (sincLogBound (81 / 10) (Real.log x)) := by
  rcases le_total x 1000000 with h | h
  · have he := Arithmetic.psi_normalized_margin_million hx h
    exact le_min he (he.trans ((sub_le_self _ (by norm_num only)).trans (lee_le_sinc_million hx h)))
  apply le_min _ ((psi_log_high hRH h).trans (sub_le_self _ (by norm_num only)))
  rcases le_total (Real.log x) 15 with hl | hl
  · linarith only [psi_margin_early hRH h (by linarith only [hl])]
  · linarith only [psi_margin_from15 hRH h hl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
