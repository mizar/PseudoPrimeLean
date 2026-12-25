/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalAverages
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiSincOptimalTriangle

/-! # Reduction of the optimal two-term psi bound to the remaining estimates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For x ≥ 101 under RH the optimal minimum follows from the first
3500-pair grid, the five moment bounds and the two averaged estimates
on their respective ranges. The triangular estimate handles log x ≤ 43
and the sharp Lee–Nosal margin supplies the other branch everywhere. -/
theorem psi_optimal_of_averages (hRH : RiemannHypothesis) {g : Fin 3500 → ℝ}
    (hg : BandData g 21 200 6.612 1.25 15373000) {c v M S P : ℝ} (hm : MomentBounds c v M S P)
    {x : ℝ} (hx : 101 ≤ x)
    (hmid :
      43 ≤ Real.log x →
        Real.log x ≤ 280 →
        |Chebyshev.psi x - x| / Real.sqrt x ≤
          averagedBound (Real.log x) 0.4 (1 / 4) 0.5 (232 / Real.log x) c v M S P)
    (hhigh :
      280 ≤ Real.log x →
        |Chebyshev.psi x - x| / Real.sqrt x ≤
          averagedBound (Real.log x) 0.38 (2 / 7) (-9.5) 0.4 c v M S P) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  refine le_min (psi_optimal_of_RH hRH hx) ?_
  rcases le_total (Real.log x) 43 with hu | hl
  · exact psi_sinc_optimal_of_first_grid hRH hg hx hu
  · exact optimal_of_averages hm hl (hmid hl) hhigh

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
