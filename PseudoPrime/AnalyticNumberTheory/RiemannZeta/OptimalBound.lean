/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpGrids
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstSpan111
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdSpan346
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortIntervals
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpan464
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthSpan111
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastSpan63

/-! # Sharp simultaneous bounds for the normalized Chebyshev psi error -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All five grids meet the phase and mass bounds needed for the comparison.
The first and third share a prefix of the 5500 verified centers. The fourth and
last require only the shorter prefixes certified in their own modules. -/
private theorem checked_grids : ChirpGrids := by
  have hc : CertifiedCenters 3500 := fun i hi =>
    short_all_certified i (hi.trans_le (by decide : 3500 ≤ 5500))
  exact
    ⟨first_band_of_centers hc, second_band_of_centers short_all_certified, third_band_of_centers hc,
      fourth_chirp_band, last_chirp_band⟩

/-- Under RH, every real x ≥ 101 satisfies both sharp bounds. The endpoint
checks and all five rotation grids supply the two window estimates. -/
theorem psi_sinc_optimal_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  exact psi_optimal_of_chirp hRH checked_grids hx

/-- Under RH the constant forced by the left limit at 223 is the least
admissible additive constant in the logarithmic bound for all real x ≥ 101.
Membership follows from the simultaneous estimate and necessity is unconditional. -/
theorem psiSincOptimal_isLeast (hRH : RiemannHypothesis) :
    IsLeast
      {b : ℝ | ∀ x : ℝ, 101 ≤ x → |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound b (Real.log x)}
      psiSincOptimal := by
  exact
    ⟨fun _ hx ↦ (psi_sinc_optimal_of_RH hRH hx).trans (min_le_right _ _), fun _ hb ↦
      psiSincOptimal_le hb⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
