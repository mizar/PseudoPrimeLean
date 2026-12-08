/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierBudgetCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import Mathlib.Tactic.NormNum

/-! # The fixed-endpoint witness bound from the mass and pole certificates -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the Appendix A mass and pole bounds give a rejecting prime at
the fixed logarithmic cutoff for every odd composite with `10 ^ 25 ≤ log n`.
The uniform case uses the certified Fourier budget. The nonuniform case uses `1 / 4`. -/
theorem refined_tail_witness_of_mass_pole {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 10 ^ 25 ≤ Real.log n)
    (hMass : (∫ u : ℝ, refinedSplineLinear u ^ 2) * 1.2828550359318288975508 ≤ refinedAppendixMass)
    (hPole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  by_cases hu : UniformKorseltTriple n
  · exact
      uniform_witness_from_factors hn ho hu fun hprod hp hq hr ↦
        refined_ukt_tail_of_fourier_budget hGRH hGRH.riemann hn ho hu hprod hp hq hr hL
          refined_boundary_controls_certified hMass (fun S _ ↦ refined_fourier_budget_certified S)
          refined_correlation_decay hPole
  · have h8 : (8 : ℝ) ≤ Real.log n := (by norm_num only : (8 : ℝ) ≤ 10 ^ 25).trans hL
    have hw : HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) :=
      quarter_nonuniform_log8 hn ho hc hu hGRH h8
    exact hw.mono (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))

/-- The fixed rational coefficient gives a strict upper bound on the rejecting
prime in the preceding tail theorem, by transcendence of `log n`. -/
theorem refined_tail_strict_of_mass_pole {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 10 ^ 25 ≤ Real.log n)
    (hMass : (∫ u : ℝ, refinedSplineLinear u ^ 2) * 1.2828550359318288975508 ≤ refinedAppendixMass)
    (hPole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have he : ((0.2700612758898217516112 : ℚ) : ℝ) = 0.2700612758898217516112 := by norm_num only
  have hw : HasRejectingPrime n (((0.2700612758898217516112 : ℚ) : ℝ) * Real.log n ^ 2) := by
    rw [he]
    exact refined_tail_witness_of_mass_pole hGRH hn ho hc hL hMass hPole
  rw [← he]
  exact HasRejectingPrime.exists_strict_rat hn (by norm_num only) hw

end PseudoPrime.PrimeTestBounds.MillerRabin
