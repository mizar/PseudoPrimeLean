/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedUKTTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCosineDerivativeBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGainCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixCosine
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedWeightedSplineHeights

/-! # Appendix A Fourier budgets and the refined UKT tail -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Absolute mass and derivative budgets give inverse-square decay of the
Appendix A test's angular Fourier transform at every real frequency. -/
theorem refined_angular_fourier_of_budgets {S : ℝ} (hS : 53 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hbudget : refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231) :
    ∀ t : ℝ,
      ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ (3800 / 231) / (1 / 4 + t ^ 2) :=
  refined_angular_fourier_of_cos_bounds (by linarith only [hS]) hcontrols hbudget
    (fun t ↦
      ⟨refined_reflected_cos_le_mass_budget hS hcontrols t,
        refined_cosine_sq_le_derivative_budget hS t hcontrols⟩)

/-- The boundary controls and scalar Appendix A budget supply the zeta-side
pointwise and Fourier bounds for the refined UKT rejecting-prime theorem. -/
theorem refined_ukt_tail_of_fourier_budget {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hRH : RiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hL : 10 ^ 25 ≤ Real.log n)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hJ : (∫ u : ℝ, refinedSplineLinear u ^ 2) * 1.2828550359318288975508 ≤ refinedAppendixMass)
    (hbudget :
      ∀ S : ℝ, 53 ≤ S → refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231)
    (hCorrelation :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  exact
    refined_ukt_tail_of_spline_certs hGRH hRH hn ho hu hprod hp hq hr hL hcontrols hJ
      (refined_remainder_certified_of_boundary hcontrols)
      (fun S hS ↦ refined_angular_fourier_of_budgets hS hcontrols (hbudget S hS)) hCorrelation hpole

/-- Use the certified boundary and correlation decay in the UKT tail argument.
The fixed-point base mass combines with the certified refinement gain to bound
the translated mass. The Fourier allowance and the pole bound are the other inputs. -/
theorem refined_ukt_tail_of_numeric_bounds {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hRH : RiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hL : 10 ^ 25 ≤ Real.log n)
    (hI :
      51723523545312997465139082311149135573165037202879513383892016714214039770393059 ≤
        refinedMassFixedInterval.lower)
    (hbudget :
      ∀ S : ℝ, 53 ≤ S → refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231)
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  have hcontrols := refined_boundary_controls_certified
  have hJ :=
    (refined_appendix_mass_of_numeric_bounds hI refined_spline_mass_gain_certified hcontrols).le
  rw [mul_comm] at hJ
  exact
    refined_ukt_tail_of_fourier_budget hGRH hRH hn ho hu hprod hp hq hr hL hcontrols hJ hbudget
      refined_correlation_decay hpole

end PseudoPrime.PrimeTestBounds.MillerRabin
