/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixPrimePower
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSignedUKTUpper

/-! # Rejecting prime at the refined UKT tail coefficient -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The refined tail coefficient gives a rejecting prime for a uniform Korselt
triple from the spline certificates. The signed sum is bounded above by the
pair-character formulas and below by the Appendix A zeta formula. -/
theorem refined_ukt_tail_of_spline_certs {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hRH : RiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hL : 10 ^ 25 ≤ Real.log n)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hJ : (∫ u : ℝ, refinedSplineLinear u ^ 2) * 1.2828550359318288975508 ≤ refinedAppendixMass)
    (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2))
    (hAppendix :
      ∀ S : ℝ,
        53 ≤ S →
          ∀ t : ℝ,
            ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ (3800 / 231) / (1 / 4 + t ^ 2))
    (hCorrelation :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  obtain ⟨hX, hS⟩ := refined_appendix_tail_cutoff_gamma hL
  have hS' := (by norm_num only : (53 : ℝ) ≤ 113).trans hS
  apply refined_appendix_ukt_tail_of_bounds hRH hn ho hu hprod hp hq hr hL hcontrols hJ
  · exact fun hpass ↦
      refined_signed_ukt_upper_tail hn ho hu hprod hp hq hr hGRH hRH hX hS hpass hCorrelation hpole
  · exact refined_zeta_prime_power_lower hRH hX hS' hcontrols hsize (hAppendix _ hS')

end PseudoPrime.PrimeTestBounds.MillerRabin
