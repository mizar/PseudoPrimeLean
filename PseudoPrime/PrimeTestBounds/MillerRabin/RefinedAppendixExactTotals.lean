/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixRationalCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope

/-! # The Appendix A Fourier allowance from exact certificate totals -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exact rational curvature cost of the last negative cell. -/
theorem refined_neg_origin_cost_certified
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedNegCostRat 66559 0 = 10666677068020051233915779 / 6000000000000000000000000000000 := by
  unfold refinedNegCostRat refinedClipControlsRat
  rw [refined_origin_divisions, hcontrols]
  decide +kernel

/-- Exact absolute control mass of the last negative cell. -/
theorem refined_neg_origin_mass_certified
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedNegMassRat 66559 0 =
      50509143828480059785062496079039309 / 1509949440000000000000000000000000000000 := by
  unfold refinedNegMassRat refinedClipControlsRat
  rw [refined_origin_divisions, hcontrols]
  decide +kernel

/-- The reflected slope vanishes at the left boundary of the original support. -/
theorem refined_neg_initial_slope : (refinedNegSlopesRat 0 0).1 = 0 := by
  have h : refinedAppendixDivisions 0 = 1 := by decide +kernel
  unfold refinedNegSlopesRat refinedClipControlsRat
  rw [h, refined_spline_first_controls]
  decide +kernel

/-- Restore the two support boundary terms omitted from the complete negative-parent sums. -/
theorem refined_neg_totals_of_parent_sums {curv jumps mass : ℚ}
    (h : refinedNegBudgetSums 0 66559 = (curv, jumps, mass)) :
    refinedNegCurvatureRat = curv + refinedNegCostRat 66559 0 ∧
      refinedNegJumpsRat = jumps ∧
      ((∑ j ∈ Finset.range 66559,
            ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassRat j k) +
          refinedNegMassRat 66559 0) =
        mass + refinedNegMassRat 66559 0 := by
  have hc := congrArg Prod.fst h
  have hj := congrArg (fun v ↦ v.2.1) h
  have hm := congrArg (fun v ↦ v.2.2) h
  unfold refinedNegBudgetSums at hc hj hm
  simp only [Nat.zero_add, refinedNegParentCostRat, refinedNegParentJumpRat,
    refinedNegParentMassRat] at hc hj hm
  refine ⟨?_, ?_, ?_⟩
  · rw [refinedNegCurvatureRat, hc]
  · unfold refinedNegJumpsRat
    rw [refined_neg_initial_slope, abs_zero, zero_add]
    exact hj
  · rw [hm]

/-- The exact positive and negative totals imply the Appendix A Fourier
budget, after adding the clipped origin cell and the exterior slope. -/
theorem refined_fourier_budget_of_exact_totals (S : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hPosCurv :
      (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k)) = 3244573387489638325410718744782)
    (hNeg :
      refinedNegBudgetSums 0 66559 =
        refinedNegDecode
          (31875487701159674977690302320929900, 471010711936435051038029830314264,
            465368468606961404911937456186284335171243195512))
    (hPosMass :
      (∑ j ∈ Finset.range 512001, refinedPosMassRat (66559 + j)) =
        (26978220923704389946404025061676813606211 : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2)) :
    refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231 := by
  unfold refinedNegDecode at hNeg
  dsimp only at hNeg
  obtain ⟨hc, hj, hm⟩ := refined_neg_totals_of_parent_sums hNeg
  refine refined_fourier_budget_of_rational hcontrols hPosCurv.le ?_ ?_ ?_
  · rw [hc, refined_neg_origin_cost_certified hcontrols]
    decide +kernel
  · rw [hj]
    decide +kernel
  · rw [refinedEnvelopeMassRat, hm, refined_neg_origin_mass_certified hcontrols, hPosMass]
    decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
