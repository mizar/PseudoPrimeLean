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

/-- With just one subcell the integer numerators stay on their original
scale. Specialize the integer identity before evaluating the controls to
avoid rational clipping and rescaling by powers of 128. -/
private theorem unsplit_neg_cell (j : ℕ) (h : refinedAppendixDivisions j = 1) :
    let v := refinedNegIntNumerators (refinedSplineControls j) 1 0
    let D : ℚ := 6 * (10 ^ 15) ^ 2
    (refinedNegCostRat j 0, refinedNegSlopesRat j 0, refinedNegMassRat j 0) =
      ((v.1 : ℚ) / D, ((v.2.1.1 : ℚ) / D, (v.2.1.2 : ℚ) / D),
        (v.2.2 : ℚ) / (72 * 10240 ^ 2 * (10 ^ 15) ^ 2)) := by
  have he := refined_neg_int_numerators_eq (refinedSplineControls j) j 0 (refined_divisions_pos j)
  simp only [h, Nat.cast_one, one_pow, mul_one] at he
  exact he

/-- Both origin numerators use the same four clipped controls. The mass
numerator retains a factor of five for the final cancellation. -/
private theorem origin_numerators :
    let v :=
      refinedNegIntNumerators
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)
        1 0
    (v.1, v.2.2) = (10666677068020051233915779, 5 * 50509143828480059785062496079039309) := by
  decide +kernel

/-- Exact rational curvature cost of the last negative cell. -/
theorem refined_neg_origin_cost_certified
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedNegCostRat 66559 0 = 10666677068020051233915779 / 6000000000000000000000000000000 := by
  have h := congrArg Prod.fst (unsplit_neg_cell 66559 refined_origin_divisions)
  have hc := congrArg Prod.fst origin_numerators
  dsimp only at h hc
  rw [h, hcontrols, hc]
  norm_num only [Int.cast_ofNat]

/-- Exact absolute control mass of the last negative cell. -/
theorem refined_neg_origin_mass_certified
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedNegMassRat 66559 0 =
      50509143828480059785062496079039309 / 1509949440000000000000000000000000000000 := by
  have h := congrArg (fun v ↦ v.2.2) (unsplit_neg_cell 66559 refined_origin_divisions)
  have hm := congrArg Prod.snd origin_numerators
  dsimp only at h hm
  rw [h, hcontrols, hm]
  norm_num only [Int.cast_mul, Int.cast_ofNat]

/-- The reflected slope vanishes at the left boundary of the original support. -/
theorem refined_neg_initial_slope : (refinedNegSlopesRat 0 0).1 = 0 := by
  have h₀ : refinedAppendixDivisions 0 = 1 := by decide +kernel
  have h := congrArg (fun v ↦ v.2.1.1) (unsplit_neg_cell 0 h₀)
  have hz : (refinedNegIntNumerators (0, 0, 0, 754651876 ^ 2) 1 0).2.1.1 = 0 := by decide +kernel
  dsimp only at h
  rw [h, refined_spline_first_controls, hz, Int.cast_zero, zero_div]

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
