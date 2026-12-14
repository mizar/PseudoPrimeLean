/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedUKTFourierBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvatureBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCurvatureBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixSlopeJumps
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvatureBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCosineDerivativeBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCurvatureBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds

/-! # Finite cell bounds for the Appendix A Fourier estimate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The curve's derivative budget decomposes into the positive model
cost, the negative curvature cost, the negative jump sum,
and the remaining jump at the origin. -/
theorem refined_derivative_budget_decomp (S : ℝ) :
    refinedRefDerivativeBudget S =
      (|refinedTailRefSlope S 0| +
          (∫ x in (0 : ℝ)..refinedPosNode S 0, |refinedTailRefCurvature S x|) +
          (∑ k ∈ Finset.range 512000,
            ∫ x in refinedPosNode S k..refinedPosNode S (k + 1),
              |refinedPosRefCurvature S (578559 - k) x|) +
          (∫ x in refinedPosNode S 512000..S, |refinedPosRefCurvature S 66559 x|)) +
        ((∑ k ∈ Finset.range 66559, refinedNegParentCurv S (66558 - k)) +
          (∫ x in S..S - refinedNegNode 66559 0, |refinedNegRefCurvature S 66559 0 x|)) +
        refinedNegJumpSum +
        |refinedPosRefSlope S 66559 S - refinedNegRefSlope S 66559 0 S| := by
  have h := refined_neg_grid_jumps_eq S
  dsimp only at h
  rw [← h]
  simp only [refinedRefDerivativeBudget, refinedNegParentBudget, Finset.sum_add_distrib,
    refinedNegParentCurv]
  have hsplit (j : ℕ) : refinedAppendixDivisions j - 1 + 1 = refinedAppendixDivisions j :=
    Nat.sub_add_cancel (refined_divisions_pos j)
  simp only [hsplit, Nat.sub_zero]
  ring

/-- Numerical upper bounds on the positive curvature, negative curvature,
negative slope jumps, and absolute envelope mass imply the Fourier budget. -/
theorem refined_fourier_budget_of_cell_bounds (S : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hp :
      (∑ k ∈ Finset.range 512000, refinedPosCost (578559 - k)) +
          (2 * 10240 * (155 / 10 ^ 8)) * refinedPosCost 66559 ≤
        1623 / 1000)
    (hn :
      (∑ j ∈ Finset.range 66559,
            ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k) +
          refinedNegCost 66559 0 ≤
        325 / 1000)
    (hj : refinedNegJumpSum ≤ 5 / 1000)
    (hm :
      ((∑ j ∈ Finset.range 66559,
              ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassCost j k) +
            refinedNegMassCost 66559 0) +
          (∑ k ∈ Finset.range 512001, refinedPosMassCost (66559 + k)) ≤
        10951 / 1000) :
    refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231 := by
  rw [refined_derivative_budget_decomp]
  unfold refinedRefMassBudget
  have hpos := refined_pos_model_budget_le S
  have hneg := (refined_neg_model_budget_le S).trans hn
  have ho := refined_origin_models_jump_lt S hcontrols
  obtain ⟨hJpos, hJbound⟩ := refined_appendix_jump_bounds hcontrols
  rw [abs_of_pos hJpos] at hpos ⊢
  linarith only [hp, hm, hpos, hneg, hj, ho, hJbound]

/-- The certified controls determine the exact integer curvature cost of
the short positive cell crossing the origin. -/
theorem refined_origin_pos_cost_eq
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedPosCostInt 66559 = 10666677068020051233915779 := by
  unfold refinedPosCostInt
  rw [hcontrols]
  decide +kernel

/-- The full positive curvature sum can be certified in ascending cell
order. This matches the order of the integer convolution blocks. -/
theorem refined_pos_cost_forward :
    (∑ k ∈ Finset.range 512000, refinedPosCostInt (578559 - k)) =
      ∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k) := by
  let f (k : ℕ) := refinedPosCostInt (66560 + k)
  rw [← Finset.sum_range_reflect f 512000]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  unfold f
  congr 1
  exact Nat.add_sub_assoc (show k ≤ 511999 from Nat.le_of_lt_succ hk') 66560

/-- An integer bound for the full positive cells and the certified
origin controls imply the real curvature allowance of 1.623. -/
theorem refined_pos_cost_of_integer
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hsum :
      (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k)) ≤
        3244573387489638325410718744782) :
    (∑ k ∈ Finset.range 512000, refinedPosCost (578559 - k)) +
        (2 * 10240 * (155 / 10 ^ 8)) * refinedPosCost 66559 ≤
      1623 / 1000 := by
  rw [← refined_pos_cost_forward] at hsum
  have hsumR :
    ((∑ k ∈ Finset.range 512000, refinedPosCostInt (578559 - k) : ℤ) : ℝ) ≤
      3244573387489638325410718744782 := by
    exact_mod_cast hsum
  simp only [refined_pos_cost_cast]
  rw [← Finset.mul_sum, ← Int.cast_sum, refined_origin_pos_cost_eq hcontrols]
  linarith only [hsumR]

/-- Under RH, the Appendix A Fourier budget bounds the absolute value of
the halved multiplicity-weighted zeta zero sum by 0.38. -/
theorem refined_zeta_zero_of_budgets (hRH : RiemannHypothesis) {S : ℝ} (hS : 53 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hbudget : refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231) :
    |refinedAppendixZetaZeroTerm S| ≤ 0.38 := by
  have h :=
    abs_refined_zeta_zero_term_le hRH (by norm_num only : (0 : ℝ) ≤ 3800 / 231)
      (refined_angular_fourier_of_budgets hS hcontrols hbudget)
  exact h.trans (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
