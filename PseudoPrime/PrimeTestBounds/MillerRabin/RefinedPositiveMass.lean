/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvature
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveBudgetStream
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv

/-! # Recover the positive mass sum from packed coefficient blocks -/

noncomputable section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Sum the positive coefficients in 62 full windows and a half window. -/
private def packedPositiveCoeffTotal : ℤ :=
  (∑ b ∈ Finset.range 62, refinedCheckedCoeffSum (66557 + b * 8192) 8192) +
    refinedCheckedCoeffSum 574461 4096

/-- Check the scalar total of the packed positive windows. -/
private theorem packed_positive_coeff_total_eq :
    packedPositiveCoeffTotal = 1124097799705520520836201757811081315721 := by
  decide +kernel

/-- The disjoint packed windows cover the entire positive coefficient sum. -/
private theorem positive_coeff_sum_eq :
    (∑ i ∈ Finset.range 512000, refinedSplineConvCoeff (66557 + i)) =
      packedPositiveCoeffTotal := by
  rw [show (512000 : ℕ) = 62 * 8192 + 4096 from rfl, Finset.sum_range_add,
    sum_range_blocks, packedPositiveCoeffTotal]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun b hb ↦ ?_)
    have hh : b + 1 ≤ 62 := Finset.mem_range.mp hb
    have he : (66557 + b * 8192) + 8192 ≤ 578560 := by
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right 8192 hh) 66557).trans (by decide)
    rw [refined_checked_coeff_sum_eq (Nat.le_add_right _ _) he le_rfl]
    exact Finset.sum_congr rfl
      (fun i _ ↦ congrArg refinedSplineConvCoeff (Nat.add_assoc _ _ _).symm)
  · rw [refined_checked_coeff_sum_eq (by decide : 66557 ≤ 574461)
      (by decide : 574461 + 4096 ≤ 578560) (by decide : 4096 ≤ 8192)]
    exact Finset.sum_congr rfl
      (fun i _ ↦ congrArg refinedSplineConvCoeff (Nat.add_assoc _ _ _).symm)

/-- For four nonnegative coefficients, absolute Bernstein mass is a weighted sum. -/
private theorem positive_weights {j : ℕ} (hj : 66557 ≤ j) (he : j + 3 < 578560) :
    refinedPosMassNumerator (refinedSplineControls (j + 3)) =
      refinedSplineConvCoeff j + 11 * refinedSplineConvCoeff (j + 1) +
        11 * refinedSplineConvCoeff (j + 2) + refinedSplineConvCoeff (j + 3) := by
  have hp (k : ℕ) (hk : k ≤ 3) : 0 ≤ refinedSplineConvCoeff (j + k) :=
    refined_positive_coeff_nonneg (hj.trans (Nat.le_add_right _ _))
      ((Nat.add_le_add_left hk _).trans_lt he)
  rw [refined_spline_controls_eq]
  have h (k : ℕ) :
      (if k + 3 < 3 then 0 else refinedSplineConvCoeff (k + 3 - 3)) =
        refinedSplineConvCoeff k := by
    simp only [ite_eq_right (not_lt_of_ge (Nat.le_add_left 3 k)), Nat.add_sub_cancel]
  simp only [Nat.add_right_comm j 3 1, Nat.add_right_comm j 3 2, h]
  exact positive_mass_of_nonneg (hp 0 (by decide)) (hp 1 (by decide))
    (hp 2 (by decide)) (hp 3 (by decide))

public section

/-- The exact positive absolute-mass numerator over all complete positive cells. -/
theorem refined_positive_mass_certified :
    (∑ k ∈ Finset.range 512000, refinedPosMassNumerator (refinedSplineControls (66560 + k))) =
      26977968377985247546105099749196418409666 := by
  have hterm (k : ℕ) (hk : k < 512000) :
      refinedPosMassNumerator (refinedSplineControls (66560 + k)) =
        refinedSplineConvCoeff (66557 + k) + 11 * refinedSplineConvCoeff (66557 + (k + 1)) +
          11 * refinedSplineConvCoeff (66557 + (k + 2)) +
          refinedSplineConvCoeff (66557 + (k + 3)) := by
    rw [show 66560 + k = 66557 + k + 3 from Nat.add_right_comm 66557 3 k]
    have he : 66557 + k + 3 < 578560 := by
      rw [Nat.add_right_comm]
      exact Nat.add_lt_add_left hk 66560
    simpa only [Nat.add_assoc] using positive_weights (Nat.le_add_right 66557 k) he
  rw [Finset.sum_congr rfl (fun k hk ↦ hterm k (Finset.mem_range.mp hk))]
  rw [mass_sum_shifts (fun k ↦ refinedSplineConvCoeff (66557 + k)),
    positive_coeff_sum_eq, packed_positive_coeff_total_eq]
  simp only [Nat.reduceAdd, positive_coeff_66557, positive_coeff_66558, positive_coeff_66559,
    refined_conv_right_zero (by decide : 578556 < 578557),
    refined_conv_right_zero (by decide : 578556 < 578558),
    refined_conv_right_zero (by decide : 578556 < 578559)]
  decide +kernel

/-- Exact curvature and absolute-mass numerators for all 512,000 complete positive cells. -/
theorem refined_positive_budgets_certified :
    (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k),
      ∑ k ∈ Finset.range 512000,
        refinedPosMassNumerator (refinedSplineControls (66560 + k))) =
      (3244573387489638325410718744782, 26977968377985247546105099749196418409666) :=
  congrArg₂ Prod.mk refined_positive_curvature_certified refined_positive_mass_certified

end

end PseudoPrime.PrimeTestBounds.MillerRabin
