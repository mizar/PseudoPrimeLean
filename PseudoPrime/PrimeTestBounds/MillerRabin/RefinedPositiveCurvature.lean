/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveBudgetStream
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv

/-! # Determine the full positive curvature from the slope at five endpoints -/

public section
noncomputable section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first forward difference of the integer convolution coefficients. -/
def refinedConvSlope (j : ℕ) : ℤ :=
  refinedSplineConvCoeff (j + 1) - refinedSplineConvCoeff j

/-- A difference of slopes is the second forward difference of the convolution. -/
theorem refined_conv_slope_sub (j : ℕ) :
    refinedConvSlope (j + 1) - refinedConvSlope j =
      refinedSplineConvCoeff j - 2 * refinedSplineConvCoeff (j + 1) +
        refinedSplineConvCoeff (j + 2) := by
  unfold refinedConvSlope
  ring

/-- The curvature numerator of a positive cell is the sum of its two absolute slope changes. -/
theorem refined_pos_cost_slopes (j : ℕ) :
    refinedPosCostInt (j + 3) =
      |refinedConvSlope (j + 1) - refinedConvSlope j| +
      |refinedConvSlope (j + 2) - refinedConvSlope (j + 1)| := by
  rw [refined_conv_slope_sub j, refined_conv_slope_sub (j + 1), refined_pos_cost_conv]

/-- The sum of absolute slope changes depends only on the endpoints and the change point. -/
theorem refined_slope_sum_eq (start m n : ℕ)
    (hLeft : ∀ j, start ≤ j → j < start + m → refinedConvSlope (j + 1) ≤ refinedConvSlope j)
    (hRight : ∀ j, start + m ≤ j → j < start + m + n →
      refinedConvSlope j ≤ refinedConvSlope (j + 1)) :
    (∑ k ∈ Finset.range (m + n),
      |refinedConvSlope (start + k + 1) - refinedConvSlope (start + k)|) =
      refinedConvSlope start + refinedConvSlope (start + (m + n)) -
        2 * refinedConvSlope (start + m) := by
  have hl (k : ℕ) (hk : k < m) := hLeft (start + k) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hk start)
  have hr (k : ℕ) (hk : k < n) := hRight (start + m + k) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hk (start + m))
  simpa only [← Nat.add_assoc, Nat.add_zero] using
    sum_abs_diff_at_turn (fun k ↦ refinedConvSlope (start + k)) m n
      (by simpa only [← Nat.add_assoc] using hl) (by simpa only [← Nat.add_assoc] using hr)

/-- A negative second difference makes the slope decrease before the change point. -/
private theorem slope_falls {j : ℕ} (hj : 66557 ≤ j) (he : j < 105524) :
    refinedConvSlope (j + 1) ≤ refinedConvSlope j := by
  apply sub_nonpos.mp
  rw [refined_conv_slope_sub]
  exact (refined_positive_diff_neg hj he).le

/-- The one-sided sign check makes the slope nondecreasing after the change point. -/
private theorem slope_rises {j : ℕ} (hj : 105524 ≤ j) (he : j < 578558) :
    refinedConvSlope j ≤ refinedConvSlope (j + 1) := by
  apply sub_nonneg.mp
  rw [refined_conv_slope_sub]
  exact refined_positive_diff_nonneg hj he

/-- Telescope the positive curvature sum starting at coefficient 66,557. -/
private theorem positive_slope_sum₁ :
    (∑ k ∈ Finset.range 512000,
      |refinedConvSlope (66557 + k + 1) - refinedConvSlope (66557 + k)|) =
      refinedConvSlope 66557 + refinedConvSlope 578557 - 2 * refinedConvSlope 105524 :=
  refined_slope_sum_eq 66557 38967 473033 (fun _ hl hr ↦ slope_falls hl hr)
    (fun _ hl hr ↦ slope_rises hl (hr.trans (by decide)))

/-- Telescope the positive curvature sum starting one coefficient later. -/
private theorem positive_slope_sum₂ :
    (∑ k ∈ Finset.range 512000,
      |refinedConvSlope (66558 + k + 1) - refinedConvSlope (66558 + k)|) =
      refinedConvSlope 66558 + refinedConvSlope 578558 - 2 * refinedConvSlope 105524 :=
  refined_slope_sum_eq 66558 38966 473034
    (fun _ hl hr ↦ slope_falls ((by decide : 66557 ≤ 66558).trans hl) hr)
    (fun _ hl hr ↦ slope_rises hl hr)

/-- The entire positive curvature numerator follows from the checked change point. -/
theorem refined_positive_curvature_certified :
    (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k)) =
      3244573387489638325410718744782 := by
  have hsplit :
      (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k)) =
        (∑ k ∈ Finset.range 512000,
          |refinedConvSlope (66557 + k + 1) - refinedConvSlope (66557 + k)|) +
        (∑ k ∈ Finset.range 512000,
          |refinedConvSlope (66558 + k + 1) - refinedConvSlope (66558 + k)|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [show 66560 + k = 66557 + k + 3 from Nat.add_right_comm 66557 3 k,
      refined_pos_cost_slopes,
      show 66557 + k + 2 = 66558 + k + 1 by ring,
      show 66557 + k + 1 = 66558 + k from Nat.add_right_comm 66557 k 1]
  rw [hsplit, positive_slope_sum₁, positive_slope_sum₂]
  simp only [refinedConvSlope, Nat.reduceAdd, positive_coeff_66557, positive_coeff_66558,
    positive_coeff_66559,
    positive_coeff_105524, positive_coeff_105525,
    refined_conv_right_zero (by decide : 578556 < 578557),
    refined_conv_right_zero (by decide : 578556 < 578558),
    refined_conv_right_zero (by decide : 578556 < 578559)]
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
