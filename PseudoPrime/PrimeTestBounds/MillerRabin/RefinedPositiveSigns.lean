/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedInputCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPolynomial
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPolynomial
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedWindows
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedSignChecks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedSignSweep
import Mathlib.Tactic.Ring

/-! # Finite sign and magnitude checks for the positive spline coefficients -/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Read the top bit of each selected digit of a packed word. -/
private def laneSigns (word start count : Nat) : Nat :=
  (word >>> (128 * start)) &&& ((2 ^ 127) * laneRepunit count)

/-- Extract a set bit from the mask before substituting the interval endpoints.
The sign proof can then use the mask equality without unfolding its word. -/
private theorem set_at {word start count j : ℕ}
    (h : laneSigns word start count = 2 ^ 127 * laneRepunit count) (hj : start ≤ j)
    (he : j < start + count) : word.testBit (128 * j + 127) = true := by exact lane_mask_set h hj he

/-- A clear mask gives a clear bit at each position in the selected interval. -/
private theorem clear_at {word start count j : ℕ} (h : laneSigns word start count = 0)
    (hj : start ≤ j) (he : j < start + count) : word.testBit (128 * j + 127) = false := by
  exact lane_mask_clear h hj he

/-- Convert the set-bit case of a successful sweep before specializing the word.
This leaves even the longest mask symbolic during elaboration. -/
private theorem sweep_set {xs : List ℕ} {word : ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase)
    (hw : Nat.ofDigits splineBlockBase xs = word) (start len : ℕ)
    (h : sweepSigns true xs start (start + len) = true) :
    laneSigns word start len = 2 ^ 127 * laneRepunit len := by exact sweep_checked hx hw true h

/-- Convert the clear-bit case for arbitrary words and interval lengths. -/
private theorem sweep_clear {xs : List ℕ} {word : ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase)
    (hw : Nat.ofDigits splineBlockBase xs = word) (start len : ℕ)
    (h : sweepSigns false xs start (start + len) = true) : laneSigns word start len = 0 := by
  exact sweep_checked hx hw false h

/-- With guard `2 ^ 127`, every top bit in the positive window is set. -/
private theorem coefficient_signs :
    laneSigns (centered + (2 ^ 127) * laneRepunit 578560) 66557 (578560 - 66557) =
      (2 ^ 127) * laneRepunit (578560 - 66557) := by
  exact
    sweep_set coefficient_blocks_fit coefficient_blocks_eq 66557 (578560 - 66557)
      (by decide +kernel)

/-- With guard `2 ^ 127 - 2 ^ 114`, every top bit in the positive window is clear. -/
private theorem coefficient_bound :
    laneSigns (centered + ((2 ^ 127) - 2 ^ 114) * laneRepunit 578560) 66557 (578560 - 66557) =
      0 := by
  exact
    sweep_clear (checked_blocks_fit upper_guard_fit)
      (adjusted_digits_eq coefficient_blocks_eq _ upper_guard_fit) 66557 (578560 - 66557)
      (by decide +kernel)

/-- The second-difference sign bits are clear before index 105,524. -/
private theorem falling_slope :
    laneSigns (guardedDifferences centered) (66557 + 2) (105524 - 66557) = 0 := by
  exact
    sweep_clear (checked_blocks_fit difference_blocks_fit)
      (digits_of_blocks difference_blocks_fit
        (eval_differences (eval_centered coefficient_blocks_eq)))
      (66557 + 2) (105524 - 66557) (by decide +kernel)

/-- The second-difference sign bits are set from index 105,524 onward. -/
private theorem rising_slope :
    laneSigns (guardedDifferences centered) (105524 + 2) (578558 - 105524) =
      (2 ^ 127) * laneRepunit (578558 - 105524) := by
  exact
    sweep_set (checked_blocks_fit difference_blocks_fit)
      (digits_of_blocks difference_blocks_fit
        (eval_differences (eval_centered coefficient_blocks_eq)))
      (105524 + 2) (578558 - 105524) (by decide +kernel)

/-- The offset-corrected word evaluates the square of the signed sample polynomial. -/
private theorem centered_eval : (centered : ℤ) = (refinedSamplePoly ^ 2).eval (2 ^ 128) := by
  rw [centered, sampleSquare, Nat.cast_pow, Int.natAbs_sq, Polynomial.eval_pow,
    refined_sample_eval_eq, refined_computed_input_eq]

/-- Adding the same guard in each lane adds a repunit multiple to the evaluation. -/
private theorem coeff_guard_eval (g : ℕ) :
    ((centered + g * laneRepunit 578560 : ℕ) : ℤ) =
      (refinedSamplePoly ^ 2).eval (2 ^ 128) + (g : ℤ) * (laneRepunit 578560 : ℤ) := by
  rw [Nat.cast_add, Nat.cast_mul, centered_eval]

/-- Multiplication by `(2 ^ 128 - 1) ^ 2` evaluates second differences. -/
private theorem diff_guard_eval_aux {q : Polynomial ℤ} {word : ℕ}
    (h : (word : ℤ) = q.eval (2 ^ 128)) :
    (guardedDifferences word : ℤ) =
      ((Polynomial.X - 1) ^ 2 * q).eval (2 ^ 128) + (2 ^ 127 : ℤ) * (laneRepunit 578562 : ℤ) := by
  rw [guardedDifferences, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h, Nat.cast_pow,
    Nat.cast_sub (by decide : (1 : ℕ) ≤ 2 ^ 128)]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_comm]

/-- Identify the guarded difference word with the guarded polynomial evaluation. -/
private theorem diff_guard_eval :
    (guardedDifferences centered : ℤ) =
      refinedSecondDiffPoly.eval (2 ^ 128) + (2 ^ 127 : ℤ) * (laneRepunit 578562 : ℤ) := by
  exact diff_guard_eval_aux centered_eval

/-- The top bit tests the coefficient against the threshold selected by the guard. -/
private theorem coeff_bit (g : ℕ) {j : ℕ} (hj : j < 578560)
    (hlo : (1157116000000000000000000000000000000 : ℤ) ≤ g)
    (hhi : (g : ℤ) + 1157116000000000000000000000000000000 < 2 ^ 128) :
    (centered + g * laneRepunit 578560).testBit (128 * j + 127) = true ↔
      2 ^ 127 - (g : ℤ) ≤ refinedSplineConvCoeff j := by
  have hfit (i : ℕ) :
    0 ≤ (g : ℤ) + (refinedSamplePoly ^ 2).coeff i ∧
      (g : ℤ) + (refinedSamplePoly ^ 2).coeff i < 2 ^ 128 := by
    rw [refined_sample_poly_square_coeff]
    exact lane_add_guard_fits (refined_conv_coeff_coarse i) hlo hhi
  rw [← refined_sample_poly_square_coeff j]
  exact
    signed_poly_lane_bit (refined_sample_square_degree.trans_lt (by decide)) hj (fun i _ ↦ hfit i)
      (coeff_guard_eval g)

/-- The top bit is set exactly when the corresponding second difference is nonnegative. -/
private theorem diff_bit {j : ℕ} (hj : j < 578562) :
    (guardedDifferences centered).testBit (128 * j + 127) = true ↔
      0 ≤ refinedSecondDiffPoly.coeff j := by
  have hfit (i : ℕ) :=
    lane_add_guard_fits (refined_second_diff_bound i)
      (by decide : (4628464000000000000000000000000000000 : ℤ) ≤ 2 ^ 127)
      (by decide : (2 : ℤ) ^ 127 + 4628464000000000000000000000000000000 < 2 ^ 128)
  have h :=
    signed_poly_lane_bit (refined_second_diff_degree.trans_lt (by decide)) hj (fun i _ ↦ hfit i)
      diff_guard_eval
  rw [sub_self] at h
  exact h

public section

/-- The whole positive coefficient window consists of nonnegative digits. -/
theorem refined_positive_coeff_nonneg {j : ℕ} (hj : 66557 ≤ j) (he : j < 578560) :
    0 ≤ refinedSplineConvCoeff j := by
  have h :=
    set_at (word := centered + 2 ^ 127 * laneRepunit 578560) (start := 66557) (count :=
      578560 - 66557) coefficient_signs hj he
  have hbit := coeff_bit (2 ^ 127) he (by decide) (by decide)
  exact (show 2 ^ 127 - ((2 ^ 127) : ℤ) = 0 by decide) ▸ hbit.mp h

/-- Positive-window coefficients have the uniform bound needed to sum short digit windows. -/
theorem refined_positive_coeff_lt {j : ℕ} (hj : 66557 ≤ j) (he : j < 578560) :
    refinedSplineConvCoeff j < 2 ^ 114 := by
  have h :=
    clear_at (word := centered + (2 ^ 127 - 2 ^ 114) * laneRepunit 578560) (start := 66557)
      (count := 578560 - 66557) coefficient_bound hj he
  have hbit := coeff_bit ((2 ^ 127) - 2 ^ 114) he (by decide) (by decide)
  rw [show 2 ^ 127 - (((2 ^ 127) - 2 ^ 114 : ℕ) : ℤ) = 2 ^ 114 by decide] at hbit
  exact lt_of_not_ge fun hge ↦ Bool.noConfusion (h.symm.trans (hbit.mpr hge))

/-- Before the change point the first differences strictly decrease. -/
theorem refined_positive_diff_neg {j : ℕ} (hj : 66557 ≤ j) (he : j < 105524) :
    refinedSplineConvCoeff j - 2 * refinedSplineConvCoeff (j + 1) + refinedSplineConvCoeff (j + 2) <
      0 := by
  have h :=
    clear_at (word := guardedDifferences centered) (start := 66557 + 2) (count := 105524 - 66557)
      falling_slope (Nat.add_le_add_right hj 2) (Nat.add_lt_add_right he 2)
  have he' : j + 2 < 578562 := (Nat.add_lt_add_right he 2).trans (by decide)
  rw [← refined_second_diff_coeff]
  exact lt_of_not_ge fun hge ↦ Bool.noConfusion (h.symm.trans ((diff_bit he').mpr hge))

/-- At and after the change point the first differences are nondecreasing. -/
theorem refined_positive_diff_nonneg {j : ℕ} (hj : 105524 ≤ j) (he : j < 578558) :
    0 ≤
      refinedSplineConvCoeff j - 2 * refinedSplineConvCoeff (j + 1) +
        refinedSplineConvCoeff (j + 2) := by
  have h :=
    set_at (word := guardedDifferences centered) (start := 105524 + 2) (count := 578558 - 105524)
      rising_slope (Nat.add_le_add_right hj 2) (Nat.add_lt_add_right he 2)
  have he' : j + 2 < 578562 := (Nat.add_lt_add_right he 2).trans (by decide)
  rw [← refined_second_diff_coeff]
  exact (diff_bit he').mp h

/-- Removing its guard from a packed digit recovers the signed coefficient. -/
private theorem positive_digit_value {j : ℕ} {value : ℤ} (hj : j < 578560)
    (hval : (coefficientWindow j 1 : ℤ) = 2 ^ 127 + value) : refinedSplineConvCoeff j = value := by
  rw [← coefficient_window_eq, refinedDigitWindow, pow_one] at hval
  have hfit (i : ℕ) :=
    lane_add_guard_fits (refined_conv_coeff_coarse i)
      (by decide : (1157116000000000000000000000000000000 : ℤ) ≤ 2 ^ 127)
      (by decide : (2 : ℤ) ^ 127 + 1157116000000000000000000000000000000 < 2 ^ 128)
  have h :=
    signed_poly_lane (refined_sample_square_degree.trans_lt (by decide)) hj
      (fun i _ ↦ by
        rw [refined_sample_poly_square_coeff]; exact hfit i)
      (coeff_guard_eval (2 ^ 127))
  rw [refined_sample_poly_square_coeff] at h
  have he : (2 : ℤ) ^ 127 + refinedSplineConvCoeff j = 2 ^ 127 + value := h.symm.trans hval
  exact add_left_cancel he

/-- Value of the signed coefficient at a curvature endpoint. -/
theorem positive_coeff_66557 :
    refinedSplineConvCoeff 66557 = 10522284363130955969174290765114246 := by
  refine positive_digit_value (j := 66557) (by decide) ?_
  decide +kernel

/-- Value of the signed coefficient at a curvature endpoint. -/
theorem positive_coeff_66558 :
    refinedSplineConvCoeff 66558 = 10523192232957958696936753537311781 := by
  refine positive_digit_value (j := 66558) (by decide) ?_
  decide +kernel

/-- Value of the signed coefficient at a curvature endpoint. -/
theorem positive_coeff_66559 :
    refinedSplineConvCoeff 66559 = 10524100097446472088188539487798608 := by
  refine positive_digit_value (j := 66559) (by decide) ?_
  decide +kernel

/-- Value of the signed coefficient at a curvature endpoint. -/
theorem positive_coeff_105524 :
    refinedSplineConvCoeff 105524 = 14631419789168537821769339260229685 := by
  refine positive_digit_value (j := 105524) (by decide) ?_
  decide +kernel

/-- Value of the signed coefficient at a curvature endpoint. -/
theorem positive_coeff_105525 :
    refinedSplineConvCoeff 105525 = 14631062579400544441941548761214580 := by
  refine positive_digit_value (j := 105525) (by decide) ?_
  decide +kernel

/-- Read an unguarded coefficient sum from a short packed interval without per-cell decoding. -/
def refinedCheckedCoeffSum (start count : ℕ) : ℤ :=
  let digitWindow := coefficientWindow start count
  ((digitWindow % (2 ^ 128 - 1) : ℕ) - (count : ℤ) * 2 ^ 127) % (2 ^ 128 - 1)

/-- On a positive interval of at most 8192 cells the signed sum does not wrap. -/
theorem refined_checked_coeff_sum_eq {start count : ℕ} (hs : 66557 ≤ start)
    (he : start + count ≤ 578560) (hn : count ≤ 8192) :
    refinedCheckedCoeffSum start count =
      ∑ k ∈ Finset.range count, refinedSplineConvCoeff (start + k) := by
  let f (i : Fin 578560) := ((2 : ℤ) ^ 127 + refinedSplineConvCoeff i).toNat
  have hfit (i : ℕ) :=
    lane_add_guard_fits (refined_conv_coeff_coarse i)
      (by decide : (1157116000000000000000000000000000000 : ℤ) ≤ 2 ^ 127)
      (by decide : (2 : ℤ) ^ 127 + 1157116000000000000000000000000000000 < 2 ^ 128)
  have hd (i : Fin 578560) : f i < 2 ^ 128 := by
    apply Int.ofNat_lt.mp
    rw [show (f i : ℤ) = (2 : ℤ) ^ 127 + refinedSplineConvCoeff i from
        Int.toNat_of_nonneg (hfit i).1]
    exact (hfit i).2
  have hw : centered + 2 ^ 127 * laneRepunit 578560 = Nat.ofDigits (2 ^ 128) (List.ofFn f) := by
    apply Int.ofNat_inj.mp
    refine (coeff_guard_eval (2 ^ 127)).trans ?_
    symm
    simpa only [f, refined_sample_poly_square_coeff, Nat.cast_pow, Nat.cast_ofNat] using
      signed_poly_pack_eval (refinedSamplePoly ^ 2)
        (refined_sample_square_degree.trans_lt (by decide : 578556 < 578560)) (g := 2 ^ 127)
        (fun i _ ↦ by
          rw [refined_sample_poly_square_coeff]; exact (hfit i).1)
  let c (i : Fin count) := refinedSplineConvCoeff (start + i)
  have hl (i : Fin count) : 0 ≤ c i :=
    refined_positive_coeff_nonneg (hs.trans (Nat.le_add_right _ _))
      ((Nat.add_lt_add_left i.isLt start).trans_le he)
  have hu (i : Fin count) : c i ≤ 2 ^ 114 :=
    (refined_positive_coeff_lt (hs.trans (Nat.le_add_right _ _))
        ((Nat.add_lt_add_left i.isLt start).trans_le he)).le
  have hsum : (∑ i, c i) ≤ (count : ℤ) * 2 ^ 114 := by
    calc
      _ ≤ ∑ _i : Fin count, (2 ^ 114 : ℤ) := Finset.sum_le_sum (fun i _ ↦ hu i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (count : ℤ) ≤ 8192 := by exact_mod_cast hn
  have hhi : (∑ i, c i) < 2 ^ 128 - 1 :=
    (hsum.trans (mul_le_mul_of_nonneg_right hn' (by decide))).trans_lt (by decide)
  unfold refinedCheckedCoeffSum
  dsimp only
  rw [← coefficient_window_eq, refinedDigitWindow, ← pow_mul, ← Nat.and_two_pow_sub_one_eq_mod, hw,
    packed_lane_window f hd he, Finset.sum_range]
  exact
    guarded_lane_sum c (2 ^ 127) (fun i ↦ (hfit (start + i)).1) (Finset.sum_nonneg (fun i _ ↦ hl i))
      hhi

end

end PseudoPrime.PrimeTestBounds.MillerRabin
