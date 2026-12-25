/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogPrimitive
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindow

/-! # Integral interpretation of the two spectral constants -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Reflect negative differences before evaluating the histogram
table. Exactly one of the two natural subtractions can be positive. -/
private theorem bin_distance_cast (i j : ℕ) : (binDistance i j : ℝ) = |(i : ℝ) - j| := by
  unfold binDistance
  rcases le_total j i with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (Nat.zero_le _), Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (Nat.zero_le _), Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

/-- At each nonnegative integer the primitive is half the tabulated
value. The quadratic prefactor handles the zero knot separately. -/
private theorem log_second_nat (sq : Bool) (k : ℕ) : logSecond sq k = logCell sq k / 2 := by
  by_cases h : k = 0
  · subst k
    norm_num only [logSecond, logCell, Nat.cast_zero, zero_pow, Nat.succ_ne_zero, zero_div,
      zero_mul]
  · rw [logCell, logSecond, Real.log_div (by norm_num only) (Nat.cast_ne_zero.mpr h)]
    ring

/-- Both primitives of order two are even, so negative indices
give the same cell value as their reflection. -/
private theorem log_second_abs (sq : Bool) (x : ℝ) : logSecond sq |x| = logSecond sq x := by
  simp only [logSecond, sq_abs, Real.log_abs]

/-- Compute the central second difference at an unsigned integer.
At zero both neighbors contribute the value at one. -/
private theorem log_delta_nat (sq : Bool) (k : ℕ) :
    logSecond sq (k + 1 : ℝ) - 2 * logSecond sq k + logSecond sq (k - 1 : ℝ) =
      logDifference sq k := by
  have h := log_second_nat sq (binDistance k 1)
  rw [bin_distance_cast, Nat.cast_one, log_second_abs] at h
  rw [h, log_second_nat, ← Nat.cast_add_one, log_second_nat, logDifference]
  ring

/-- The central difference is even because reflection exchanges
the two neighboring values and preserves the center. -/
private theorem log_delta_abs (sq : Bool) (x : ℝ) :
    logSecond sq (|x| + 1) - 2 * logSecond sq |x| + logSecond sq (|x| - 1) =
      logSecond sq (x + 1) - 2 * logSecond sq x + logSecond sq (x - 1) := by
  have h (y : ℝ) : logSecond sq (-y) = logSecond sq y := by
    rw [← log_second_abs sq (-y), abs_neg, log_second_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, h, h, h]
    ring

/-- Average a test function of the difference of two independent
histogram samples. The common shift cancels before scaling by 48. -/
@[expose]
noncomputable def differenceAverage (f : ℝ → ℝ) : ℝ :=
  binMean fun i j ↦ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (((i : ℝ) + u - (j + v)) / 48)

/-- Reflect the first coordinate of the unit square. This converts a
difference of samples to the sum form required by the primitive lemma. -/
private theorem reflect_first (f : ℝ → ℝ) (i j : ℕ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (((i : ℝ) + u - (j + v)) / 48)) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (((i : ℝ) - j + 1 - u - v) / 48) := by
  have h :=
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u ↦ ∫ v in (0 : ℝ)..1, f (((i : ℝ) + u - (j + v)) / 48)) 1
  rw [sub_self, sub_zero] at h
  rw [← h]
  simp only [show ∀ u v : ℝ, (i : ℝ) + (1 - u) - (j + v) = i - (j : ℝ) + 1 - u - v
        by
        intro u v
        ring]

/-- Integrate either logarithmic statistic over all bin pairs.
Evenness reduces each pair to its unsigned distance in the finite sum. -/
theorem difference_average_log (sq : Bool) :
    differenceAverage (fun x ↦ if sq then Real.log x ^ 2 else -Real.log x) = logStatistic sq := by
  unfold differenceAverage logStatistic
  apply congrArg binMean
  funext i j
  rw [reflect_first (fun x ↦ if sq then Real.log x ^ 2 else -Real.log x) i j, log_unit_square,
    add_sub_cancel_right, show (i : ℝ) - j + 1 - 2 = i - (j : ℝ) - 1 by ring, ← log_delta_nat,
    bin_distance_cast, log_delta_abs]

/-- The shift in the spectral bound is the mean negative logarithm
of the sample distance minus Euler's constant. -/
theorem density_shift_integral :
    densityShift = differenceAverage (fun x ↦ -Real.log x) - Real.eulerMascheroniConstant := by
  rw [densityShift, ← difference_average_log]
  rfl

/-- The variance correction uses the second logarithmic moment of
the same difference law and the universal subtraction π²/12. -/
theorem density_variance_integral :
    densityVariance =
      differenceAverage (fun x ↦ Real.log x ^ 2) - differenceAverage (fun x ↦ -Real.log x) ^ 2 -
        Real.pi ^ 2 / 12 := by
  rw [densityVariance, ← difference_average_log, ← difference_average_log]
  rfl

/-- Expand the spectral main term in the two continuous moments.
Completing the square eliminates the square of the first moment. -/
theorem spectral_main_integral (L K : ℝ) :
    let a := L / 2 - Real.log L + Real.log K - Real.eulerMascheroniConstant
    spectralMain L K =
      (a ^ 2 + 2 * a * differenceAverage (fun x ↦ -Real.log x) +
            differenceAverage (fun x ↦ Real.log x ^ 2) -
          Real.pi ^ 2 / 12) /
        (2 * Real.pi) := by
  rw [spectralMain, density_shift_integral, density_variance_integral]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
