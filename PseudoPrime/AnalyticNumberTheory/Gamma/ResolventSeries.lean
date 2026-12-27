/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.PSeries

/-!
# Convergent reciprocal differences in the digamma recurrence

Inverse-square bounds give the series limit of the finite recurrence.
The vanishing of translated digamma differences is a separate analytic step.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- For two points with nonnegative real parts and a positive natural index, the difference
of shifted reciprocals has norm at most the point separation divided by the index squared.
This gives the common majorant for digamma resolvent differences. -/
theorem norm_resolventDifference_le {s t : ℂ} (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) {n : ℕ} (hn : 0 < n) :
    ‖1 / (s + n) - 1 / (t + n)‖ ≤ ‖t - s‖ / (n : ℝ) ^ 2 := by
  have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : (n : ℝ) ≤ ‖s + n‖ := by
    have h := Complex.re_le_norm (s + n)
    rw [Complex.add_re, Complex.natCast_re] at h
    linarith only [hs, h]
  have htn : (n : ℝ) ≤ ‖t + n‖ := by
    have h := Complex.re_le_norm (t + n)
    rw [Complex.add_re, Complex.natCast_re] at h
    linarith only [ht, h]
  have hsz : s + n ≠ 0 := norm_pos_iff.mp (hnreal.trans_le hsn)
  have htz : t + n ≠ 0 := norm_pos_iff.mp (hnreal.trans_le htn)
  have he : 1 / (s + n) - 1 / (t + n) = (t - s) / ((s + n) * (t + n)) := by
    rw [div_sub_div _ _ hsz htz, one_mul, mul_one, add_sub_add_right_eq_sub]
  rw [he, norm_div, norm_mul]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hnreal)
  simpa only [pow_two] using mul_le_mul hsn htn hnreal.le (norm_nonneg _)

/-- For points with nonnegative real parts, the shifted reciprocal difference series converges.
The inverse-square majorant controls every positive index; the zero index is a finite exception. -/
theorem summable_resolventDifference {s t : ℂ} (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    Summable (fun n : ℕ ↦ 1 / (s + n) - 1 / (t + n)) := by
  have hb : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num only : (1 : ℝ) < 2))
  apply Summable.of_norm_bounded_eventually_nat (hb.mul_left ‖t - s‖)
  filter_upwards [Nat.eventually_pos] with n hn
  simpa only [div_eq_mul_inv] using norm_resolventDifference_le hs ht hn

/-- A complex point with positive real part avoids all nonpositive integer gamma poles.
Compare real parts with the nonpositive real part of the proposed pole. -/
theorem not_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(n : ℂ) := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.natCast_re] at hr
  linarith only [hs, hr, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end PseudoPrime.AnalyticNumberTheory.Gamma
