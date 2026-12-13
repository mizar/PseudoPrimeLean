/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Small-prime ramp and odd geometric bounds -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At every scale at least 10000, the cutoff logarithm plus one divided
by the square root is at most 9/50. Apply the logarithm tangent inequality
at sqrt x divided by twenty, using log twenty below 7/2. The uniform
bound is small enough to combine with the exact prime-three Euler cost. -/
theorem gamma_small_prime_scale_ramp_bound {x : ℝ} (hx : 10000 ≤ x) :
    (Real.log ((99 / 40 : ℝ) * x) + 1) / Real.sqrt x ≤ (9 / 50 : ℝ) := by
  have hx0 : 0 < x := by linarith only [hx]
  have ht : (100 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num only) hx0.le).mpr
      (by
        norm_num only; exact hx)
  have ht0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h := Real.log_le_sub_one_of_pos (div_pos ht0 (by norm_num only : (0 : ℝ) < 20))
  rw [Real.log_div ht0.ne' (by norm_num only : (20 : ℝ) ≠ 0)] at h
  have hl32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    have he := Real.log_pow (2 : ℝ) 5
    norm_num only [Nat.cast_ofNat] at he
    exact he
  have hl20 : Real.log (20 : ℝ) ≤ 7 / 2 := by
    have hm := Real.log_le_log (by norm_num only : (0 : ℝ) < 20) (by norm_num only : (20 : ℝ) ≤ 32)
    linarith only [hm, hl32, Real.log_two_lt_d9]
  have he := Real.log_sqrt hx0.le
  have hc : Real.log (99 / 40 : ℝ) ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 99 / 40)
    linarith only [hh]
  rw [Real.log_mul (by norm_num only : (99 / 40 : ℝ) ≠ 0) hx0.ne']
  apply (div_le_iff₀ ht0).mpr
  linarith only [h, hl20, he, hc, ht]

/-- The odd-power geometric ratio is increasing between zero and one.
Increase the numerator and decrease the positive denominator. This permits
signed coefficients to choose the appropriate certified interval endpoint. -/
theorem gamma_odd_ratio_monotone {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    r / (1 - r ^ 2) ≤ s / (1 - s ^ 2) := by
  have hs0 : 0 ≤ s := hr.trans hrs
  have hd : 0 < 1 - s ^ 2 := by nlinarith only [hs, hs0]
  have hds : 1 - s ^ 2 ≤ 1 - r ^ 2 := by nlinarith only [hr, hrs, hs0]
  exact div_le_div₀ hs0 hrs hd hds

/-- For a natural base at least three and every scale at least 10000,
the continuous per-log-prime ramp allowance is at most 9/50. The logarithm
of the base is at least one, so the uniform cutoff bound applies directly. -/
theorem gamma_odd_prime_log_ramp_le {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (hx : 10000 ≤ x) :
    (Real.log ((99 / 40 : ℝ) * x) / Real.log p + 1) / Real.sqrt x ≤ (9 / 50 : ℝ) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlp : (1 : ℝ) ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num only : (0 : ℝ) < 3) hpR
    linarith only [h, Real.log_three_gt_d9]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hcut : 0 ≤ Real.log ((99 / 40 : ℝ) * x) := Real.log_nonneg (by nlinarith only [hx1])
  have hdiv : Real.log ((99 / 40 : ℝ) * x) / Real.log p ≤ Real.log ((99 / 40 : ℝ) * x) := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hlp)).mpr
    nlinarith only [hcut, hlp]
  exact
    (div_le_div_of_nonneg_right (add_le_add hdiv le_rfl) (Real.sqrt_nonneg x)).trans
      (gamma_small_prime_scale_ramp_bound hx)

end PseudoPrime.Analysis
