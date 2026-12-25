/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exponential lower bounds for smoothing and window displacements -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For A ≥ 6 the ratio exp(L/2)/L³ is increasing. Apply the exponential
tangent at (L-A)/6 and cube it to propagate a lower bound at A. -/
private theorem exp_dominates_cube {A L k : ℝ} (ha : 6 ≤ A) (hl : A ≤ L) (hk : 0 ≤ k)
    (he : k * A ^ 3 ≤ Real.exp (A / 2)) : k * L ^ 3 ≤ Real.exp (L / 2) := by
  have ha₀ : 0 < A := by linarith only [ha]
  have hb : L ≤ A * Real.exp ((L - A) / 6) := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L - A) / 6)) ha₀.le
    linarith only [hm, mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hl)]
  have hc := pow_le_pow_left₀ (ha₀.le.trans hl) hb 3
  rw [mul_pow, ← Real.exp_natCast_mul] at hc
  apply (mul_le_mul_of_nonneg_left hc hk).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
  rw [← Real.exp_add,
    show A / 2 + ((3 : ℕ) : ℝ) * ((L - A) / 6) = L / 2
      by
      norm_num only [Nat.cast_ofNat]
      ring]

/-- Convert an integer lower bound at half the anchor into a bound
on the entire right half-line. -/
theorem exp_cube_from {L k : ℝ} (n : ℕ) (hn : 6 ≤ 2 * (n : ℝ)) (hl : 2 * (n : ℝ) ≤ L) (hk : 0 ≤ k)
    (he : k * (2 * (n : ℝ)) ^ 3 ≤ 2.7 ^ n) : k * L ^ 3 ≤ Real.exp (L / 2) := by
  apply exp_dominates_cube hn hl hk
  have h :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) n
  rw [← Real.exp_natCast_mul, mul_one] at h
  rw [show 2 * (n : ℝ) / 2 = n by ring]
  exact he.trans h

/-- For positive x with log x ≥ 43, the exponential bound at 42 gives
12000 (log x)³ ≤ √x. Both window displacement and normalization use it. -/
theorem window_cubic_lower {x : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) :
    12000 * Real.log x ^ 3 ≤ Real.sqrt x := by
  have h :=
    exp_cube_from (L := Real.log x) (k := 12000) 21 (by norm_num only)
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hl])
      (by norm_num only) (by norm_num only)
  rw [Real.exp_half, Real.exp_log hx] at h
  exact h

/-- The exponential at half the log height dominates 500000 L² from
L = 43 onward. Propagate the cubic lower bound starting at 42. -/
theorem window_sqrt_lower {x : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) :
    500000 * Real.log x ^ 2 ≤ Real.sqrt x := by
  have h := window_cubic_lower hx hl
  linarith only [h, sq_nonneg (Real.log x), mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log x))]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
