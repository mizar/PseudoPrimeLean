/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The inverse-square tail at the selected cutoff -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- With x ≥ exp(50) and D ≥ 1, moving the base upward by √x/D
raises its square root by at most 1/D. Square the nonnegative right
side to bound the normalization error uniformly on the whole interval. -/
theorem phaseSpan_sqrt_le {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) :
    Real.sqrt (x + phaseSpan x D) ≤ Real.sqrt x + 1 / D := by
  have hp := (Real.exp_pos _).trans_le hx
  have hi := one_div_pos.mpr (zero_lt_one.trans_le hd)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) hi.le, ?_⟩
  have he : phaseSpan x D = Real.sqrt x * (1 / D) := by rw [phaseSpan, ← mul_div_assoc, mul_one]
  rw [he, add_sq, Real.sq_sqrt hp.le]
  linarith only [sq_nonneg (1 / D), mul_nonneg (Real.sqrt_nonneg x) hi.le]

/-- For a nonnegative real t, rewrite t^(3/2) as the cube of
its square root. This lets the tail estimate use integer powers
after the root at the upper endpoint has been bounded. -/
private theorem phase_cube {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = Real.sqrt t ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht]
  norm_num only [Nat.cast_ofNat]

/-- For x ≥ exp(50) and D ≥ 1, the sum of the two 3/2 powers
is at most 2.01 times (√x)³. Use √x ≥ 1000 to pass from an
additive change of at most one to a fixed relative change. -/
private theorem phase_cubes_le {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) :
    (x + phaseSpan x D) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ) ≤ 201 / 100 * Real.sqrt x ^ 3 := by
  have hp := (Real.exp_pos _).trans_le hx
  have hh : 0 ≤ phaseSpan x D := div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hd)
  have he : Real.sqrt (x + phaseSpan x D) ≤ 1001 / 1000 * Real.sqrt x := by
    linarith only [phaseSpan_sqrt_le hx hd, phase_sqrt_large hx, div_le_self zero_le_one hd]
  have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 3
  rw [mul_pow] at hc
  rw [phase_cube (add_nonneg hp.le hh), phase_cube hp.le]
  linarith only [hc, pow_nonneg (Real.sqrt_nonneg x) 3]

/-- The square of the span times the cutoff equals (√x)³ log x
for D ≥ 1. Cancel D² explicitly so the remaining inverse-square
tail can be compared directly with a multiple of the width. -/
private theorem phaseSpan_sq_height (x : ℝ) {D : ℝ} (hd : 1 ≤ D) :
    phaseSpan x D ^ 2 * phaseHeight x D = Real.sqrt x ^ 3 * Real.log x := by
  rw [phaseSpan, phaseHeight, div_pow, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (pow_pos (zero_lt_one.trans_le hd) 2).ne']
  ring

/-- If T and h are positive and P log T ≤ 0.49π h²T,
the scaled tail P log T/(hπT) costs at most 0.49h. Rearrange
only positive denominators to isolate the scalar estimate. -/
private theorem phase_tail_scale {P h T : ℝ} (hh : 0 < h) (ht : 0 < T)
    (hp : P * Real.log T ≤ 49 / 100 * Real.pi * (h ^ 2 * T)) :
    P / h * (Real.log T / (Real.pi * T)) ≤ 49 / 100 * h := by
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hh (mul_pos Real.pi_pos ht))]
  exact hp.trans_eq (by ring)

/-- For x ≥ exp(50) and 1 ≤ D ≤ log x, the contribution of
the inverse-square tail at T = D²√x log x is at most 0.49√x/D.
Use the logarithm and cube bounds, then cancel the common scale.
The bound is separate from the signed zero head. -/
theorem phase_tail_le {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) (hu : D ≤ Real.log x) :
    ((x + phaseSpan x D) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / phaseSpan x D *
        (Real.log (phaseHeight x D) / (Real.pi * phaseHeight x D)) ≤
      49 / 100 * phaseSpan x D := by
  have ht : 1 ≤ phaseHeight x D := by linarith only [phaseHeight_large hx hd]
  apply phase_tail_scale (zero_lt_one.trans_le (phaseSpan_one hx hd hu)) (zero_lt_one.trans_le ht)
  have hp := pow_nonneg (Real.sqrt_nonneg x) 3
  apply
    (mul_le_mul (phase_cubes_le hx hd) (log_phaseHeight_le hx hd hu) (Real.log_nonneg ht)
        (mul_nonneg (by norm_num only) hp)).trans
  rw [phaseSpan_sq_height x hd]
  have hn := mul_nonneg hp (zero_le_one.trans (hd.trans hu))
  linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d6.le hn, hn]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
