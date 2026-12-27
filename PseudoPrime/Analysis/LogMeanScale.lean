/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constants for a logarithmic interval weight -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For real L ≥ 50, exp(L/2) ≥ 4096 follows from the twelfth power
of the lower bound 2 for e. This one estimate absorbs both shifts of
the integration endpoints in the logarithmic factor. -/
theorem exp_half_lower {L : ℝ} (hL : 50 ≤ L) : 4096 ≤ Real.exp (L / 2) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ zero_le_two he 12
  rw [← Real.exp_natCast_mul] at h
  apply
    le_trans _
      (Real.exp_le_exp.mpr
        (show ((12 : ℕ) : ℝ) * 1 ≤ L / 2 from by
          norm_num only
          linarith only [hL]))
  exact le_trans (by norm_num only : (4096 : ℝ) ≤ 2 ^ 12) h

/-- For L ≥ 50 and 0 < x ≤ exp(L/2)+2, log x is at most 0.50001 L.
Use the exponential tangent bound on the extra 0.00001 L in the
exponent. This applies to both endpoint ratios after averaging. -/
theorem log_shift_ratio_le {x L : ℝ} (hL : 50 ≤ L) (hx : 0 < x) (hu : x ≤ Real.exp (L / 2) + 2) :
    Real.log x ≤ 50001 / 100000 * L := by
  have he := exp_half_lower hL
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L / 100000)) (Real.exp_pos (L / 2)).le
  rw [Real.log_le_iff_le_exp hx, show 50001 / 100000 * L = L / 2 + L / 100000 by ring, Real.exp_add]
  apply hu.trans
  apply le_trans _ hm
  nlinarith only [mul_le_mul he hL (by linarith only : (0 : ℝ) ≤ 50) (Real.exp_pos _).le]

/-- The factor sqrt(e)/π multiplied by sqrt(0.50001) is at most
0.3711. Compare squares with directed rational bounds for e and π.
This is the absolute coefficient in the normalized mean bound. -/
private theorem log_mean_factor :
    Real.sqrt (Real.exp 1) / Real.pi * Real.sqrt (50001 / 100000) ≤ 3711 / 10000 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos, ← Real.sqrt_mul (Real.exp_pos 1).le,
    Real.sqrt_le_iff]
  have hπ : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d6]
  exact
    ⟨mul_nonneg (by linarith only) Real.pi_pos.le, by
      nlinarith only [pow_le_pow_left₀ (by linarith only) hπ 2, Real.exp_one_lt_d9]⟩

/-- For real L and M, normalize the mass as W = L³ M.
If a real amplitude A satisfies A² ≤ 0.50001 L W, then its contribution
with the Mellin prefactor is at most 0.3711 L² sqrt(M).
Split the square root and apply the rational coefficient bound. -/
theorem log_mean_scale {A W M L : ℝ} (hW : W = L ^ 3 * M) (hA : A ^ 2 ≤ 50001 / 100000 * L * W) :
    Real.sqrt (Real.exp 1) / Real.pi * A ≤ 3711 / 10000 * L ^ 2 * Real.sqrt M := by
  have hp : 0 ≤ Real.sqrt (Real.exp 1) / Real.pi := div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have h := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hA) hp
  rw [hW, show 50001 / 100000 * L * (L ^ 3 * M) = 50001 / 100000 * ((L ^ 2) ^ 2 * M) by ring,
    Real.sqrt_mul (by linarith only : (0 : ℝ) ≤ 50001 / 100000), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)] at h
  apply h.trans
  rw [← mul_assoc, mul_assoc (3711 / 10000)]
  exact mul_le_mul_of_nonneg_right log_mean_factor (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

end PseudoPrime.Analysis
