/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PhaseArithmetic
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PowerBounds
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.BacklundTheta
public import Mathlib.Analysis.Real.Pi.Bounds
import PseudoPrime.Analysis.RealLog

/-! # Soundness of the endpoint phase logarithm check -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For real inputs at least one, the logarithm is one-Lipschitz. Tangent-line bounds on
both inputs give the estimate used to transfer rounded phase arguments. -/
theorem abs_log_sub_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 < y := by linarith only [hy]
  have hxy := Analysis.log_le_log_add_sub_div hy0 hx0
  have hyx := Analysis.log_le_log_add_sub_div hx0 hy0
  by_cases h : x ≤ y
  · have hyx0 : 0 ≤ y - x := sub_nonneg.mpr h
    have hh : (y - x) / x ≤ y - x := by
      rw [div_le_iff₀ hx0]
      nlinarith only [hx, hyx0]
    have hl := Real.log_le_log hx0 h
    rw [abs_le, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> linarith only [hyx, hh, hl]
  · have hxy0 : 0 ≤ x - y := sub_nonneg.mpr (le_of_not_ge h)
    have hh : (x - y) / y ≤ x - y := by
      rw [div_le_iff₀ hy0]
      nlinarith only [hy, hxy0]
    have hl := Real.log_le_log hy0 (le_of_not_ge h)
    rw [abs_le, abs_of_nonneg hxy0]
    constructor <;> linarith only [hxy, hh, hl]

/-- For `0 ≤ t ≤ 100`, replacing pi by the rational phase input changes `t/(2*pi)` by at most
`1/10^12`. The proof uses rational pi bounds and keeps the positive denominators explicit. -/
theorem endpoint_phase_pi_error (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 100) :
    |t / (2 * Real.pi) - t / (2 * (endpointPi : ℝ))| ≤ 1 / 1000000000000 := by
  have hp : (3 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  have hq : (3 : ℝ) ≤ (endpointPi : ℝ) := by
    norm_num only [endpointPi, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  have hdiff : |(endpointPi : ℝ) - Real.pi| ≤ 1 / 1000000000000000 := by
    rw [abs_le]
    norm_num only [endpointPi, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
  have hden : (18 : ℝ) ≤ 2 * Real.pi * (endpointPi : ℝ) := by nlinarith only [hp, hq]
  have hprod := mul_le_mul ht hdiff (abs_nonneg _) (by norm_num only : (0 : ℝ) ≤ 100)
  have heq :
    t / (2 * Real.pi) - t / (2 * (endpointPi : ℝ)) =
      t * ((endpointPi : ℝ) - Real.pi) / (2 * Real.pi * (endpointPi : ℝ)) := by
    have hq0 : (endpointPi : ℝ) ≠ 0 := (lt_of_lt_of_le (by norm_num only) hq).ne'
    rw [div_mul_eq_div_div, div_mul_eq_div_div t 2, div_sub_div _ _ Real.pi_ne_zero hq0]
    ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg ht0,
    abs_of_pos (show 0 < 2 * Real.pi * (endpointPi : ℝ) by linarith only [hden])]
  apply (div_le_iff₀ (by linarith only [hden])).2
  nlinarith only [hden, hprod]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
