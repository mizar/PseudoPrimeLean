/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit scales of the real tent approximation -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For L = log x, use two short segments of length
1/(64 exp(L/2)L⁴). At L ≥ 60 this keeps the arithmetic smoothing
error below exp(L/2)/(16L³). -/
noncomputable def tentStep (L : ℝ) : ℝ :=
  1 / (64 * (Real.exp (L / 2) * L ^ 4))

/-- The change from reciprocal to cubic kernel decay occurs at
128 exp(L/2)L⁴. This is twice the reciprocal step. The integral
itself is still taken over the entire real line. -/
noncomputable def tentCutoff (L : ℝ) : ℝ :=
  128 * (Real.exp (L / 2) * L ^ 4)

/-- The logarithmic height for the accuracy requirement on
the mass. The additional 12 log L makes the distant tail small
enough at L ≥ 60 even for fixed angular sampling. -/
noncomputable def tentHeight (L : ℝ) : ℝ :=
  L / 2 + 12 * Real.log L

/-- The absolute mass accuracy used up to tentHeight L. With the
chosen step and L ≥ 60, this leaves a normalized integral error
at most 1/(8L³). -/
noncomputable def tentTolerance (L : ℝ) : ℝ :=
  1 / (16 * L ^ 5)

/-- The logarithm of the coefficient in the cutoff is below five.
Use seven times the certified log-two bound. -/
theorem tent_log_coefficient : Real.log 128 ≤ 5 := by
  rw [show (128 : ℝ) = 2 ^ 7 from by norm_num only, Real.log_pow, Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

/-- For L ≥ 60, the logarithm of L is at least one and at most
L/12. Compare with exp(1) and the tangent line to log at 64. -/
theorem tent_log_bounds {L : ℝ} (hL : 60 ≤ L) : 1 ≤ Real.log L ∧ Real.log L ≤ L / 12 := by
  have hp : 0 < L := by linarith only [hL]
  have ht : Real.log 64 ≤ 5 :=
    (Real.log_le_log (by norm_num only) (by norm_num only : (64 : ℝ) ≤ 128)).trans
      tent_log_coefficient
  have hd := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 64))
  rw [Real.log_div hp.ne' (by norm_num only)] at hd
  exact
    ⟨(Real.le_log_iff_exp_le hp).mpr (by linarith only [Real.exp_one_lt_d9, hL]), by
      linarith only [hd, ht, hL]⟩

/-- The common scale exp(L/2)L⁴ is at least one. This controls
the constant term in the tail and the size of the step. -/
theorem tent_scale_one {L : ℝ} (hL : 60 ≤ L) : 1 ≤ Real.exp (L / 2) * L ^ 4 := by
  exact
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith only [hL]))
      (one_le_pow₀ (by linarith only [hL]))

/-- At every L ≥ 60 the step is positive and at most 1/64,
by comparison of positive denominators with the common scale. -/
theorem tentStep_bounds {L : ℝ} (hL : 60 ≤ L) : 0 < tentStep L ∧ tentStep L ≤ 1 / 64 := by
  have ht := tent_scale_one hL
  have hp : 0 < 64 * (Real.exp (L / 2) * L ^ 4) := by linarith only [ht]
  exact ⟨one_div_pos.mpr hp, one_div_le_one_div_of_le (by norm_num only) (by linarith only [ht])⟩

/-- The transition height is at least one and the product of
the step and transition height is exactly two at every L ≥ 60. -/
theorem tentCutoff_bounds {L : ℝ} (hL : 60 ≤ L) :
    1 ≤ tentCutoff L ∧ tentStep L * tentCutoff L = 2 := by
  have ht := tent_scale_one hL
  have hp : 0 < 64 * (Real.exp (L / 2) * L ^ 4) := by linarith only [ht]
  rw [tentCutoff, tentStep, div_mul_eq_mul_div, div_eq_iff hp.ne']
  exact ⟨by linarith only [ht], by ring⟩

/-- The log height lies between 9 and 3L/2. The upper bound will
control the mass at displacement 1/2 under RH. -/
theorem tentHeight_bounds {L : ℝ} (hL : 60 ≤ L) : 9 ≤ tentHeight L ∧ tentHeight L ≤ 3 * L / 2 := by
  obtain ⟨hl, hu⟩ := tent_log_bounds hL
  rw [tentHeight]
  exact ⟨by linarith only [hl, hL], by linarith only [hu]⟩

/-- For L ≥ 60 the square root exp(L/2) dominates 100 L⁴.
Take logarithms and use log L ≤ L/12 with the numerical bound
on log 128 to absorb roundoff in the real interval estimate. -/
theorem tent_exp_lower {L : ℝ} (hL : 60 ≤ L) : 100 * L ^ 4 ≤ Real.exp (L / 2) := by
  have hp : 0 < L := by linarith only [hL]
  have hn : (0 : ℝ) < 100 := by norm_num only
  have hc := (Real.log_le_log hn (by norm_num only : (100 : ℝ) ≤ 128)).trans tent_log_coefficient
  rw [← Real.log_le_iff_le_exp (mul_pos hn (pow_pos hp 4)), Real.log_mul hn.ne' (pow_pos hp 4).ne',
    Real.log_pow, Nat.cast_ofNat]
  linarith only [hc, (tent_log_bounds hL).2, hL]

/-- The logarithmic kernel cost 3 + log U is at most L and
log(U+2) stays below the chosen height for L ≥ 60. Bound U+2 by
U times exp(2) and use the exact logarithm of the cutoff. -/
theorem tentCutoff_log {L : ℝ} (hL : 60 ≤ L) :
    3 + Real.log (tentCutoff L) ≤ L ∧ Real.log (tentCutoff L + 2) ≤ tentHeight L := by
  have hp : 0 < L := by linarith only [hL]
  obtain ⟨hl, hr⟩ := tent_log_bounds hL
  have ht := (tentCutoff_bounds hL).1
  have hu := zero_lt_one.trans_le ht
  have he : Real.log (tentCutoff L + 2) ≤ Real.log (tentCutoff L) + 2 := by
    rw [Real.log_le_iff_le_exp (add_pos hu zero_lt_two), Real.exp_add, Real.exp_log hu]
    linarith only [ht, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) hu.le]
  refine ⟨?_, he.trans ?_⟩ <;>
    rw [tentCutoff, Real.log_mul (by norm_num only) (zero_lt_one.trans_le (tent_scale_one hL)).ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hp 4).ne', Real.log_exp, Real.log_pow,
      Nat.cast_ofNat]
  · linarith only [tent_log_coefficient, hL, hr]
  · rw [tentHeight]
    linarith only [tent_log_coefficient, hl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
