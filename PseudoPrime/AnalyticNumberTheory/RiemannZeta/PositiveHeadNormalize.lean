/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroHead
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadTail
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleReciprocal
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Normalization at nearby bases -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For T ≥ 1000 the logarithm of T/(2π) is nonnegative
and at most log T. Use 1 ≤ 2π ≤ T to compare the squares
in the normalized head estimate. -/
private theorem log_height_range {T : ℝ} (ht : 1000 ≤ T) :
    Real.log (T / (2 * Real.pi)) ∈ Set.Icc 0 (Real.log T) := by
  have hp : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have ht' : 2 * Real.pi ≤ T := by linarith only [Real.pi_lt_four, ht]
  have hs := (one_le_div (zero_lt_one.trans_le hp)).mpr ht'
  exact
    ⟨Real.log_nonneg hs,
      Real.log_le_log (zero_lt_one.trans_le hs) (div_le_self (zero_le_one.trans (hp.trans ht')) hp)⟩

/-- For y > 0, x ≥ exp(50), and 1 ≤ D ≤ log x, RH bounds the
normalized signed head through the chosen height by (log x)².
Use the existing reciprocal estimate and drop its negative margin
only for the cost of moving √y to the fixed normalizer √x. -/
theorem positiveHead_le_log_sq (hRH : RiemannHypothesis) {x D y : ℝ} (hx : Real.exp 50 ≤ x)
    (hd : 1 ≤ D) (hu : D ≤ Real.log x) (hy : 0 < y) :
    |positiveZeroHead y (phaseHeight x D)| ≤ Real.log x ^ 2 := by
  have ht := phaseHeight_large hx hd
  have hp := log_height_range ht
  have h := reciprocal_gap_400 hRH (by linarith only [ht] : 400 ≤ phaseHeight x D)
  have he : Real.log (phaseHeight x D / (2 * Real.pi)) ≤ Real.log x := by
    linarith only [hp.2, log_phaseHeight_le hx hd hu, hu, hd]
  apply (abs_positiveZeroHead_le hRH hy (by linarith only [ht])).trans
  have hs :=
    div_le_self (sq_nonneg (Real.log (phaseHeight x D / (2 * Real.pi))))
      (by linarith only [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)
  linarith only [h, hs, pow_le_pow_left₀ hp.1 he 2]

/-- For a nearby positive base y ≤ x+√x/D, if the normalized
signed head has magnitude ≤ B, the unnormalized head is at most
√x B + (log x)²/D. Multiply the motion by the reciprocal bound
instead of B, preserving the leading coefficient of B. -/
theorem positiveHead_scale (hRH : RiemannHypothesis) {x D y B : ℝ} (hx : Real.exp 50 ≤ x)
    (hd : 1 ≤ D) (hu : D ≤ Real.log x) (hy : 0 < y) (he : y ≤ x + phaseSpan x D)
    (hb : |positiveZeroHead y (phaseHeight x D)| ≤ B) :
    |Real.sqrt y * positiveZeroHead y (phaseHeight x D)| ≤
      Real.sqrt x * B + Real.log x ^ 2 / D := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)]
  have hs := (Real.sqrt_le_sqrt he).trans (phaseSpan_sqrt_le hx hd)
  apply (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  exact
    add_le_add (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg x))
      (div_le_div_of_nonneg_right (positiveHead_le_log_sq hRH hx hd hu hy) (zero_le_one.trans hd))

/-- If L ≥ 50, D in [1,L] and X ≥ 200L², the elementary
remainder 3 + L²/D is at most one percent of X/D.
Cancel the common denominator and use L² ≥ 50L. -/
private theorem small_phase_scale {D L X : ℝ} (hl : 50 ≤ L) (hd : 1 ≤ D) (hu : D ≤ L)
    (hs : 200 * L ^ 2 ≤ X) : 3 + L ^ 2 / D ≤ 1 / 100 * (X / D) := by
  have he := mul_le_mul_of_nonneg_right hl (zero_le_one.trans (hd.trans hu))
  rw [← mul_div_assoc, le_div_iff₀ (zero_lt_one.trans_le hd), add_mul,
    div_mul_cancel₀ _ (zero_lt_one.trans_le hd).ne']
  linarith only [he, hu, hl, hs]

/-- For x ≥ exp(50) and 1 ≤ D ≤ log x, the logarithmic constant,
normalization cost and reciprocal width sum to at most 0.01√x/D.
Use the lower bound for the width and the quadratic root estimate.
This completes the elementary part of the smoothing budget. -/
theorem phase_elementary_le {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) (hu : D ≤ Real.log x) :
    Real.log (2 * Real.pi) + Real.log x ^ 2 / D + 1 / phaseSpan x D ≤ 1 / 100 * phaseSpan x D := by
  have h₁ := div_le_self zero_le_one (phaseSpan_one hx hd hu)
  have h₂ := small_phase_scale (phase_log_lower hx) hd hu (phase_sqrt_lower hx)
  rw [← phaseSpan] at h₂
  linarith only [h₁, h₂, Analysis.log_two_mul_pi_lt]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
