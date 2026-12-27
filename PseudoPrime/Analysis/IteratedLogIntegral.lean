/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IteratedLogWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integrating the iterated logarithm weight -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At t ≥ 32 the derivative of the square of log log log t
is twice the phase weight divided by t. Differentiate the three
positive logarithm arguments in order to fix the coefficient exactly. -/
theorem tripleLog_sq_deriv {t : ℝ} (ht : 32 ≤ t) :
    HasDerivAt (fun s => tripleLog s ^ 2) (2 * phaseLogWeight t / t) t := by
  have hp := phase_logs_pos ht
  have h₀ : 0 < t := by linarith only [ht]
  have h := (((Real.hasDerivAt_log h₀.ne').log hp.1.ne').log hp.2.ne').pow 2
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  have he :
    2 * phaseLogWeight t / t =
      2 * Real.log (Real.log (Real.log t)) * (t⁻¹ / Real.log t / Real.log (Real.log t)) := by
    rw [phaseLogWeight, tripleLog]
    ring
  rw [he]
  exact h

/-- For t ≥ 32 the phase weight is continuous at t. Use positivity
of the first two logarithms both for the nested logarithms and for
the denominator. This justifies integration of the exact derivative. -/
theorem continuousAt_phaseLogWeight {t : ℝ} (ht : 32 ≤ t) : ContinuousAt phaseLogWeight t := by
  have hp := phase_logs_pos ht
  have h₀ : 0 < t := by linarith only [ht]
  have h := Real.continuousAt_log h₀.ne'
  have h₂ := h.log hp.1.ne'
  exact (h₂.log hp.2.ne').div (h.mul h₂) (mul_pos hp.1 hp.2).ne'

/-- Between 32 ≤ a ≤ b the integral of the phase weight divided
by t is half the increment of the squared triple logarithm.
Use the continuous derivative in the fundamental theorem and move
the factor two outside. -/
theorem integral_phaseLogWeight {a b : ℝ} (ha : 32 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, phaseLogWeight t / t) = (tripleLog b ^ 2 - tripleLog a ^ 2) / 2 := by
  have h : ContinuousOn (fun t => 2 * phaseLogWeight t / t) (Set.Icc a b) := by
    intro t ht
    have hp := ha.trans ht.1
    have hn : 0 < t := by linarith only [hp]
    exact
      ((continuousAt_const.mul (continuousAt_phaseLogWeight hp)).div continuousAt_id
          hn.ne').continuousWithinAt
  have he :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => tripleLog t ^ 2)
      (fun _ ht => tripleLog_sq_deriv (ha.trans ((Set.uIcc_of_le hab ▸ ht).1)))
      (h.intervalIntegrable_of_Icc hab)
  simp only [mul_div_assoc, intervalIntegral.integral_const_mul] at he
  linarith only [he]

/-- Given t positive, an upper bound K times the logarithmic
weight on |g|/t induces the corresponding pointwise bound for
the integrand. Divide by t once more with its sign fixed. -/
private theorem log_weight_piece {t g K : ℝ} (ht : 0 < t) (h : |g| / t ≤ K * phaseLogWeight t) :
    |g * (1 / t ^ 2)| ≤ K * (phaseLogWeight t / t) := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos ht 2)), ← mul_div_assoc, ← mul_div_assoc,
    mul_one, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right h ht.le

/-- For 32 ≤ a ≤ b, if g/t² is integrable and |g|/t is bounded
by K times the logarithmic weight throughout, the integral of g/t²
has magnitude at most K/2 times the increment of the squared triple
logarithm. Compare absolute values before integrating the weight. -/
theorem abs_phaseLog_integral {g : ℝ → ℝ} {a b K : ℝ} (ha : 32 ≤ a) (hab : a ≤ b)
    (hi : IntervalIntegrable (fun t => g t * (1 / t ^ 2)) MeasureTheory.volume a b)
    (hg : ∀ t ∈ Set.Icc a b, |g t| / t ≤ K * phaseLogWeight t) :
    |∫ t in a..b, g t * (1 / t ^ 2)| ≤ K * ((tripleLog b ^ 2 - tripleLog a ^ 2) / 2) := by
  have hk : ContinuousOn (fun t => K * (phaseLogWeight t / t)) (Set.Icc a b) := by
    intro t ht
    have hp := ha.trans ht.1
    have hn : 0 < t := by linarith only [hp]
    exact
      (continuousAt_const.mul
          ((continuousAt_phaseLogWeight hp).div continuousAt_id hn.ne')).continuousWithinAt
  rw [← integral_phaseLogWeight ha hab, ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  exact
    intervalIntegral.integral_mono_on hab hi.abs (hk.intervalIntegrable_of_Icc hab) fun t ht =>
      log_weight_piece (by linarith only [ha, ht.1]) (hg t ht)

/-- For 32 ≤ a ≤ b and log b ≥ 25, twice the final weight
is at most the initial squared triple logarithm. Use the rational
lower bound at 32 and the upper bound 1/log b for the doubled weight.
This absorbs the full boundary term without a new constant. -/
theorem phaseLog_endpoint {a b : ℝ} (ha : 32 ≤ a) (hab : a ≤ b) (hb : 25 ≤ Real.log b) :
    2 * phaseLogWeight b ≤ tripleLog a ^ 2 := by
  have h := one_div_le_one_div_of_le (by norm_num only) hb
  have h₀ := pow_le_pow_left₀ (by norm_num only) (tripleLog_lower_32 ha) 2
  linarith only [phaseLogWeight_le (ha.trans hab), h, h₀]

/-- For 32 ≤ a ≤ b, log b ≥ 25 and K ≥ 0, let g/t² be integrable
and |g|/t ≤ K times the phase weight throughout. Then twice the
absolute terminal prefix plus integral, grouped before taking the
absolute value, is at most K times (log log log b)².
Subtract the initial square before absorbing the endpoint. -/
theorem abs_phaseLog_tail {g : ℝ → ℝ} {a b K : ℝ} (ha : 32 ≤ a) (hab : a ≤ b) (hb : 25 ≤ Real.log b)
    (hk : 0 ≤ K) (hi : IntervalIntegrable (fun t => g t * (1 / t ^ 2)) MeasureTheory.volume a b)
    (hg : ∀ t ∈ Set.Icc a b, |g t| / t ≤ K * phaseLogWeight t) :
    2 * |g b / b + ∫ t in a..b, g t * (1 / t ^ 2)| ≤ K * tripleLog b ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two).trans
  rw [abs_div, abs_of_pos (show 0 < b by linarith only [ha, hab])]
  have h := add_le_add (hg b ⟨hab, le_rfl⟩) (abs_phaseLog_integral ha hab hi hg)
  linarith only [h, mul_le_mul_of_nonneg_left (phaseLog_endpoint ha hab hb) hk]

end PseudoPrime.Analysis
