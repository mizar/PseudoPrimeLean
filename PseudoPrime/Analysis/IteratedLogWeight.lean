/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.HeightReciprocal
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A logarithmic weight for the phase prefix -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The logarithm iterated three times, used at real heights
t ≥ 32 and at the base x. On this domain it is positive and
its square supplies an explicit primitive for the phase estimate. -/
noncomputable def tripleLog (t : ℝ) : ℝ :=
  Real.log (Real.log (Real.log t))

/-- At t ≥ 32 use log log log t divided by log t times log log t.
This positive weight equals t/2 times the derivative of the squared
triple logarithm. It converts a bound with logarithmic factors into
a pointwise estimate with the proposed order. -/
noncomputable def phaseLogWeight (t : ℝ) : ℝ :=
  tripleLog t / (Real.log t * Real.log (Real.log t))

/-- For t ≥ 32 the first logarithm is at least 3.46.
Expand log 32 and use the rational lower bound for log 2.
This puts the second logarithm inside the certified interval. -/
theorem log_lower_32 {t : ℝ} (ht : 32 ≤ t) : 173 / 50 ≤ Real.log t := by
  have h := Real.log_le_log (by norm_num only) ht
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num only, Real.log_pow, Nat.cast_ofNat] at h
  linarith only [h, Real.log_two_gt_d9]

/-- For t ≥ 32 the second logarithm is at least 1.23. Apply
monotonicity at 3.46 after certifying the rational Taylor bracket.
This supplies the positive denominator in the phase weight. -/
theorem log_log_lower_32 {t : ℝ} (ht : 32 ≤ t) : 123 / 100 ≤ Real.log (Real.log t) := by
  have h :=
    (rationalLogIntervalCheck_sound (N := 173 / 50) (j := 2) (n := 6) (lo := 123 / 100) (hi := 2)
        (by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h.trans (Real.log_le_log (by norm_num only) (log_lower_32 ht))

/-- For t ≥ 32 the triple logarithm is at least one fifth.
The second rational bracket at 1.23 leaves room to absorb the
terminal phase term in the definite integral of the weight. -/
theorem tripleLog_lower_32 {t : ℝ} (ht : 32 ≤ t) : 1 / 5 ≤ tripleLog t := by
  have h :=
    (rationalLogIntervalCheck_sound (N := 123 / 100) (j := 0) (n := 7) (lo := 1 / 5) (hi := 1)
        (by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  exact h.trans (Real.log_le_log (by norm_num only) (log_log_lower_32 ht))

/-- At L ≥ 50, log log L is at least 1.3. Use two rational
logarithm comparisons, at 50 and at 15/4. This is the numerical
room needed for the low zero term when L = log x. -/
theorem log_log_lower_50 {L : ℝ} (hl : 50 ≤ L) : 13 / 10 ≤ Real.log (Real.log L) := by
  have h₁ :=
    (rationalLogIntervalCheck_sound (N := 50) (j := 6) (n := 6) (lo := 15 / 4) (hi := 4)
        (by decide +kernel)).1
  have h₂ :=
    (rationalLogIntervalCheck_sound (N := 15 / 4) (j := 2) (n := 4) (lo := 13 / 10) (hi := 2)
        (by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h₁ h₂
  have h := h₁.trans (Real.log_le_log (by norm_num only) hl)
  exact h₂.trans (Real.log_le_log (by norm_num only) h)

/-- For t ≥ 32 the logarithm and second logarithm are positive.
Use the lower rational bounds for the weight and its derivative. -/
theorem phase_logs_pos {t : ℝ} (ht : 32 ≤ t) : 0 < Real.log t ∧ 0 < Real.log (Real.log t) := by
  exact
    ⟨lt_of_lt_of_le (by norm_num only) (log_lower_32 ht),
      lt_of_lt_of_le (by norm_num only) (log_log_lower_32 ht)⟩

/-- On the interval t ≥ 32 the phase weight is strictly positive.
Apply the three lower bounds to justify division by the weight
when defining the measured scale. -/
theorem phaseLogWeight_pos {t : ℝ} (ht : 32 ≤ t) : 0 < phaseLogWeight t := by
  have hp := phase_logs_pos ht
  exact div_pos (lt_of_lt_of_le (by norm_num only) (tripleLog_lower_32 ht)) (mul_pos hp.1 hp.2)

/-- For t ≥ 32, twice the phase weight is at most 1/log t.
Apply log z ≤ z/2 at z = log log t using the tangent at 2.
This controls the upper endpoint of the prefix integral. -/
theorem phaseLogWeight_le {t : ℝ} (ht : 32 ≤ t) : 2 * phaseLogWeight t ≤ 1 / Real.log t := by
  have hp := phase_logs_pos ht
  have h := Real.log_le_sub_one_of_pos (div_pos hp.2 zero_lt_two)
  rw [Real.log_div hp.2.ne' (by norm_num only)] at h
  rw [phaseLogWeight, tripleLog, ← mul_div_assoc, div_le_iff₀ (mul_pos hp.1 hp.2), ← mul_assoc,
    div_mul_cancel₀ _ hp.1.ne', one_mul]
  linarith only [h, Real.log_two_lt_d9]

end PseudoPrime.Analysis
