/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadLow32
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counting zeros below height 100 using a sixth degree polynomial -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At index n and rational height q the test checks q > 0 and
q ≤ 17.06 times the degree-six exponential polynomial at 6.28n/q.
It uses rational arithmetic only. Each check controls the main
term in the zero count on the whole interval from zero to q. -/
def countCurveCheck (n : ℕ) (q : ℚ) : Prop :=
  0 < q ∧ q ≤ 1706 / 100 * ∑ j ∈ Finset.range 7, ((628 / 100 : ℚ) * n / q) ^ j / (j.factorial : ℚ)

instance (n : ℕ) (q : ℚ) : Decidable (countCurveCheck n q) := by
  unfold countCurveCheck
  infer_instance

/-- For nonnegative z, 17.06 times the degree-six exponential
sum is at most 2π exp(1+z). Use the positive Taylor remainder
and the rational lower bounds for π and exp(1). -/
private theorem count_exp_six {z : ℝ} (hz : 0 ≤ z) :
    1706 / 100 * (∑ j ∈ Finset.range 7, z ^ j / (j.factorial : ℝ)) ≤
      2 * Real.pi * Real.exp (1 + z) := by
  have hp : 628 / 100 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d6]
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := mul_le_mul hp he (by norm_num only) (mul_pos zero_lt_two Real.pi_pos).le
  rw [Real.exp_add, ← mul_assoc]
  exact
    (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz 7)
          (by norm_num only : (0 : ℝ) ≤ 1706 / 100)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h]) (Real.exp_pos z).le)

/-- If the check passes at n,q and 0 < t ≤ q, the main term
log t − log(2π) − 1 is at most 2πn/t. Cast the single rational
inequality and use monotonicity in the exponent. The same certificate
covers the entire gap before the next possible counted zero. -/
theorem countCurveCheck_sound {n : ℕ} {q : ℚ} (hc : countCurveCheck n q) {t : ℝ} (ht : 0 < t)
    (hq : t ≤ q) : Real.log t - Real.log (2 * Real.pi) - 1 ≤ 2 * Real.pi * n / t := by
  have hp := mul_pos zero_lt_two Real.pi_pos
  have h := (Rat.cast_le (K := ℝ)).mpr hc.2
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_pow,
    Rat.cast_natCast] at h
  have he :=
    count_exp_six
      (div_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 628 / 100) (Nat.cast_nonneg n))
        (ht.le.trans hq))
  have hh : 628 / 100 * n / (q : ℝ) ≤ 2 * Real.pi * n / t :=
    div_le_div₀ (mul_nonneg hp.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) (Nat.cast_nonneg _)) ht hq
  have hu :=
    (hq.trans h).trans
      (he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl hh)) hp.le))
  have hl := Real.log_le_log ht hu
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  linarith only [hl]

/-- Up to height 100 the two-sided leading count is at most 58.
Use the final rational test at n = 29. This covers the endpoint
after the twenty-ninth zero without another zero bracket. -/
theorem count_log_100 {t : ℝ} (ht : 0 < t) (ht' : t ≤ 100) :
    Real.log t - Real.log (2 * Real.pi) - 1 ≤ 2 * Real.pi * (29 : ℕ) / t := by
  exact
    countCurveCheck_sound (q := 100) (by decide +kernel) ht
      (by simpa only [Rat.cast_ofNat] using ht')

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
