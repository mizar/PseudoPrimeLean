/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Geometric bounds for the rounded spline decay -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rounded contraction preserves a uniform error bound of `40961 / 4`.
The previous error is multiplied by `40959 / 40961` and rounding adds at most one half. -/
private theorem decay_step_error (a : ℤ) (x : ℚ) (h : |(a : ℚ) - x| ≤ 40961 / 4) :
    |(refinedRoundQuotient (40959 * a) 40961 : ℚ) - x * (40959 / 40961)| ≤ 40961 / 4 := by
  let r : ℚ := 40959 / 40961
  let z : ℚ := refinedRoundQuotient (40959 * a) 40961
  have hr : 0 ≤ r := by norm_num only [r]
  have hcast : ((40959 * a : ℤ) : ℚ) / (40961 : ℕ) = r * a := by
    rw [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat]
    unfold r
    ring
  have hround := refined_round_error_le (40959 * a) (d := 40961) (by decide)
  rw [hcast] at hround
  have hfactor : r * (a : ℚ) - x * r = r * ((a : ℚ) - x) := by ring
  calc
    |z - x * r| ≤ |z - r * a| + |r * a - x * r| := abs_sub_le _ _ _
    _ = |z - r * a| + r * |(a : ℚ) - x| := by rw [hfactor, abs_mul, abs_of_nonneg hr]
    _ ≤ 1 / 2 + r * (40961 / 4) := add_le_add hround (mul_le_mul_of_nonneg_left h hr)
    _ = 40961 / 4 := by norm_num only [r]

/-- Each of the 222,719 decay heights is within `40961 / 4` integer height units
of the geometric sequence with the same bridge sample. -/
theorem refined_decay_geometric_error (k : ℕ) (hk : k < 222719) :
    |(refinedSplineSample (66561 + k) : ℚ) - 304696347018533 * (40959 / 40961 : ℚ) ^ k| ≤
      40961 / 4 := by
  induction k with
  | zero =>
    rw [Nat.add_zero, refined_spline_bridge, pow_zero, mul_one]
    norm_num only
  | succ k
    ih =>
    have hstep :=
      refined_spline_sample_decay (i := 66561 + k) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left hk 66561)
    rw [Nat.add_succ, hstep, pow_succ, ← mul_assoc]
    exact decay_step_error _ _ (ih ((Nat.lt_succ_self k).trans hk))

/-- A nonnegative geometric weight sends the uniform pointwise rounding error
to the weight's geometric sum. This bounds the decay tail without enumerating its samples. -/
theorem refined_decay_weighted_lower {len : ℕ} (hlen : len ≤ 222719) {q : ℝ} (hq : 0 ≤ q) :
    304696347018533 * (∑ k ∈ Finset.range len, (q * (40959 / 40961)) ^ k) -
        (40961 / 4) * (∑ k ∈ Finset.range len, q ^ k) ≤
      ∑ k ∈ Finset.range len, (refinedSplineSample (66561 + k) : ℝ) * q ^ k := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun k hk ↦ ?_)
  have hrat :=
    (abs_le.mp (refined_decay_geometric_error k ((Finset.mem_range.mp hk).trans_le hlen))).1
  have hreal :
    -(40961 / 4 : ℝ) ≤
      (refinedSplineSample (66561 + k) : ℝ) - 304696347018533 * (40959 / 40961 : ℝ) ^ k := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_intCast,
      Rat.cast_mul, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hl :
    304696347018533 * (40959 / 40961 : ℝ) ^ k - 40961 / 4 ≤
      (refinedSplineSample (66561 + k) : ℝ) := by
    linarith only [hreal]
  calc
    _ = (304696347018533 * (40959 / 40961 : ℝ) ^ k - 40961 / 4) * q ^ k := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (pow_nonneg hq _)

end PseudoPrime.PrimeTestBounds.MillerRabin
