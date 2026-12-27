/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.HeightReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integration for reciprocal prefixes with a power bound -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Over 0 < a ≤ b with c positive, the integral of t^(−c−1)
is (a^(−c)−b^(−c))/c. The interval avoids zero. Keep the terminal
term to cancel the upper prefix in the subsequent estimate. -/
private theorem integral_height_power {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    (∫ t in a..b, t ^ (-c - 1)) = (a ^ (-c) - b ^ (-c)) / c := by
  have hz : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => (not_le.mpr ha) h.1
  have hn : -c - 1 ≠ -1 := by linarith only [hc]
  rw [integral_rpow (Or.inr ⟨hn, hz⟩), sub_add_cancel, div_neg, ← neg_div, neg_sub]

/-- For t > 0, bounding |g|/t by B t^(−c) bounds the weighted
absolute value by B t^(−c−1). Cancel a single factor t before
integrating. No regularity of g is needed for this step. -/
private theorem abs_height_piece {t g B c : ℝ} (ht : 0 < t) (hh : |g| / t ≤ B * t ^ (-c)) :
    |g * (1 / t ^ 2)| ≤ B * t ^ (-c - 1) := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos ht 2)), Real.rpow_sub_one ht.ne', ←
    mul_div_assoc, ← mul_div_assoc, mul_one, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right hh ht.le

/-- On 0 < a ≤ b let g/t² be integrable and |g(t)|/t ≤ B t^(−c)
with c positive. The absolute integral against t⁻² is bounded by
B(a^(−c)−b^(−c))/c. Compare integrands and integrate the real power
to retain both endpoints. -/
theorem abs_height_integral_le {g : ℝ → ℝ} {a b B c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hi : IntervalIntegrable (fun t => g t * (1 / t ^ 2)) MeasureTheory.volume a b)
    (hg : ∀ t ∈ Set.Icc a b, |g t| / t ≤ B * t ^ (-c)) :
    |∫ t in a..b, g t * (1 / t ^ 2)| ≤ B * ((a ^ (-c) - b ^ (-c)) / c) := by
  have hk : ContinuousOn (fun t : ℝ => B * t ^ (-c - 1)) (Set.Icc a b) :=
    continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const t _ (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  rw [← integral_height_power ha hab hc, ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  exact
    intervalIntegral.integral_mono_on hab hi.abs (hk.intervalIntegrable_of_Icc hab) fun t ht =>
      abs_height_piece (ha.trans_le ht.1) (hg t ht)

/-- When 0 < c ≤ 1 and both B and z are nonnegative, the
endpoint Bz is absorbed by the negative term −Bz/c. This keeps
the coefficient of the lower endpoint at 1/c. -/
private theorem height_endpoint_cancel {B c z : ℝ} (hb : 0 ≤ B) (hc : 0 < c) (hc' : c ≤ 1)
    (hz : 0 ≤ z) (x : ℝ) : B * z + B * ((x - z) / c) ≤ B * x / c := by
  rw [← mul_div_assoc, le_div_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  linarith only [mul_le_mul_of_nonneg_left hc' (mul_nonneg hb hz)]

/-- For a real prefix g with integrable g/t² on 0 < a ≤ b, assume
|g(t)|/t ≤ B t^(−c) throughout and 0 < c ≤ 1 with B nonnegative.
Then the terminal prefix divided by b plus the integral has magnitude
at most B a^(−c)/c. Combine the two endpoint contributions before
dropping the nonpositive term. -/
theorem abs_height_tail_le {g : ℝ → ℝ} {a b B c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : 0 ≤ B)
    (hc : 0 < c) (hc' : c ≤ 1)
    (hi : IntervalIntegrable (fun t => g t * (1 / t ^ 2)) MeasureTheory.volume a b)
    (hg : ∀ t ∈ Set.Icc a b, |g t| / t ≤ B * t ^ (-c)) :
    |g b / b + ∫ t in a..b, g t * (1 / t ^ 2)| ≤ B * a ^ (-c) / c := by
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (ha.trans_le hab)]
  have h := add_le_add (hg b ⟨hab, le_rfl⟩) (abs_height_integral_le ha hab hc hi hg)
  exact h.trans (height_endpoint_cancel hb hc hc' (Real.rpow_nonneg (ha.le.trans hab) _) _)

end PseudoPrime.Analysis
