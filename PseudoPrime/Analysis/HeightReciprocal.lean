/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.WeightedHeightAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reciprocal weights for a finite prefix -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At every positive t, the derivative of −1/t is 1/t².
Take the negative of the inverse derivative to obtain the
weight needed in the finite prefix identity. -/
private theorem height_inv_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => -r⁻¹) (1 / t ^ 2) t := by
  have h := ((hasDerivAt_id' t).inv ht.ne').neg
  rw [neg_div, neg_neg] at h
  exact h

/-- The reciprocal square is continuous between a and b for
0 < a ≤ b. The lower bound supplies the nonvanishing condition
used both for the integral formula and its estimate. -/
theorem continuousOn_height_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ ht => pow_ne_zero _ (ha.trans_le ht.1).ne')

/-- For γ ≤ b the contribution to the reciprocal sum is either
the initial value at γ, or the change of the prefix integral
plus the terminal term. Split at a with the endpoint included.
The scalar formula is summed without sorting the heights. -/
private theorem height_inv_piece (v γ a b : ℝ) :
    v / γ =
      (if γ ≤ a then v / γ else 0) + v / b - (if γ ≤ a then v else 0) / a +
        v * (-b⁻¹ - -(max a γ)⁻¹) := by
  by_cases h : γ ≤ a
  · rw [ite_eq_left h, ite_eq_left h, max_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, max_eq_right (le_of_not_ge h)]
    ring

/-- If 0 < a ≤ b and every height is at most b, the finite
reciprocal sum is the initial reciprocal prefix, the two endpoint
corrections, and the integral of the unweighted prefix against 1/t².
Integrate the finite step function using the primitive −1/t.
No ordering or separation of heights is required. -/
theorem height_reciprocal_eq {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : ∀ i ∈ s, γ i ≤ b) :
    (∑ i ∈ s, v i / γ i) =
      FiniteHeightAbel.heightPrefix s γ (fun i => v i / γ i) a + (∑ i ∈ s, v i) / b -
          FiniteHeightAbel.heightPrefix s γ v a / a +
        ∫ t in a..b, FiniteHeightAbel.heightPrefix s γ v t * (1 / t ^ 2) := by
  rw [FiniteHeightAbel.integral_prefix_deriv s γ v hab hb
      (fun _ ht => height_inv_deriv (ha.trans_le ht.1)) (continuousOn_height_inv_sq ha hab)]
  simp only [FiniteHeightAbel.heightPrefix, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => height_inv_piece _ _ _ _

/-- For 0 < a ≤ b the finite prefix multiplied by 1/t² is interval
integrable. Use local integrability of each cutoff and continuity
of the weight. This justifies estimation after the exact identity. -/
theorem integrable_prefix_inv_sq {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun t => FiniteHeightAbel.heightPrefix s γ v t * (1 / t ^ 2))
      MeasureTheory.volume a b := by
  exact
    (FiniteHeightAbel.intervalIntegrable_prefix s γ v a b).mul_continuousOn
      (continuousOn_height_inv_sq ha hab)

end PseudoPrime.Analysis
