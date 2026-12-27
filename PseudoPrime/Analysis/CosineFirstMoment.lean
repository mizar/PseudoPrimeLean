/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CosineMidpoints
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering a first moment from bounded cosine differences -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- A sample value divided by n differs from frequency m by at most
twice the excess over 2n. This version of the pointwise bound applies
directly to normalized quadrature and is independent of the signal. -/
theorem cosineRule_mode_error {n : ℕ} (hn : 0 < n) (m : ℕ) :
    |(m : ℝ) - cosineSample n m / n| ≤ 2 * max ((m : ℝ) - 2 * n) 0 := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : (m : ℝ) - cosineSample n m / n = (n * (m : ℝ) - cosineSample n m) / n := by
    rw [sub_div, mul_comm, mul_div_cancel_right₀ _ hp.ne']
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (cosineSample_error hn m).trans_eq (by ring)

/-- At any real angle the difference 1 - cos(mθ) lies in [0,2].
This also controls the absolute size in weighted averages. -/
theorem cosine_mode_bound (m : ℕ) (θ : ℝ) : |1 - Real.cos (m * θ)| ≤ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  linarith only [Real.neg_one_le_cos (m * θ)]

/-- Any finite linear rule recovering the mode 2n from its cosine
differences must have coefficient mass at least n. The triangle
inequality and the bound two suffice even for signed weights. -/
theorem cosineRule_weight_lower {n p : ℕ} (w θ : ℕ → ℝ)
    (h : ∑ j ∈ Finset.range p, w j * (1 - Real.cos (((2 * n : ℕ) : ℝ) * θ j)) = ((2 * n : ℕ) : ℝ)) :
    (n : ℝ) ≤ ∑ j ∈ Finset.range p, |w j| := by
  have ht : |((2 * n : ℕ) : ℝ)| ≤ (∑ j ∈ Finset.range p, |w j|) * 2 := by
    rw [← h, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (cosine_mode_bound _ _) (abs_nonneg _)
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_two] at ht
  linarith only [ht]

/-- For a cosine expansion of f on every real angle, summing the
modes after midpoint quadrature gives the rule on f. Distribute
the finite sum and both divisions through the converging series. -/
theorem hasSum_cosineRule {d : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ θ, HasSum (fun m => d m * (1 - Real.cos (m * θ))) (f θ)) (n : ℕ) :
    HasSum (fun m => d m * (cosineSample n m / n)) (cosineRule n f) := by
  let t := cosineMidpoint n
  have hs :=
    hasSum_sum (s := Finset.range n) (f := fun j m =>
      d m * (1 - Real.cos (m * t j)) / (1 - Real.cos (t j))) (a := fun j =>
      f (t j) / (1 - Real.cos (t j))) (fun j _ => (h (t j)).div_const _)
  refine (hs.div_const (n : ℝ)).congr_fun fun m => ?_
  rw [cosineSample, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (fun x : ℝ => x / n) (Finset.sum_congr rfl fun j _ => ?_)
  exact (mul_div_assoc (d m) _ _).symm

/-- With an absolutely summable first moment its positive excess
over any degree cutoff is summable. This discharges convergence
of the tail used by the midpoint error bound. -/
private theorem summable_cosine_excess {d : ℕ → ℝ} {M : ℝ} (hs : HasSum (fun m => d m * (m : ℝ)) M)
    (n : ℕ) : Summable (fun m => |d m| * max ((m : ℝ) - 2 * n) 0) := by
  refine
    Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (le_max_right _ _)) (fun m => ?_)
      (summable_norm_iff.mpr hs.summable)
  rw [Real.norm_eq_abs, abs_mul, show |(m : ℝ)| = m from abs_of_nonneg (Nat.cast_nonneg m)]
  exact
    mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (mul_nonneg zero_le_two (Nat.cast_nonneg n))) (Nat.cast_nonneg m))
      (abs_nonneg _)

/-- For real signed coefficients d with first moment M, quadrature
of the cosine differences incurs at most twice the absolute first
moment beyond 2n after subtracting that cutoff. Combine the series
identity with the mode estimate before bounding the entire sum. -/
theorem cosineRule_error {n : ℕ} (hn : 0 < n) {d : ℕ → ℝ} {M : ℝ} {f : ℝ → ℝ}
    (h : ∀ θ, HasSum (fun m => d m * (1 - Real.cos (m * θ))) (f θ))
    (hs : HasSum (fun m => d m * (m : ℝ)) M) :
    |M - cosineRule n f| ≤ 2 * ∑' m, |d m| * max ((m : ℝ) - 2 * n) 0 := by
  have ht := (summable_cosine_excess hs n).hasSum.mul_left (2 : ℝ)
  rw [← Real.norm_eq_abs]
  refine (hs.sub (hasSum_cosineRule h n)).norm_le_of_bounded ht fun m => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (cosineRule_mode_error hn m) (abs_nonneg _)

/-- Replacing exact values by g with uniform error δ at the nodes
adds at most nδ to the tail estimate. Apply the stability bound
to the full quadrature after using the first moment expansion. -/
theorem cosineRule_approx_error {n : ℕ} (hn : 0 < n) {d : ℕ → ℝ} {M δ : ℝ} {f g : ℝ → ℝ}
    (h : ∀ θ, HasSum (fun m => d m * (1 - Real.cos (m * θ))) (f θ))
    (hs : HasSum (fun m => d m * (m : ℝ)) M)
    (he : ∀ j < n, |f (cosineMidpoint n j) - g (cosineMidpoint n j)| ≤ δ) :
    |M - cosineRule n g| ≤ (2 * ∑' m, |d m| * max ((m : ℝ) - 2 * n) 0) + n * δ := by
  exact
    (abs_sub_le M (cosineRule n f) (cosineRule n g)).trans
      (add_le_add (cosineRule_error hn h hs) (cosineRule_stability hn he))

end PseudoPrime.Analysis
