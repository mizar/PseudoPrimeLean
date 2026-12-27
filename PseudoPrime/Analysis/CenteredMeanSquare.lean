/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CenteredMeanIntegral
public import PseudoPrime.Analysis.AffineMeanSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted mean square on the enlarged support interval -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For radius r, offset c and original integration interval [a,b],
integrate (c+t) times the squared norm of the centered average of f on
[a−r,b+r]. This scalar is the signed correlation integral before the
normalization by the cube of the logarithmic scale. -/
noncomputable def centeredMass (r c a b : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ t in Set.Icc (a - r) (b + r), (c + t) * ‖centeredMean r f t‖ ^ 2

/-- If c+a−r is nonnegative, the integral defining the centered mass
is nonnegative, with no regularity hypothesis on f. Use the smallest
value of the weight on the enlarged closed interval. -/
theorem centeredMass_nonneg {a b c r : ℝ} (hp : 0 ≤ c + (a - r)) (f : ℝ → ℂ) :
    0 ≤ centeredMass r c a b f := by
  unfold centeredMass
  exact
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht =>
      mul_nonneg (hp.trans (add_le_add_right ht.1 c)) (sq_nonneg _)

/-- Let a ≤ b, r > 0 and c+a−r > 0. For any locally interval integrable
complex f vanishing outside [a,b], the squared norm of its integral
is at most the centered mass times the logarithm of the endpoint
ratio. First preserve the integral by averaging, then apply weighted
Cauchy-Schwarz. Both choices of offset in the shift argument use this. -/
theorem norm_integral_sq_le_centeredMass {f : ℝ → ℂ} {a b c r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hp : 0 < c + (a - r)) (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (hz : ∀ t, t ∉ Set.Icc a b → f t = 0) :
    ‖∫ t, f t‖ ^ 2 ≤ Real.log ((c + (b + r)) / (c + (a - r))) * centeredMass r c a b f := by
  rw [← integral_centeredMean_of_support hr hab hf hz]
  exact
    norm_integral_affine_sq_le (by linarith only [hab, hr]) hp
      (continuous_centeredMean hf r).continuousOn

/-- For arbitrary locally interval integrable complex f, if each translated
integral over [a,b] is within d of z and c+a > 0, weighted Cauchy-Schwarz
bounds the excess of the norm of z over d. This version does not require
a support bound and allows cancellation on deleted tails. -/
theorem norm_sub_le_affine_sqrt {f : ℝ → ℂ} {a b c r d : ℝ} {z : ℂ} (hr : 0 < r) (hab : a ≤ b)
    (hp : 0 < c + a) (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (hd : ∀ s ∈ Set.Icc (-r) r, ‖(∫ u in a + s..b + s, f u) - z‖ ≤ d) :
    ‖z‖ - d ≤
      Real.sqrt
        (Real.log ((c + b) / (c + a)) *
          ∫ t in Set.Icc a b, (c + t) * ‖centeredMean r f t‖ ^ 2) := by
  have he := integral_centeredMean_close hr hf hd
  rw [norm_sub_rev] at he
  have h := (norm_sub_norm_le _ _).trans he
  apply
    le_trans _
      (Real.le_sqrt_of_sq_le
        (norm_integral_affine_sq_le hab hp (continuous_centeredMean hf r).continuousOn))
  linarith only [h]

end PseudoPrime.Analysis
