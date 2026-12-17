/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandResponse

/-! # A terminal integral solution of the band equation -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The weighted integral from x to the right support endpoint R.
The weight is sine or cosine at angular frequency a. -/
noncomputable def bandMoment (f φ : ℝ → ℝ) (a R x : ℝ) : ℝ :=
  ∫ y in x..R, f y * φ (y * a)

/-- The terminal solution with value and slope zero at R, expressed
in real coordinates to permit evaluation on a rational grid. -/
noncomputable def bandSolve (f : ℝ → ℝ) (a R x : ℝ) : ℝ :=
  (Real.cos (x * a) * bandMoment f Real.sin a R x -
      Real.sin (x * a) * bandMoment f Real.cos a R x) /
    a

/-- The derivative of the terminal solution. The two lower endpoint
terms from differentiating the integrals cancel. -/
noncomputable def bandSlope (f : ℝ → ℝ) (a R x : ℝ) : ℝ :=
  -Real.sin (x * a) * bandMoment f Real.sin a R x - Real.cos (x * a) * bandMoment f Real.cos a R x

private theorem moment_deriv {f φ : ℝ → ℝ} (hf : Continuous f) (hφ : Continuous φ) (a R x : ℝ) :
    HasDerivAt (bandMoment f φ a R) (-(f x * φ (x * a))) x := by
  have h : Continuous (fun y ↦ f y * φ (y * a)) := hf.mul (hφ.comp (continuous_id.mul_const a))
  exact
    intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable x R)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Differentiate the terminal solution without assuming the forcing
is differentiable. Only continuity of the main spline is needed. -/
theorem bandSolve_deriv {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : a ≠ 0) (R x : ℝ) :
    HasDerivAt (bandSolve f a R) (bandSlope f a R x) x := by
  have ht := (hasDerivAt_id' x).mul_const a
  have hs := moment_deriv hf Real.continuous_sin a R x
  have hc := moment_deriv hf Real.continuous_cos a R x
  convert! ((ht.cos.mul hs).sub (ht.sin.mul hc)).div_const a using 1
  rw [eq_div_iff ha]
  unfold bandSlope
  ring

/-- The derivative of the slope recovers the forcing term by the
Pythagorean identity, with squared angular frequency as coefficient. -/
theorem bandSlope_deriv {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : a ≠ 0) (R x : ℝ) :
    HasDerivAt (bandSlope f a R) (f x - a ^ 2 * bandSolve f a R x) x := by
  have ht := (hasDerivAt_id' x).mul_const a
  have hs := moment_deriv hf Real.continuous_sin a R x
  have hc := moment_deriv hf Real.continuous_cos a R x
  convert! (ht.sin.neg.mul hs).sub (ht.cos.mul hc) using 1
  simp only [Pi.neg_apply, bandSolve]
  rw [sq a, mul_assoc a a, mul_div_cancel₀ _ ha]
  linear_combination -f x * Real.sin_sq_add_cos_sq (x * a)

end PseudoPrime.PrimeTestBounds.MillerRabin
