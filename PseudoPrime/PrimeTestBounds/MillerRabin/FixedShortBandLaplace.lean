/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandChoice

/-! # Laplace transform of a compact terminal solution -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Positive half-line Laplace transform used at the even gamma
rates. Compact support allows any real rate. -/
noncomputable def bandLaplace (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) * f x

/-- Multiplication by the exponential preserves compact support,
hence the Laplace integral is absolutely convergent. -/
theorem BandSource.laplace_integrable {f : ℝ → ℝ} {R : ℝ} (h : BandSource f R) (r : ℝ) :
    MeasureTheory.Integrable (fun x ↦ Real.exp (-r * x) * f x) := by
  have he : Continuous (fun x ↦ Real.exp (-r * x)) :=
    Real.continuous_exp.comp (continuous_id.const_mul (-r))
  exact
    (he.mul h.2.1).integrable_of_hasCompactSupport
      (h.compact.mul_left (f := fun x ↦ Real.exp (-r * x)))

/-- Truncate the integral at the support radius for the terminal
boundary calculation. -/
theorem BandSource.laplace_eq {f : ℝ → ℝ} {R : ℝ} (h : BandSource f R) (r : ℝ) :
    bandLaplace f r = ∫ x in (0 : ℝ)..R, Real.exp (-r * x) * f x := by
  have hi := h.laplace_integrable r
  unfold bandLaplace
  rw [intervalIntegral.integral_of_le h.1, ← Set.Ioc_union_Ioi_eq_Ioi h.1,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
      hi.integrableOn]
  apply add_eq_left.mpr
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [h.2.2.2 x (lt_of_lt_of_le hx (le_abs_self x)), mul_zero]

/-- The integrating factor turns the oscillator equation into a
boundary difference. The vanishing cosine moment kills the slope
at zero, leaving only the central value of the solution. -/
theorem BandSource.laplace_solve {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R) (ha : a ≠ 0)
    (hz : bandMoment f Real.cos a R 0 = 0) (r : ℝ) :
    (r ^ 2 + a ^ 2) * bandLaplace (bandSolve f a R) r =
      bandLaplace f r + r * bandSolve f a R 0 := by
  let u := bandSolve f a R
  let v := bandSlope f a R
  let e := fun x ↦ Real.exp (-r * x)
  have hu := h.solve ha hz
  have he : Continuous e := (Real.continuous_exp.comp (continuous_id.const_mul (-r)))
  have h₁ := (he.mul h.2.1).intervalIntegrable (μ := MeasureTheory.volume) 0 R
  have h₂ := (he.mul hu.2.1).intervalIntegrable (μ := MeasureTheory.volume) 0 R
  change IntervalIntegrable (fun x ↦ e x * f x) MeasureTheory.volume 0 R at h₁
  change IntervalIntegrable (fun x ↦ e x * u x) MeasureTheory.volume 0 R at h₂
  have hd :
    ∀ x ∈ Set.uIcc 0 R,
      HasDerivAt (fun y ↦ e y * (v y + r * u y)) (e x * f x - (r ^ 2 + a ^ 2) * (e x * u x)) x := by
    intro x _
    convert!
      ((hasDerivAt_id' x).const_mul (-r)).exp.fun_mul
        ((bandSlope_deriv h.2.1 ha R x).add ((bandSolve_deriv h.2.1 ha R x).const_mul r)) using
      1
    dsimp only [e, u, v, Pi.add_apply]
    ring
  have hi :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub (h₂.const_mul (r ^ 2 + a ^ 2)))
  have huR : u R = 0 := by
    simp only [u, bandSolve, bandMoment, intervalIntegral.integral_same, mul_zero, sub_zero,
      zero_div]
  have hvR : v R = 0 := by
    simp only [v, bandSlope, bandMoment, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hv0 : v 0 = 0 := by
    simp only [v, bandSlope, hz, zero_mul, Real.sin_zero, neg_zero, mul_zero, sub_zero]
  rw [intervalIntegral.integral_sub h₁ (h₂.const_mul (r ^ 2 + a ^ 2)),
    intervalIntegral.integral_const_mul, huR, hvR, hv0,
    show e 0 = 1 by rw [show e 0 = Real.exp (-r * 0) from rfl, mul_zero, Real.exp_zero]] at hi
  rw [hu.laplace_eq, h.laplace_eq]
  dsimp only [e, u] at hi
  linarith only [hi]

end PseudoPrime.PrimeTestBounds.MillerRabin
