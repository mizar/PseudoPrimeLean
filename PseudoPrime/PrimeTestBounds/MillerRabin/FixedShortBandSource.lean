/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSolve

/-! # Evenness and support of the terminal solution -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- An even continuous forcing with a prescribed support radius.
The radius is nonnegative and only the values on [0,R] are needed
to construct the next compact solution. -/
def BandSource (f : ℝ → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ Continuous f ∧ Function.Even f ∧ ∀ x : ℝ, R < |x| → f x = 0

/-- The prescribed support bound gives compact support on the real line. -/
theorem BandSource.compact {f : ℝ → ℝ} {R : ℝ} (h : BandSource f R) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
  intro x hx
  exact h.2.2.2 x (lt_of_not_ge fun he ↦ hx (abs_le.mp he))

/-- The forcing is integrable by continuity on its compact support. -/
theorem BandSource.integrable {f : ℝ → ℝ} {R : ℝ} (h : BandSource f R) :
    MeasureTheory.Integrable f := by
  exact h.2.1.integrable_of_hasCompactSupport h.compact

private theorem moment_add {f φ : ℝ → ℝ} (hf : Continuous f) (hφ : Continuous φ)
    (a R x : ℝ) :
    (∫ y in (0 : ℝ)..x, f y * φ (y * a)) + bandMoment f φ a R x = bandMoment f φ a R 0 := by
  have h : Continuous (fun y ↦ f y * φ (y * a)) :=
    hf.mul (hφ.comp (continuous_id.mul_const a))
  exact intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

/-- The sine moment is even. The cosine moment is odd when the
forcing has zero cosine moment at the center. -/
theorem BandSource.reflect {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R)
    (hz : bandMoment f Real.cos a R 0 = 0) (x : ℝ) :
    bandMoment f Real.sin a R (-x) = bandMoment f Real.sin a R x ∧
    bandMoment f Real.cos a R (-x) = -bandMoment f Real.cos a R x := by
  have he (φ : ℝ → ℝ) := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    (fun t ↦ f t * φ (t * a))
  have hs := he Real.sin
  have hc := he Real.cos
  simp only [h.2.2.1 _, neg_mul, Real.sin_neg, Real.cos_neg, mul_neg,
    intervalIntegral.integral_neg, neg_zero, intervalIntegral.integral_symm 0 (-x)] at hs hc
  constructor
  · linarith only [hs, moment_add h.2.1 Real.continuous_sin a R x,
      moment_add h.2.1 Real.continuous_sin a R (-x)]
  linarith only [hc, hz, moment_add h.2.1 Real.continuous_cos a R x,
    moment_add h.2.1 Real.continuous_cos a R (-x)]

private theorem moment_zero {f : ℝ → ℝ} {R x : ℝ} (h : BandSource f R)
    (hx : R < x) (φ : ℝ → ℝ) (a : ℝ) : bandMoment f φ a R x = 0 := by
  rw [bandMoment, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le]
  apply neg_eq_zero.mpr
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  rw [h.2.2.2 t (ht.1.trans_le (le_abs_self t)), zero_mul]

/-- A vanishing cosine moment makes the terminal solution even.
Vanishing beyond R then holds on both sides of the support. -/
theorem BandSource.solve {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R) (ha : a ≠ 0)
    (hz : bandMoment f Real.cos a R 0 = 0) : BandSource (bandSolve f a R) R := by
  have he : Function.Even (bandSolve f a R) := by
    intro x
    obtain ⟨hs, hc⟩ := h.reflect hz x
    rw [bandSolve, bandSolve, hs, hc, neg_mul, Real.sin_neg, Real.cos_neg, neg_mul_neg]
  refine ⟨h.1, continuous_iff_continuousAt.mpr fun x ↦
    (bandSolve_deriv h.2.1 ha R x).continuousAt, he, ?_⟩
  intro x hx
  have hx' : bandSolve f a R |x| = bandSolve f a R x := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp]
    rw [abs_of_nonpos hn, he x]
  rw [← hx', bandSolve, moment_zero h hx, moment_zero h hx, mul_zero, mul_zero,
    sub_zero, zero_div]

/-- The vanishing Fourier mode supplies a global compact solution of
the band equation, including differentiability at the origin. -/
theorem BandSource.equation {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R) (ha : a ≠ 0)
    (hz : bandMoment f Real.cos a R 0 = 0) : BandEquation f (bandSolve f a R) (a ^ 2) := by
  have hd := bandSolve_deriv h.2.1 ha R
  refine ⟨(h.solve ha hz).compact, fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (bandSolve f a R) = bandSlope f a R from funext fun x ↦ (hd x).deriv]
  exact bandSlope_deriv h.2.1 ha R

end PseudoPrime.PrimeTestBounds.MillerRabin
