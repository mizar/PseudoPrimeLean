/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.FourierL2Integral
public import PseudoPrime.Analysis.AngularFourier
import Mathlib.Tactic.Ring

/-! # Products and shifted correlations at angular frequency -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The angular transform at t equals the ordinary Fourier integral at
t/(2π). Reorder the real phase before cancelling 2π. This fixes the
normalization needed for the correlation identity. -/
theorem angularFourier_eq_fourier (f : ℝ → ℂ) (t : ℝ) :
    angularFourier f t = FourierTransform.fourier f (t / (2 * Real.pi)) := by
  rw [angularFourier, Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have h : -2 * Real.pi * y * (t / (2 * Real.pi)) = -(y * t) := by
    rw [neg_mul, neg_mul, neg_mul, mul_comm (2 * Real.pi), mul_assoc,
      mul_div_cancel₀ t (mul_pos zero_lt_two Real.pi_pos).ne']
  simp only [h, smul_eq_mul, angularPhase, mul_comm (f y)]

/-- For complex functions f and g in both L¹ and L² on ℝ, the product
of their angular transforms, with the second factor conjugated, is
integrable. Use the L² estimate and the change of scale by 2π. -/
theorem integrable_angular_mul_conj {f g : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) (hg : MeasureTheory.Integrable g)
    (hg₂ : MeasureTheory.MemLp g 2) :
    MeasureTheory.Integrable
      (fun t => angularFourier f t * starRingEnd ℂ (angularFourier g t)) := by
  have h := (memLp_fourier_integral hf hf₂).integrable_mul (memLp_fourier_integral hg hg₂).star
  simp only [angularFourier_eq_fourier]
  exact h.comp_div (mul_pos zero_lt_two Real.pi_pos).ne'

/-- For f and g both integrable and square integrable, the integral of
their transformed product with the second factor conjugated equals 2π
times the original product integral. Rescale Plancherel from ordinary
frequencies to angular frequencies. -/
theorem integral_angular_mul_conj {f g : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) (hg : MeasureTheory.Integrable g)
    (hg₂ : MeasureTheory.MemLp g 2) :
    (∫ t, angularFourier f t * starRingEnd ℂ (angularFourier g t)) =
      (2 * Real.pi) • ∫ t, f t * starRingEnd ℂ (g t) := by
  have h :=
    MeasureTheory.Measure.integral_comp_div
      (fun t => FourierTransform.fourier f t * starRingEnd ℂ (FourierTransform.fourier g t))
      (2 * Real.pi)
  rw [abs_of_pos (mul_pos zero_lt_two Real.pi_pos), integral_fourier_mul_conj hf hf₂ hg hg₂] at h
  simpa only [angularFourier_eq_fourier] using h

/-- Modulation of f by any real angular frequency h keeps it in L².
Measurability follows from integrability, and the phase has unit norm.
This handles the first factor of a shifted correlation. -/
theorem memLp_angular_phase {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) (h : ℝ) :
    MeasureTheory.MemLp (fun t => f t * angularPhase t h) 2 := by
  apply hf₂.mono (integrable_phase hf h).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by rw [norm_mul, norm_angularPhase, mul_one]

/-- For f in L¹ and L² the integral of its shifted angular transform
times the conjugate of its unshifted transform converges absolutely at
every shift h. Modulate the original signal instead of translating
the frequency axis in the integrability proof. -/
theorem integrable_angular_correlation {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) (h : ℝ) :
    MeasureTheory.Integrable
      (fun t => angularFourier f (t + h) * starRingEnd ℂ (angularFourier f t)) := by
  simpa only [angularFourier_modulate, add_comm h] using
    integrable_angular_mul_conj (integrable_phase hf h) (memLp_angular_phase hf hf₂ h) hf hf₂

/-- For f integrable and square integrable, the angular correlation
at every real shift h is 2π times the transform of the squared norm.
Use modulation in Plancherel, then remove the complex conjugate.
This identity works for arbitrary complex signals without pointwise
continuity or an assumption on absolute convergence of their transforms. -/
theorem integral_angular_correlation {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) (h : ℝ) :
    (∫ t, angularFourier f (t + h) * starRingEnd ℂ (angularFourier f t)) =
      (2 * Real.pi) • angularFourier (fun y => ((‖f y‖ ^ 2 : ℝ) : ℂ)) h := by
  have he := integral_angular_mul_conj (integrable_phase hf h) (memLp_angular_phase hf hf₂ h) hf hf₂
  simp only [angularFourier_modulate, add_comm h] at he
  rw [he, angularFourier]
  apply congrArg ((2 * Real.pi) • ·)
  apply MeasureTheory.integral_congr_ae
  exact
    Filter.Eventually.of_forall fun t => by
      change f t * angularPhase t h * starRingEnd ℂ (f t) = ((‖f t‖ ^ 2 : ℝ) : ℂ) * angularPhase t h
      rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end PseudoPrime.Analysis
