/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortUnitBand
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Angular transforms of the auxiliary differential equations -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A compact solution of u'' + ρu = f on the whole real line.
The derivative condition includes the origin and the support endpoints,
so the Fourier identity needs no extra boundary terms. -/
def BandEquation (f u : ℝ → ℝ) (ρ : ℝ) : Prop :=
  HasCompactSupport u ∧ Differentiable ℝ u ∧ ∀ x : ℝ, HasDerivAt (deriv u) (f x - ρ * u x) x

/-- The angular Fourier transform is linear in two integrable real
inputs. The real coefficients are also used for the auxiliary tests. -/
theorem angular_linear {f g : ℝ → ℝ} (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable g) (a b t : ℝ) :
    splineAngularFourier (fun x ↦ a * f x + b * g x) t =
      a * splineAngularFourier f t + b * splineAngularFourier g t := by
  rw [spline_angular_integral, spline_angular_integral, spline_angular_integral, ←
    MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ←
    MeasureTheory.integral_add ((spline_angular_integrable hf t).const_mul (a : ℂ))
      ((spline_angular_integrable hg t).const_mul (b : ℂ))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  push_cast
  ring

/-- Differentiation multiplies the angular Fourier transform by it.
The frequency normalization cancels the factor of two pi. -/
theorem angular_derivative {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (hd : Differentiable ℝ f)
    (hi : MeasureTheory.Integrable (deriv f)) (t : ℝ) :
    splineAngularFourier (deriv f) t = Complex.I * t * splineAngularFourier f t := by
  have he : deriv (fun x ↦ (f x : ℂ)) = fun x ↦ Complex.ofReal (deriv f x) :=
    funext fun x ↦ (hd x).hasDerivAt.ofReal_comp.deriv
  have hd' : Differentiable ℝ (fun x ↦ (f x : ℂ)) := fun x ↦
    (hd x).hasDerivAt.ofReal_comp.differentiableAt
  have hf' : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) := hf.ofReal
  have h :=
    Real.fourier_deriv hf' hd'
      (by
        rw [he]; exact hi.ofReal)
  rw [he] at h
  simp only [splineAngularFourier, h, smul_eq_mul]
  push_cast
  rw [mul_comm (2 * (Real.pi : ℂ)) Complex.I, mul_assoc Complex.I,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]

/-- A compact solution is integrable, as is its first derivative.
These two integrals permit two applications of the derivative rule. -/
theorem BandEquation.integrals {f u : ℝ → ℝ} {ρ : ℝ} (h : BandEquation f u ρ) :
    MeasureTheory.Integrable u ∧ MeasureTheory.Integrable (deriv u) := by
  have hd : Differentiable ℝ (deriv u) := fun x ↦ (h.2.2 x).differentiableAt
  exact
    ⟨h.2.1.continuous.integrable_of_hasCompactSupport h.1,
      hd.continuous.integrable_of_hasCompactSupport h.1.deriv⟩

/-- At every frequency, including a resonance, the transformed forcing
equals minus the squared frequency offset times the solution transform. -/
theorem BandEquation.transform {f u : ℝ → ℝ} {ρ : ℝ} (h : BandEquation f u ρ)
    (hf : MeasureTheory.Integrable f) (t : ℝ) :
    splineAngularFourier f t = -((t ^ 2 - ρ : ℝ) : ℂ) * splineAngularFourier u t := by
  have hd : Differentiable ℝ (deriv u) := fun x ↦ (h.2.2 x).differentiableAt
  have he : deriv (deriv u) = fun x ↦ 1 * f x + (-ρ) * u x := by
    funext x
    rw [(h.2.2 x).deriv, one_mul, neg_mul, sub_eq_add_neg]
  obtain ⟨hu, hi⟩ := h.integrals
  have h2 :=
    angular_derivative hi hd
      (by
        rw [he]
        exact (hf.const_mul 1).add (hu.const_mul (-ρ)))
      t
  rw [he, angular_linear hf hu, angular_derivative hu h.2.1 hi] at h2
  push_cast at h2 ⊢
  linear_combination h2 + (t : ℂ) ^ 2 * splineAngularFourier u t * Complex.I_sq

end PseudoPrime.PrimeTestBounds.MillerRabin
