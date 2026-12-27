/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialRay
public import PseudoPrime.Analysis.AngularFourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rational Fourier factor of a translated one-sided exponential -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The frequency factor exp(−iLt)/(r+i dt) for a ray starting at L
with direction d and decay rate r. For positive r and a sign d it is
the angular Fourier transform used in both one-sided estimates. -/
noncomputable def expRayFactor (r d L t : ℝ) : ℂ :=
  angularPhase L t / ((r : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I)

/-- The phase at L+dv times the real exponential splits into a constant
phase and a complex exponential with real rate −r. Use additivity
of the exponential before integrating on the positive half-line. -/
private theorem phase_ray_mul (r d L t v : ℝ) :
    angularPhase (L + d * v) t * (Real.exp (-r * v) : ℂ) =
      angularPhase L t * Complex.exp (-((r : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I) * v) := by
  rw [angularPhase, angularPhase, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Integrating the exponential with complex rate −(r+i dt) from zero
to infinity gives the reciprocal of r+i dt when r > 0. The integral
is the part of the Fourier transform independent of the center. -/
private theorem ray_complex_integral {r : ℝ} (hr : 0 < r) (d t : ℝ) :
    (∫ v in Set.Ioi (0 : ℝ), Complex.exp (-((r : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I) * v)) =
      1 / ((r : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I) := by
  have hn : (-((r : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I)).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    exact neg_neg_of_pos hr
  rw [integral_exp_mul_complex_Ioi hn 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div_neg_eq]

/-- For r > 0 and d equal to 1 or −1, the Fourier integral of the
translated ray at any t equals the rational factor. Change variables
to the distance from the center before integrating the phase. -/
theorem angularFourier_expRay {r d : ℝ} (hr : 0 < r) (hd : d = 1 ∨ d = -1) (L t : ℝ) :
    angularFourier (expRay r d L) t = expRayFactor r d L t := by
  rw [angularFourier]
  simp only [mul_comm (expRay r d L _)]
  rw [integral_mul_expRay (fun y => angularPhase y t) hd r L]
  simp only [phase_ray_mul, MeasureTheory.integral_const_mul, ray_complex_integral hr, expRayFactor,
    ← div_eq_mul_one_div]

end PseudoPrime.Analysis
