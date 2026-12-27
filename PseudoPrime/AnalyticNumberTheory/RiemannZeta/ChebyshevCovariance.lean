/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevFixedLine
public import PseudoPrime.Analysis.AngularPlancherel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Correlation on a fixed vertical line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For real part b and height difference h, integrate the translated
pole-subtracted zeta factor against the conjugate of the original one
and divide by 2π. The integral converges absolutely for b > 1.
The choice b = 65/64 is independent of the point where psi is estimated. -/
noncomputable def psiCovariance (b h : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ t, psiZetaLine b (t + h) * starRingEnd ℂ (psiZetaLine b t)

/-- For b > 1 the integrand defining the covariance is integrable for
every real shift h. Use the L² bound for the time signal and modulation
in the shifted Plancherel integral. -/
theorem psiCovariance_integrable {b : ℝ} (hb : 1 < b) (h : ℝ) :
    MeasureTheory.Integrable
      (fun t => psiZetaLine b (t + h) * starRingEnd ℂ (psiZetaLine b t)) := by
  simpa only [angular_psiSignal_one_lt hb] using
    Analysis.integrable_angular_correlation (psiSignal_integrable_one_lt hb)
      (psiSignal_l2_one_lt hb).1 h

/-- For b > 1 and every real shift h, the covariance equals the angular
Fourier integral of the squared damped Chebyshev error. Apply Plancherel
and cancel the factor 2π. This equality has no zeta zero hypothesis. -/
theorem psiCovariance_eq_fourier {b : ℝ} (hb : 1 < b) (h : ℝ) :
    psiCovariance b h = Analysis.angularFourier (fun y => ((‖psiSignal b y‖ ^ 2 : ℝ) : ℂ)) h := by
  have he :=
    Analysis.integral_angular_correlation (psiSignal_integrable_one_lt hb)
      (psiSignal_l2_one_lt hb).1 h
  simp only [angular_psiSignal_one_lt hb] at he
  rw [psiCovariance, he, inv_smul_smul₀ (mul_pos zero_lt_two Real.pi_pos).ne']

/-- At zero shift on b > 1 the covariance is the integral of the
squared norm of the time signal. Set the phase to one in the transform.
In particular, this gives a nonnegative real normalizing factor. -/
theorem psiCovariance_zero {b : ℝ} (hb : 1 < b) :
    psiCovariance b 0 = ((∫ y, ‖psiSignal b y‖ ^ 2 : ℝ) : ℂ) := by
  rw [psiCovariance_eq_fourier hb, Analysis.angularFourier]
  simp only [Analysis.angularPhase, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, integral_complex_ofReal]

/-- For b > 1 the covariance at h is bounded in norm by the real value
at zero. Use the integral triangle inequality and the unit phase.
This estimate applies to the entire frequency range. -/
theorem norm_psiCovariance_le_zero {b : ℝ} (hb : 1 < b) (h : ℝ) :
    ‖psiCovariance b h‖ ≤ (psiCovariance b 0).re := by
  rw [psiCovariance_zero hb, Complex.ofReal_re, psiCovariance_eq_fourier hb,
    Analysis.angularFourier]
  apply (MeasureTheory.norm_integral_le_integral_norm _).trans
  simp only [norm_mul, Analysis.norm_angularPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖psiSignal b _‖), le_refl]

/-- Every real h satisfies |C(h)| ≤ 32 on the single line b = 65/64.
The inequality follows from the zero-shift value and the integrated
exponential majorant. No hypothesis on the zeta zeros is used. -/
theorem norm_psiCovariance_le_32 (h : ℝ) : ‖psiCovariance (65 / 64) h‖ ≤ 32 := by
  have hb : (1 : ℝ) < 65 / 64 := by norm_num only
  apply (norm_psiCovariance_le_zero hb h).trans
  rw [psiCovariance_zero hb, Complex.ofReal_re]
  exact (psiSignal_l2_one_lt hb).2.trans (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
