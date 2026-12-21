/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePrimitive
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SelectedZeroPairs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LogZeroAntiderivative

/-! # Critical-line derivatives along logarithmic windows -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Instantaneous phase of a single zero with multiplicity, before
averaging in the logarithmic coordinate. -/
@[expose]
noncomputable def triangleInstant (ρ : ℂ) (z : ℝ) : ℝ :=
  (riemannZetaZeroMultiplicity ρ : ℝ) * (Complex.exp (↑(ρ.im * z) * Complex.I) / ρ).re

/-- Each instantaneous phase is continuous in the logarithm. -/
theorem triangle_instant_continuous (ρ : ℂ) : Continuous (triangleInstant ρ) := by
  unfold triangleInstant
  exact
    continuous_const.mul
      (Complex.continuous_re.comp
        ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id')).mul
                continuous_const)).div_const
          ρ))

/-- On RH, differentiating the primitive in the upper endpoint gives
the instantaneous phase times its square-root amplitude. -/
theorem triangle_primitive_deriv (hRH : RiemannHypothesis) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hr : 0 ≤ ρ.re) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ trianglePrimitive x t ρ) (Real.sqrt y * triangleInstant ρ (Real.log y))
      y := by
  have hh :=
    RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH
      (RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg hz hr)
  have hn : ρ + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re, hh] at he
    norm_num only at he
  have hd :=
    (((hasDerivAt_ofReal_cpow_const hy.ne' hn).sub_const ((x : ℂ) ^ (ρ + 1))).div_const
          (ρ * (ρ + 1))).const_mul
      (riemannZetaZeroMultiplicity ρ : ℂ)
  rw [add_sub_cancel_right, ← div_div, mul_div_assoc, mul_comm (ρ + 1),
    mul_div_cancel_right₀ _ hn] at hd
  have hcp : (y : ℂ) ^ ρ = (Real.sqrt y : ℂ) * Complex.exp (↑(ρ.im * Real.log y) * Complex.I) := by
    have h := cpow_critical_phase hy ρ.im
    rw [← hh, Complex.re_add_im] at h
    exact h
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd
  rw [Complex.reCLM_apply, hcp, mul_div_assoc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_left_comm] at he
  exact he

/-- The average of one positive frequency is its real Fourier mode.
Apply the finite phase identity to a singleton. -/
private theorem triangle_single (g L b : ℝ) :
    (∫ v in (0 : ℝ)..1,
        2 * (1 - v) *
          (Complex.exp (↑(g * (L + b * v)) * Complex.I) / (↑(1 / 2 : ℝ) + ↑g * Complex.I)).re) =
      triangleMode L b g := by
  have he := triangle_phase_eq (fun _ : Fin 1 ↦ g) L b
  simp only [trianglePhaseAverage, zeroHeadPhase, Fin.sum_univ_one] at he
  simp_rw [mul_left_comm (2 * (1 - _)) (2 : ℝ)] at he
  rw [intervalIntegral.integral_const_mul] at he
  exact mul_left_cancel₀ two_ne_zero he

/-- The phase of a negative ordinate agrees with its conjugate.
Replacing both by the positive ordinate gives the same real part. -/
private theorem triangle_abs_phase {ρ : ℂ} (hh : ρ.re = 1 / 2) (z : ℝ) :
    (Complex.exp (↑(ρ.im * z) * Complex.I) / ρ).re =
      (Complex.exp (↑(|ρ.im| * z) * Complex.I) / (↑(1 / 2 : ℝ) + ↑|ρ.im| * Complex.I)).re := by
  rcases le_total 0 ρ.im with h | h
  · rw [abs_of_nonneg h, ← hh, Complex.re_add_im]
  · rw [abs_of_nonpos h, ← Complex.conj_im, ← hh, ← Complex.conj_re ρ, Complex.re_add_im,
      re_phase_div_conj]

/-- Averaging each critical-line derivative yields the corresponding
signed mode. The identity holds at both signs of the window width. -/
theorem triangle_instant_integral (hRH : RiemannHypothesis) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hr : 0 ≤ ρ.re) (L b : ℝ) :
    (∫ v in (0 : ℝ)..1, 2 * (1 - v) * triangleInstant ρ (L + b * v)) = triangleSigned L b ρ := by
  have hh :=
    RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH
      (RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg hz hr)
  simp_rw [triangleInstant, triangle_abs_phase hh,
    mul_left_comm (2 * (1 - _)) (riemannZetaZeroMultiplicity ρ : ℝ)]
  rw [intervalIntegral.integral_const_mul, triangle_single, triangleSigned, ite_eq_left ⟨hz, hr⟩]

/-- The signed primitive with its quadratic main term removed. It is
nonpositive throughout a bounded window for sufficiently large T. -/
@[expose]
noncomputable def triangleResidual (x T y : ℝ) : ℝ :=
  (y - x) * (Chebyshev.psi x - x + Real.log (2 * Real.pi)) +
      (∑ ρ ∈ zerosUpTo T, trianglePrimitive x y ρ) -
    ((y - x) ^ 2 / 2 + 2)

/-- Differentiating a finite height truncation gives a finite sum
of critical-line phases. No termwise differentiation of the limiting
series is required. -/
theorem triangle_residual_deriv (hRH : RiemannHypothesis) (x : ℝ) {T y : ℝ} (hT : 0 ≤ T)
    (hy : 0 < y) :
    HasDerivAt (triangleResidual x T)
      (Chebyshev.psi x + Real.log (2 * Real.pi) - y +
        Real.sqrt y * ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (Real.log y))
      y := by
  have hd :=
    HasDerivAt.fun_sum (u := zerosUpTo T) (A := fun ρ t ↦ trianglePrimitive x t ρ) (A' := fun ρ ↦
      Real.sqrt y * triangleInstant ρ (Real.log y))
      (fun ρ hρ ↦
        triangle_primitive_deriv hRH ((mem_zerosUpTo hT).mp hρ).1 ((mem_zerosUpTo hT).mp hρ).2.1 x
          hy)
  rw [← Finset.mul_sum] at hd
  have h := (hasDerivAt_id' y).sub_const x
  convert
    ((h.mul_const (Chebyshev.psi x - x + Real.log (2 * Real.pi))).add hd).sub
      (((h.pow 2).div_const 2).add_const 2) using
    1
  · rfl
  · ring

/-- Integrating the finite instantaneous sum recovers the finite
signed Fourier sum at exactly the same height. -/
theorem triangle_finite_integral (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (L b : ℝ) :
    (∫ v in (0 : ℝ)..1, 2 * (1 - v) * ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (L + b * v)) =
      ∑ ρ ∈ zerosUpTo T, triangleSigned L b ρ := by
  have hc : Continuous (fun v : ℝ ↦ L + b * v) :=
    continuous_const.add (continuous_const.mul continuous_id')
  have hw : Continuous (fun v : ℝ ↦ 2 * (1 - v)) :=
    continuous_const.mul (continuous_const.sub continuous_id')
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun ρ v ↦
      2 * (1 - v) * triangleInstant ρ (L + b * v))
      (fun ρ _ ↦ (hw.mul ((triangle_instant_continuous ρ).comp hc)).intervalIntegrable _ _)]
  exact
    Finset.sum_congr rfl
      (fun ρ hρ ↦
        triangle_instant_integral hRH ((mem_zerosUpTo hT).mp hρ).1 ((mem_zerosUpTo hT).mp hρ).2.1 L
          b)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
