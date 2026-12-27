/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevConverse
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiError
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaLogHalfPlaneRH
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! # Fourier transform of the Chebyshev error and correlation bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At a complex argument `s` this is the normalized logarithmic derivative
`(-1 - ζ₁'/ζ₁) / s`. Using the regularized zeta function gives the Mellin
integral of the signed psi error also at the removable singularity at one. -/
noncomputable def psiTransform (s : ℂ) : ℂ :=
  (-1 - logDeriv riemannZeta₁ s) / s

/-- Under RH, to the right of the critical line and away from one,
the logarithmic derivative of regularized zeta equals the zeta logarithmic
derivative plus the pole term. Differentiate the product locally to
identify the integrand on a fixed vertical line. -/
private theorem psi_regular_logDeriv (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (h1 : s ≠ 1) : logDeriv riemannZeta₁ s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have he : riemannZeta₁ =ᶠ[nhds s] (fun z : ℂ ↦ z - 1) * riemannZeta := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds h1) fun z hz ↦ ?_
    exact ((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr hz)).mp (riemannZeta_eq_inv_sub_mul hz)).symm
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_mul (f := fun z : ℂ ↦ z - 1) (g := riemannZeta) s (sub_ne_zero.mpr h1)
      (zeta_ne_zero_right_of_RH hRH hs h1) (differentiableAt_id.sub_const _)
      (differentiableAt_riemannZeta h1)]
  rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]

/-- For a nonzero argument distinct from one, the pole and the constant
combine to give the main term of the Mellin transform. Multiply through
by the argument and cancel the factor at one. -/
private theorem psi_pole_cancel {s : ℂ} (hs : s ≠ 0) (h1 : s ≠ 1) (z : ℂ) :
    (-1 - ((s - 1)⁻¹ + z)) / s = -z / s - 1 / (s - 1) := by
  have he : s * (s - 1)⁻¹ = 1 + (s - 1)⁻¹ := by
    have hc := mul_inv_cancel₀ (sub_ne_zero.mpr h1)
    rw [sub_mul, one_mul] at hc
    exact sub_eq_iff_eq_add.mp hc
  rw [div_eq_iff hs, sub_mul, div_mul_cancel₀ _ hs, one_div, mul_comm _ s, he]
  ring

/-- Under RH, if `1/2 < s.re` and `s ≠ 1`, the Mellin transform is
`-ζ'(s) / (s * ζ(s)) - 1 / (s - 1)`. Expand the regularized logarithmic
derivative and use pole cancellation. This is the integrand in the sampled formula. -/
theorem psiTransform_eq_zeta (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    psiTransform s = -deriv riemannZeta s / (s * riemannZeta s) - 1 / (s - 1) := by
  have hn := Complex.ne_zero_of_re_pos ((half_pos zero_lt_one).trans hs)
  rw [psiTransform, psi_regular_logDeriv hRH hs h1, psi_pole_cancel hn h1, logDeriv_apply, ←
    neg_div, ← div_mul_eq_div_div, mul_comm s]

/-- The real function at logarithmic position `y` is
`(ψ(exp y) - exp y) * exp (-(b*y))` for real `b`. Only positive `y` occur in
the integral. At `b = 1/2 + a` it is the error divided by the square root
and damped by `exp (-a*y)`. -/
noncomputable def psiDamped (b y : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp y) - Real.exp y) * Real.exp (-(b * y))

/-- Along a vertical line with real part `b` and imaginary part `t`,
the Jacobian cancels the extra inverse power of `exp y`.
Use the real logarithm to separate damping from the unit complex phase. -/
private theorem psi_cpow_exp (b t y : ℝ) :
    (Real.exp y : ℂ) * (Real.exp y : ℂ) ^ (-((b : ℂ) + t * Complex.I + 1)) =
      (Real.exp (-(b * y)) : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero y)), ←
    Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp, ←
    Complex.exp_add, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_mul]
  congr 1
  ring

/-- The real logarithmic change of variables sends the Mellin integrand to
the damped error times its Fourier phase. This pointwise equality is used
for both absolute integrability and the value of the integral. -/
private theorem psi_log_subst (b t y : ℝ) :
    Real.exp y •
        (((Chebyshev.psi (Real.exp y) : ℂ) - Real.exp y) *
          (Real.exp y : ℂ) ^ (-((b : ℂ) + t * Complex.I + 1))) =
      (psiDamped b y : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I) := by
  rw [Complex.real_smul, mul_left_comm, psi_cpow_exp, psiDamped, Complex.ofReal_mul,
    Complex.ofReal_sub, mul_assoc]

/-- With RH the existing Lee–Nosal bound supplies the growth hypothesis
of the Mellin identity on `1/2 < s.re`. This gives both convergence and
the regularized transform without a further bound on psi. -/
theorem psi_mellin_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ ((Chebyshev.psi u : ℂ) - u) * (u : ℂ) ^ (-(s + 1)))
        (Set.Ioi 1) ∧
      (∫ u in Set.Ioi (1 : ℝ), ((Chebyshev.psi u : ℂ) - u) * (u : ℂ) ^ (-(s + 1))) =
        psiTransform s := by
  obtain ⟨_, _, _, h⟩ := Arithmetic.riemannHypothesis_iff_psiError.mp hRH
  exact psi_error_mellin h hs

/-- Under RH, for every `b > 1/2` and real frequency `t`, the Fourier integral
on the positive half-line converges absolutely and equals the regularized
transform on the line of real part `b`. Substitute the exponential in both
components of the Mellin theorem. This permits a finite frequency window. -/
theorem psi_damped_fourier (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b) (t : ℝ) :
    MeasureTheory.IntegrableOn
        (fun y : ℝ ↦ (psiDamped b y : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I)) (Set.Ioi 0) ∧
      (∫ y in Set.Ioi (0 : ℝ), (psiDamped b y : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I)) =
        psiTransform (b + t * Complex.I) := by
  have hs : 1 / 2 < ((b : ℂ) + t * Complex.I).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero] using hb
  have h := psi_mellin_of_RH hRH hs
  rw [← Real.exp_zero, ← MeasureTheory.integrableOn_comp_exp_Ioi, ←
    MeasureTheory.integral_comp_exp_Ioi] at h
  simpa only [psi_log_subst] using h

/-- For `b > 1/2` and RH the real damped psi error is integrable on the
positive half-line. Evaluate absolute convergence at frequency zero and
take real parts to justify the real product integral. -/
theorem psiDamped_integrable (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b) :
    MeasureTheory.IntegrableOn (psiDamped b) (Set.Ioi 0) := by
  have h := (psi_damped_fourier hRH hb 0).1.re
  simpa only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    RCLike.re_to_complex, Complex.ofReal_re] using h

/-- For real `b`, extend the damped error by zero at negative coordinates.
The value at zero is the right limit. This function is evaluated at the
shifted argument of the convolution kernel on the whole line. -/
noncomputable def psiProfile (b : ℝ) : ℝ → ℝ :=
  (Set.Ici (0 : ℝ)).indicator (psiDamped b)

/-- Start from an integrable complex function of a real frequency and convolve
each iterate with itself. At a Hermitian input the next iterate is the
autocorrelation. Its Fourier transform is the square of the preceding one. -/
noncomputable def psiConvolution (G : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => G
  | j + 1 =>
    MeasureTheory.convolution (psiConvolution G j) (psiConvolution G j)
      (ContinuousLinearMap.mul ℂ ℂ)

/-- For an integrable input each iterate is integrable on the real line.
Induction uses the convolution theorem for integrable factors, so that
Fourier multiplication can be applied at the next stage. -/
theorem psiConvolution_integrable {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (j : ℕ) :
    MeasureTheory.Integrable (psiConvolution G j) := by
  induction j with
  | zero => exact hG
  | succ j ih => exact ih.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) ih

/-- If the input is integrable, the Fourier value at any real frequency
becomes its `2 ^ j`-th power after `j` self-convolutions. This follows by
Fourier multiplication and supplies the scalar power in the bound. -/
theorem psiConvolution_fourier {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (j : ℕ) (y : ℝ) :
    FourierTransform.fourier (psiConvolution G j) y = (FourierTransform.fourier G y) ^ (2 ^ j) := by
  induction j with
  | zero => rw [psiConvolution, pow_zero, pow_one]
  | succ j ih =>
    have hi := psiConvolution_integrable hG j
    rw [psiConvolution, Real.fourier_mul_convolution_eq hi hi, ih, pow_succ 2 j, pow_mul, sq]

/-- The mass at stage `j` is the integral of the norm of the iterated
convolution over the real line. The root of this nonnegative number gives a
bound on every Fourier value of the original function. -/
noncomputable def psiMass (G : ℝ → ℂ) (j : ℕ) : ℝ :=
  ∫ t : ℝ, ‖psiConvolution G j t‖

/-- For every input and index the mass is nonnegative. This follows by
integration and permits taking its real root. -/
theorem psiMass_nonneg (G : ℝ → ℂ) (j : ℕ) : 0 ≤ psiMass G j := by
  exact MeasureTheory.integral_nonneg fun t => norm_nonneg (psiConvolution G j t)

/-- Take the `2 ^ j`-th root of the mass of the iterated convolution.
This gives decreasing bounds on the original Fourier transform for
integrable inputs. -/
noncomputable def psiMassRoot (G : ℝ → ℂ) (j : ℕ) : ℝ :=
  psiMass G j ^ ((↑(2 ^ j : ℕ) : ℝ)⁻¹)

/-- The real root of the mass is nonnegative for every input and stage,
as needed in the comparison of different powers. -/
theorem psiMassRoot_nonneg (G : ℝ → ℂ) (j : ℕ) : 0 ≤ psiMassRoot G j := by
  exact Real.rpow_nonneg (psiMass_nonneg G j) _

/-- Raising the root to `2 ^ j` recovers the full mass. This allows one
to compare the bounds without handling real exponents in the induction. -/
theorem psiMassRoot_pow (G : ℝ → ℂ) (j : ℕ) : psiMassRoot G j ^ (2 ^ j : ℕ) = psiMass G j := by
  exact Real.rpow_inv_natCast_pow (psiMass_nonneg G j) (pow_ne_zero j two_ne_zero)

/-- For an integrable function and every real frequency, bound the
Fourier norm by the mass root at any stage. Apply the integral triangle
inequality to the transform of the iterated convolution. -/
theorem fourier_le_psiMassRoot {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (j : ℕ) (y : ℝ) :
    ‖FourierTransform.fourier G y‖ ≤ psiMassRoot G j := by
  apply
    (pow_le_pow_iff_left₀ (norm_nonneg _) (psiMassRoot_nonneg G j) (pow_ne_zero j two_ne_zero)).mp
  rw [psiMassRoot_pow, ← norm_pow, ← psiConvolution_fourier hG, Real.fourier_eq]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul, psiMass, le_refl]

/-- At any point the convolution norm is bounded by the real convolution
of the norms. This is the integral triangle inequality, used before
integrating a second time in the proof of monotonicity. -/
theorem psiConvolution_norm_le (G : ℝ → ℂ) (j : ℕ) (h : ℝ) :
    ‖psiConvolution G (j + 1) h‖ ≤
      MeasureTheory.convolution (fun t => ‖psiConvolution G j t‖) (fun t => ‖psiConvolution G j t‖)
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume h := by
  rw [psiConvolution, MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  simp only [ContinuousLinearMap.mul_apply', norm_mul, le_refl]

/-- For every integrable input, the mass of the next iterate is at most
the square of the present mass. Integrate the pointwise majorant and
factor the integral of the real convolution. -/
theorem psiMass_succ_le {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (j : ℕ) :
    psiMass G (j + 1) ≤ psiMass G j ^ 2 := by
  have hi := (psiConvolution_integrable hG j).norm
  have hc := hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi
  refine
    (MeasureTheory.integral_mono (psiConvolution_integrable hG (j + 1)).norm hc
          (psiConvolution_norm_le G j)).trans
      ?_
  rw [MeasureTheory.integral_convolution _ hi hi, ContinuousLinearMap.mul_apply', sq, psiMass]

/-- Each additional self-convolution decreases the mass root or leaves it
unchanged. Raise both sides to the same positive integer power and use
the square estimate for the masses. -/
theorem psiMassRoot_succ_le {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (j : ℕ) :
    psiMassRoot G (j + 1) ≤ psiMassRoot G j := by
  apply
    (pow_le_pow_iff_left₀ (psiMassRoot_nonneg G (j + 1)) (psiMassRoot_nonneg G j)
        (pow_ne_zero (j + 1) (two_ne_zero : (2 : ℕ) ≠ 0))).mp
  rw [psiMassRoot_pow, pow_succ 2 j, pow_mul, psiMassRoot_pow]
  exact psiMass_succ_le hG j

/-- For an input with conjugate symmetry, convolution preserves that
symmetry at every stage. Reflection of the integration variable gives the
induction step. It converts the next convolution into autocorrelation. -/
theorem psiConvolution_neg {G : ℝ → ℂ} (hs : ∀ t : ℝ, G (-t) = starRingEnd ℂ (G t)) (j : ℕ)
    (h : ℝ) : psiConvolution G j (-h) = starRingEnd ℂ (psiConvolution G j h) := by
  induction j generalizing h with
  | zero => exact hs h
  | succ j
    ih =>
    rw [psiConvolution, MeasureTheory.convolution_def, MeasureTheory.convolution_def, ←
      MeasureTheory.integral_neg_eq_self, ← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [ContinuousLinearMap.mul_apply']
    rw [show -h - -t = -(h - t) by ring, ih, ih, map_mul]

/-- For a conjugate symmetric input, the next iterate is the integral of
the shifted current iterate against its complex conjugate. Change variables
by reflection to match the shift used in the real integral test. -/
theorem psiConvolution_correlation {G : ℝ → ℂ} (hs : ∀ t : ℝ, G (-t) = starRingEnd ℂ (G t)) (j : ℕ)
    (h : ℝ) :
    psiConvolution G (j + 1) h =
      ∫ t : ℝ, psiConvolution G j (t + h) * starRingEnd ℂ (psiConvolution G j t) := by
  rw [psiConvolution, MeasureTheory.convolution_eq_swap, ← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [ContinuousLinearMap.mul_apply']
  rw [sub_neg_eq_add, add_comm h, psiConvolution_neg hs]

/-- For every input the mass root at the first stage is the square
root of the mass. Use its nonnegativity to identify the real square root. -/
theorem psiMassRoot_first (G : ℝ → ℂ) : psiMassRoot G 1 = Real.sqrt (psiMass G 1) := by
  have hp := psiMassRoot_pow G 1
  rw [pow_one] at hp
  rw [← hp, Real.sqrt_sq (psiMassRoot_nonneg G 1)]

/-- At real part b and angular frequency t, evaluate the expression
−ζ'(s)/(s ζ(s)) − 1/(s−1) for s = b+it. On b > 1 both denominators
are nonzero. The fixed line b = 65/64 is used for all input heights. -/
noncomputable def psiZetaLine (b t : ℝ) : ℂ :=
  let s : ℂ := (b : ℂ) + t * Complex.I
  (-deriv riemannZeta s) / (s * riemannZeta s) - 1 / (s - 1)

/-- If b > 1, the Fourier integral of the damped Chebyshev error on
the positive half-line converges absolutely at every real frequency t
and is the pole-subtracted zeta expression there. Substitute the real
exponential in the absolutely convergent Mellin integral. This supplies
the unconditional transform for the fixed-line correlation. -/
theorem psi_damped_fourier_one_lt {b : ℝ} (hb : 1 < b) (t : ℝ) :
    MeasureTheory.IntegrableOn
        (fun y : ℝ ↦ (psiDamped b y : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I)) (Set.Ioi 0) ∧
      (∫ y in Set.Ioi (0 : ℝ), (psiDamped b y : ℂ) * Complex.exp ((-(t * y) : ℝ) * Complex.I)) =
        psiZetaLine b t := by
  have hs : 1 < ((b : ℂ) + t * Complex.I).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero] using hb
  have h := psi_error_mellin_one_lt hs
  rw [← Real.exp_zero, ← MeasureTheory.integrableOn_comp_exp_Ioi, ←
    MeasureTheory.integral_comp_exp_Ioi] at h
  simpa only [psi_log_subst, psiZetaLine] using h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
