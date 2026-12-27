/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleGammaContour
public import PseudoPrime.Analysis.TriangularDigammaCorrection
public import PseudoPrime.LLS.PaperStatements.TriangularEvenBaseline
public import PseudoPrime.AnalyticNumberTheory.Gamma.GammaFactorRefinedBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleMass
public import PseudoPrime.Analysis.CauchyPowerIntegrals

/-! # Explicit central digamma bound for the refined kernel -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Subtracting consecutive Cauchy powers yields the second moment
integrand. The denominator is positive even at height zero. -/
private theorem cauchy_moment_sub (t : ℝ) :
    t ^ 2 / (1 + t ^ 2) ^ 3 = 1 / (1 + t ^ 2) ^ 2 - 1 / (1 + t ^ 2) ^ 3 := by
  have hn := (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne'
  rw [div_eq_iff (pow_ne_zero 3 hn), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 3 hn), pow_succ _ 2, ←
    mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  ring

/-- The second moment of the normalized sixth-order Cauchy weight is `π/8`.
Subtract the exact third Cauchy integral from the second. -/
theorem refined_cauchy_second_moment : (∫ t : ℝ, t ^ 2 / (1 + t ^ 2) ^ 3) = Real.pi / 8 := by
  have he := cauchy_moment_sub
  have h2 := Analysis.integrable_cauchy_power (by norm_num only : 1 ≤ 2)
  have h3 := Analysis.integrable_cauchy_power (by norm_num only : 1 ≤ 3)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall he),
    MeasureTheory.integral_sub h2 h3, Analysis.integral_cauchy_power_two,
    Analysis.integral_cauchy_power_three]
  ring

/-- Rescale the second moment integrand by the pole location. The two
positive sums of squares allow cross multiplication at every real height.
This identity gives both the integral and its integrability. -/
private theorem refined_moment_scale (t : ℝ) :
    t ^ 2 * ‖refinedSixPoleKernel.function (Complex.I * t)‖ =
      (27 / 25 : ℝ) * (((25 / 27 : ℝ) * t) ^ 2 / (1 + ((25 / 27 : ℝ) * t) ^ 2) ^ 3) := by
  have h1 : 0 < (27 / 25 : ℝ) ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg t)
  have h2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ((25 / 27 : ℝ) * t))
  rw [refined_six_pole_norm, ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (pow_ne_zero 3 h1.ne') (pow_ne_zero 3 h2.ne')]
  ring

/-- The second height moment of the actual normalized sixth-pole kernel is
`π(27/25)^2/8`. Scale the normalized Cauchy moment by the pole location. -/
theorem refined_six_pole_second_moment :
    (∫ t : ℝ, t ^ 2 * ‖refinedSixPoleKernel.function (Complex.I * t)‖) =
      Real.pi * (27 / 25 : ℝ) ^ 2 / 8 := by
  have he := refined_moment_scale
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall he),
    MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 3)
      (25 / 27 : ℝ),
    refined_cauchy_second_moment, smul_eq_mul]
  norm_num only
  ring

/-- The second height moment of the sixth-pole kernel is integrable. Scale
the difference of the integrable second and third Cauchy powers. -/
theorem refined_six_pole_second_integrable :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ t ^ 2 * ‖refinedSixPoleKernel.function (Complex.I * t)‖) := by
  have h2 := Analysis.integrable_cauchy_power (by norm_num only : 1 ≤ 2)
  have h3 := Analysis.integrable_cauchy_power (by norm_num only : 1 ≤ 3)
  have hn : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 3) := by
    apply (h2.sub h3).congr
    apply Filter.Eventually.of_forall
    intro t
    exact (cauchy_moment_sub t).symm
  have hi :=
    ((MeasureTheory.integrable_comp_mul_left_iff (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 3)
              (by norm_num only : (25 / 27 : ℝ) ≠ 0)).mpr
          hn).const_mul
      (27 / 25 : ℝ)
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro t
  exact (refined_moment_scale t).symm

/-- For an even character, the sum of the reflected and right central
Gamma integrands equals the real digamma factor times the complex kernel phase. -/
theorem refined_even_gamma_integrand_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (he : χ.Even) (x t : ℝ) :
    refinedReflectedGammaIntegrand χ⁻¹ x ((0 : ℂ) + t * Complex.I) +
        refinedGammaIntegrand χ x ((0 : ℂ) + t * Complex.I) =
      (((Complex.digamma (((1 / 4 : ℝ) : ℂ) + Complex.I * (t / 2 : ℝ))).re - Real.log Real.pi : ℝ) :
          ℂ) *
        (refinedSixPoleKernel.function (Complex.I * t) * (x : ℂ) ^ (Complex.I * t)) := by
  have heinv : χ⁻¹.Even := AnalyticNumberTheory.DirichletL.character_even_inv_iff.mpr he
  have hγ : χ⁻¹.gammaFactor = χ.gammaFactor := by
    funext z
    rw [heinv.gammaFactor_def, he.gammaFactor_def]
  have hs : star (Complex.I * (t : ℂ) + 1 / 2) = 1 / 2 - Complex.I * t := by
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀,
      map_one, map_ofNat]
    ring
  have hd := refined_even_gamma_real_digamma χ he t
  unfold refinedReflectedGammaIntegrand refinedGammaIntegrand
  simp only [zero_add, mul_comm (t : ℂ) Complex.I, hγ]
  rw [← hs, refined_even_gamma_logDeriv_conj χ he, ← hd]
  have heq :
    star (logDeriv χ.gammaFactor (Complex.I * (t : ℂ) + 1 / 2)) +
        logDeriv χ.gammaFactor (Complex.I * (t : ℂ) + 1 / 2) =
      (((2 : ℝ) * (logDeriv χ.gammaFactor (Complex.I * (t : ℂ) + 1 / 2)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im]
      ring
  rw [← heq]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
