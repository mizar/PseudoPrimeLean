/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.SmoothExplicitFormula
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineFormulaLimits
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPairFormula
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineFormulaLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineMellinLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroFiniteness

/-! # The zeta explicit formula for the spline correlation -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem spline_mellin_zeros_eq_all (f : ℝ → ℝ) :
    splineZetaMellinZeros f =
      ∑' ρ : ℂ,
        (analyticOrderNatAt AnalyticNumberTheory.RiemannXi.riemannXi ρ : ℂ) *
          mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) ρ := by
  unfold splineZetaMellinZeros AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity
  apply
    tsum_subtype_eq_of_support_subset (s :=
      {ρ : ℂ | AnalyticNumberTheory.RiemannXi.riemannXi ρ = 0}) (f := fun ρ : ℂ ↦
      (analyticOrderNatAt AnalyticNumberTheory.RiemannXi.riemannXi ρ : ℂ) *
        mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) ρ)
  intro ρ hρ
  by_contra hn
  have ho : analyticOrderNatAt AnalyticNumberTheory.RiemannXi.riemannXi ρ = 0 := by
    rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn), ENat.toNat_zero]
  exact hρ (by simp only [ho, Nat.cast_zero, zero_mul])

/-- The zeta explicit formula extends under RH to a real even continuous
compact test with an inverse-square angular Fourier majorant. -/
theorem spline_zeta_explicit_formula (hRH : RiemannHypothesis) {f : ℝ → ℝ} (he : Function.Even f)
    (hc : Continuous f) (hi : MeasureTheory.Integrable f) (hsupp : HasCompactSupport f) {R C K : ℝ}
    (hR : ∀ x, R < |x| → f x = 0) (hC : ∀ x, |f x| ≤ C) (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    splineZetaMellinZeros f + splineZetaArithmetic f =
      2 * mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) 1 +
        (1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2) := by
  let g (n : ℕ) (x : ℝ) : ℂ := splineSmooth f n x
  have hSmooth (n : ℕ) :
    splineZetaMellinZeros (splineSmooth f n) + splineZetaArithmetic (splineSmooth f n) =
      2 * mellin (AnalyticNumberTheory.General.logarithmicTestWeight (g n)) 1 +
        (1 / (2 * Real.pi) : ℝ) • AnalyticNumberTheory.RiemannXi.zetaGammaPair (g n) (1 / 2) := by
    rw [spline_mellin_zeros_eq_all]
    exact
      AnalyticNumberTheory.RiemannXi.zeta_smooth_explicit_formula (g n)
        (fun x ↦ congrArg Complex.ofReal (spline_smooth_even he n x))
        ((spline_smooth_compact hsupp n).comp_left Complex.ofReal_zero)
        (Complex.ofRealCLM.contDiff.comp (spline_smooth_contDiff hi n))
  have hl :=
    (spline_zeta_zero_tendsto hRH he hc hi hR hC hF).add (spline_zeta_arithmetic_tendsto hc hR)
  have hP := (spline_gamma_integral_tendsto he hc hi hR hC hK hF).const_mul (2 : ℂ)
  have hPair :
    Filter.Tendsto (fun n : ℕ ↦ AnalyticNumberTheory.RiemannXi.zetaGammaPair (g n) (1 / 2))
      Filter.atTop
      (nhds (AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2))) := by
    simpa only [AnalyticNumberTheory.RiemannXi.zeta_gamma_pair_eq_twice, g] using hP
  have hr :=
    ((spline_smooth_mellin_tendsto he hc hi hR hC 1).const_mul (2 : ℂ)).add
      (hPair.const_smul (1 / (2 * Real.pi) : ℝ))
  exact tendsto_nhds_unique hl (hr.congr' (Filter.Eventually.of_forall fun n ↦ (hSmooth n).symm))

/-- At one, the Mellin frequency is the negative imaginary pole frequency.
Compare the two components and collect the factors of π for the spline
correlation and the reflected appendix formula. -/
theorem spline_mellin_frequency_one :
    AnalyticNumberTheory.General.mellinFourierFrequency 1 =
      -(Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) := by
  apply Complex.ext
  · simp only [AnalyticNumberTheory.General.mellinFourierFrequency_re, Complex.one_im, zero_div,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.neg_re,
      neg_zero]
  · simp only [AnalyticNumberTheory.General.mellinFourierFrequency_im, Complex.one_re,
      Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add, Complex.neg_im]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Zeta's explicit formula for the correlation used by the signed upper bound. -/
theorem refined_correlation_zeta_formula (hRH : RiemannHypothesis) {K : ℝ} (hK : 0 ≤ K)
    (hDecay : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    splineZetaArithmetic refinedSplineCorrelation =
      2 *
            AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) +
          (1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (1 / 2) -
        ∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
          (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
            splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im := by
  let f := refinedSplineCorrelation
  obtain ⟨he, hc, hcs⟩ := refined_correlation_test_regular
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hcs.norm
  have hBound (x : ℝ) : |f x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (Set.mem_range_self x)
  have hOut (y : ℝ) (hy : 113 / 4 < |y|) : f y = 0 := refined_spline_correlation_zero hy.le
  have h :=
    spline_zeta_explicit_formula hRH he hc (hc.integrable_of_hasCompactSupport hcs) hcs hOut hBound
      hK hDecay
  have hEven (x : ℝ) : (f (-x) : ℂ) = f x := congrArg Complex.ofReal (he x)
  have hFreq := spline_mellin_frequency_one
  have hEnd :
    mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) 1 =
      AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (f x : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) := by
    rw [AnalyticNumberTheory.General.mellin_logarithmicTestWeight_eq_fourierLaplace _ hEven, hFreq,
      AnalyticNumberTheory.General.fourierLaplace_neg _ hEven]
  have hZero :
    splineZetaMellinZeros f =
      ∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
          splineAngularFourier f (ρ : ℂ).im := by
    apply tsum_congr
    intro ρ
    congr 1
    rw [AnalyticNumberTheory.General.mellin_logarithmicTestWeight_eq_fourierLaplace _ hEven,
      AnalyticNumberTheory.General.fourierLaplace_eq_weighted_fourier,
      AnalyticNumberTheory.General.mellinFourierFrequency_im,
      AnalyticNumberTheory.RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property,
      AnalyticNumberTheory.General.mellinFourierFrequency_re]
    simp only [sub_self, zero_div, mul_zero, zero_mul, Real.exp_zero, one_smul,
      splineAngularFourier]
  change splineZetaMellinZeros f + splineZetaArithmetic f = _ at h
  rw [hZero, hEnd] at h
  linear_combination h

/-- For the real spline correlation, the paired arithmetic sum is twice
the unshifted von Mangoldt sum. -/
theorem refined_correlation_arithmetic_eq :
    splineZetaArithmetic refinedSplineCorrelation =
      ((2 *
            (∑' m : ℕ,
              (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
                refinedSplineCorrelation (Real.log m)) :
          ℝ) :
        ℂ) := by
  let f (m : ℕ) : ℝ :=
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * refinedSplineCorrelation (Real.log m)
  have hf : Summable f := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (113 / 4))
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro m hm
    have hExp : Real.exp (113 / 4) < (m : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr (le_of_not_gt fun h ↦ hm (Finset.mem_range.mpr h)))
    have hLog : 113 / 4 < Real.log m := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hExp
    have hz : refinedSplineCorrelation (Real.log m) = 0 :=
      refined_spline_correlation_zero (hLog.le.trans (le_abs_self _))
    simp only [f, hz, mul_zero]
  have h0 : f 0 = 0 := by simp only [f, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
  have hShift : ∑' m : ℕ, f (m + 1) = ∑' m : ℕ, f m := by
    have h := hf.tsum_eq_zero_add
    rw [h0, zero_add] at h
    exact h.symm
  unfold splineZetaArithmetic
  calc
    _ = ∑' n : ℕ, ((2 * f (n + 1) : ℝ) : ℂ) := by
      apply tsum_congr
      intro n
      simp only [f, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Nat.cast_add,
        Nat.cast_one]
      ring
    _ = _ := by rw [← Complex.ofReal_tsum, tsum_mul_left, hShift]

/-- In the zeta identity used by the signed comparison all zero terms of the
correlation are real, with the Fourier transform's nonnegative normalization. -/
theorem refined_correlation_zeta_real (hRH : RiemannHypothesis) {K : ℝ} (hK : 0 ≤ K)
    (hDecay : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedSplineCorrelation (Real.log m)) =
      2 *
            (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
                (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re +
          ((1 / (2 * Real.pi) : ℝ) •
              AnalyticNumberTheory.RiemannXi.zetaGammaPair
                (fun x ↦ (refinedSplineCorrelation x : ℂ)) (1 / 2)).re -
        ∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
          (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
            (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re := by
  have h := refined_correlation_zeta_formula hRH hK hDecay
  rw [refined_correlation_arithmetic_eq] at h
  have hz :
    (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
          splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im) =
      ((∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
            (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
              (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re :
          ℝ) :
        ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro ρ
    rw [refined_correlation_frequency, Complex.ofReal_re, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  rw [hz] at h
  have hreal := congrArg Complex.re h
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := (Complex.ofReal_ofNat 2).symm
  simpa only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, h2, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hreal

end PseudoPrime.PrimeTestBounds.MillerRabin
