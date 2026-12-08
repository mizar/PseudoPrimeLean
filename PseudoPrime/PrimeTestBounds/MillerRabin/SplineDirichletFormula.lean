/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineFormulaLimits
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSignedGammaTail
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.SmoothExplicitFormula
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineFormulaLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineMellinLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplinePairArithmetic
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Dirichlet explicit formula for continuous spline tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem dirichlet_mellin_zeros_eq_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : ℝ → ℝ) :
    splineDirichletMellinZeros χ f =
      ∑' ρ : ℂ,
        (analyticOrderNatAt χ.completedLFunction ρ : ℂ) *
          mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) ρ := by
  unfold splineDirichletMellinZeros
  apply
    tsum_subtype_eq_of_support_subset (s := {ρ : ℂ | χ.completedLFunction ρ = 0}) (f := fun ρ : ℂ ↦
      (analyticOrderNatAt χ.completedLFunction ρ : ℂ) *
        mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) ρ)
  intro ρ hρ
  by_contra hn
  have ho : analyticOrderNatAt χ.completedLFunction ρ = 0 := by
    rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn), ENat.toNat_zero]
  exact hρ (by simp only [ho, Nat.cast_zero, zero_mul])

/-- Under individual RH the primitive even character explicit formula extends
to continuous compact real even tests with inverse-square Fourier decay. -/
theorem spline_dirichlet_explicit_formula {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ)
    (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {f : ℝ → ℝ}
    (he : Function.Even f) (hc : Continuous f) (hi : MeasureTheory.Integrable f)
    (hsupp : HasCompactSupport f) {R C K : ℝ} (hR : ∀ x, R < |x| → f x = 0) (hC : ∀ x, |f x| ≤ C)
    (hK : 0 ≤ K) (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    splineDirichletMellinZeros χ f +
        splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f =
      ((Real.log q : ℝ) : ℂ) * (f 0 : ℂ) +
        (1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2) := by
  let g (n : ℕ) (x : ℝ) : ℂ := splineSmooth f n x
  let a (m : ℕ) : ℂ := χ m * (ArithmeticFunction.vonMangoldt m : ℂ)
  have hSmooth (n : ℕ) :
    splineDirichletMellinZeros χ (splineSmooth f n) + splinePairedArithmetic a (splineSmooth f n) =
      ((Real.log q : ℝ) : ℂ) * g n 0 +
        (1 / (2 * Real.pi) : ℝ) • AnalyticNumberTheory.RiemannXi.zetaGammaPair (g n) (1 / 2) := by
    rw [dirichlet_mellin_zeros_eq_all]
    exact
      AnalyticNumberTheory.DirichletLFunction.dirichlet_smooth_explicit_formula hq hEven hp hne hinv
        (g n) (fun x ↦ congrArg Complex.ofReal (spline_smooth_even he n x))
        ((spline_smooth_compact hsupp n).comp_left Complex.ofReal_zero)
        (Complex.ofRealCLM.contDiff.comp (spline_smooth_contDiff hi n))
  have hl :=
    (spline_dirichlet_zero_tendsto hq hRH hp hne hinv he hc hi hR hC hF).add
      (spline_paired_arithmetic_tendsto a hc hR)
  have hP := (spline_gamma_integral_tendsto he hc hi hR hC hK hF).const_mul (2 : ℂ)
  have hPair :
    Filter.Tendsto (fun n : ℕ ↦ AnalyticNumberTheory.RiemannXi.zetaGammaPair (g n) (1 / 2))
      Filter.atTop
      (nhds (AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2))) := by
    simpa only [AnalyticNumberTheory.RiemannXi.zeta_gamma_pair_eq_twice, g] using hP
  have h0 :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (spline_smooth_tendsto hc 0)).const_mul
      ((Real.log q : ℝ) : ℂ)
  have hr := h0.add (hPair.const_smul (1 / (2 * Real.pi) : ℝ))
  exact tendsto_nhds_unique hl (hr.congr' (Filter.Eventually.of_forall fun n ↦ (hSmooth n).symm))

/-- On the critical line, the Mellin zero sum of a real even test is the
real angular Fourier sum with the same zero multiplicities. -/
theorem spline_dirichlet_zero_fourier {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive)
    (hinv : χ⁻¹ ≠ 1) {f : ℝ → ℝ} (he : Function.Even f) :
    splineDirichletMellinZeros χ f =
      ((∑' ρ : AnalyticNumberTheory.DirichletLFunction.CompletedZero χ,
            (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) *
              (splineAngularFourier f (ρ : ℂ).im).re :
          ℝ) :
        ℂ) := by
  unfold splineDirichletMellinZeros
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro ρ
  have hr :=
    AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
  have hCoord : ((ρ : ℂ)) = ((1 / 2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ).im := by
    apply Complex.ext
    · simp only [hr, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add, Complex.ofReal_re]
  have heC (x : ℝ) : (f (-x) : ℂ) = f x := congrArg Complex.ofReal (he x)
  have hM :=
    AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine (fun x ↦ (f x : ℂ)) heC
      (ρ : ℂ).im
  rw [← hCoord] at hM
  rw [hM, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  change (splineAngularFourier f (ρ : ℂ).im) = _
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, angular_fourier_im_zero he]

/-- The translated support gives a uniform absolute-coordinate radius for
the signed test, which also bounds the finite arithmetic sum. -/
theorem refined_signed_test_zero_outside (e S : ℝ) {y : ℝ} (hy : |S - e| + 51 < |y|) :
    splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S y = 0 := by
  have h (x : ℝ) (hx : |x| = |y|) : refinedSplineTranslatedKernel e (S + x) = 0 := by
    refine refined_spline_translated_kernel_zero ?_
    by_contra! hn
    have hb : |x| ≤ |S - e| + 51 :=
      abs_le.mpr
        ⟨by linarith only [hn.1, le_abs_self (S - e)], by linarith only [hn.2, neg_abs_le (S - e)]⟩
    rw [hx] at hb
    linarith only [hb, hy]
  rw [splineSignedTest, refined_shifted_self_convolution, refined_shifted_self_convolution, h y rfl,
    sub_eq_add_neg, h (-y) (abs_neg _), zero_add, zero_div]

/-- The signed spline satisfies the primitive even character explicit formula.
The value at the origin is zero, so the conductor term vanishes. -/
theorem refined_signed_dirichlet_formula {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ)
    (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {e S K : ℝ}
    (hS : 50 + e ≤ S) (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f =
      (1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2) -
        splineDirichletMellinZeros χ f := by
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  have he : Function.Even f := spline_signed_test_even _ _
  have hc : Continuous f := continuous_refined_signed_test e S
  have hsupp : HasCompactSupport f := refined_signed_test_compact hS
  have hR : ∀ y : ℝ, |S - e| + 51 < |y| → f y = 0 := fun _ hy ↦
    refined_signed_test_zero_outside e S hy
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
  have hb (x : ℝ) : |f x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (Set.mem_range_self x)
  have h :=
    spline_dirichlet_explicit_formula hq hRH hEven hp hne hinv he hc
      (hc.integrable_of_hasCompactSupport hsupp) hsupp hR hb hK
      (fun t ↦ (refined_signed_fourier_le_corr e S t).trans (hFourier t))
  rw [show f 0 = 0 from refined_signed_test_at_zero hS, Complex.ofReal_zero, mul_zero,
    zero_add] at h
  exact
    eq_sub_of_add_eq
      (by
        rw [add_comm]; exact h)

end PseudoPrime.PrimeTestBounds.MillerRabin
