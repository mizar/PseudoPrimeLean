/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineDirichletFormula
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCharacterZeroCompare
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCharacterZeroCompare
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData

/-! # Averaged Dirichlet explicit formulas for the refined UKT tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Averaging the three primitive even character formulas gives the signed
trace formula, with the common Gamma term and the mean of their zero terms. -/
theorem refined_signed_pair_formula {p q r : ℕ} [NeZero (p * q)] [NeZero (p * r)] [NeZero (q * r)]
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (hpq : 2 ≤ p * q) (hpr : 2 ≤ p * r) (hqr : 2 ≤ q * r)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {e S K : ℝ} (hS : 50 + e ≤ S)
    (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    let χ₁ := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let χ₂ := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let χ₃ := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    (χ₁.Even ∧ χ₁.IsPrimitive ∧ χ₁ ≠ 1) →
      (χ₂.Even ∧ χ₂.IsPrimitive ∧ χ₂ ≠ 1) →
        (χ₃.Even ∧ χ₃.IsPrimitive ∧ χ₃ ≠ 1) →
          let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
          2 *
              (∑' m : ℕ,
                (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
                  (splinePairTrace hp hq hr m * f (Real.log m))) =
            ((1 / (2 * Real.pi) : ℝ) •
                  AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
              (splineCharacterZeroTerm χ₁ f + splineCharacterZeroTerm χ₂ f +
                  splineCharacterZeroTerm χ₃ f) /
                3 := by
  dsimp only
  intro h₁ h₂ h₃
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  let G :=
    ((1 / (2 * Real.pi) : ℝ) •
        AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re
  have hChar {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.Even ∧ χ.IsPrimitive ∧ χ ≠ 1) :
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f).re =
      G - splineCharacterZeroTerm χ f := by
    obtain ⟨he, hprim, hne⟩ := hχ
    have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
    have hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ := hGRH d χ hprim
    have h := refined_signed_dirichlet_formula hd hRH he hprim hne hinv hS hK hFourier
    dsimp only at h
    rw [spline_dirichlet_zero_fourier hRH hprim hinv (spline_signed_test_even _ _)] at h
    have hReal := congrArg Complex.re h
    simpa only [Complex.sub_re, Complex.ofReal_re, G, f, splineCharacterZeroTerm] using hReal
  have hAvg :=
    spline_pair_arithmetic_average hp hq hr (fun _ hy ↦ refined_signed_test_zero_outside e S hy)
  dsimp only at hAvg
  rw [hAvg, hChar hpq h₁, hChar hpr h₂, hChar hqr h₃]
  unfold G
  ring

/-- The UKT hypotheses supply the original pair characters used in the
averaged signed explicit formula, retaining their own conductors. -/
theorem refined_signed_ukt_formula {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {X e K : ℝ} (hS : 50 + e ≤ Real.log X) (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let S := Real.log X
    let χ₁ := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let χ₂ := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let χ₃ := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * f (Real.log m))) =
      ((1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
        (splineCharacterZeroTerm χ₁ f + splineCharacterZeroTerm χ₂ f +
            splineCharacterZeroTerm χ₃ f) /
          3 := by
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  exact
    refined_signed_pair_formula hp hq hr hpq hpr hqr hGRH hS hK hFourier ⟨ha.2.2.2, ha.1, ha.2.1⟩
      ⟨hb.2.2.2, hb.1, hb.2.1⟩ ⟨hc.2.2.2, hc.1, hc.2.1⟩

/-- The correlation is even, continuous, and supported on the difference
of two spline supports. This supplies the real-test hypotheses for inversion. -/
theorem refined_correlation_test_regular :
    Function.Even refinedSplineCorrelation ∧
      Continuous refinedSplineCorrelation ∧ HasCompactSupport refinedSplineCorrelation := by
  have hNeg : HasCompactSupport (fun y : ℝ ↦ refinedSplineLinear (-y)) := by
    apply HasCompactSupport.intro (K := Set.Icc (-25 : ℝ) (13 / 4)) isCompact_Icc
    intro y hy
    apply refined_spline_linear_zero
    by_contra! hn
    apply hy
    exact ⟨by linarith only [hn.2], by linarith only [hn.1]⟩
  have hcf := continuous_refined_spline_linear
  have hcNeg : Continuous (fun y : ℝ ↦ refinedSplineLinear (-y)) := hcf.comp continuous_neg
  have hL : MeasureTheory.LocallyIntegrable refinedSplineLinear MeasureTheory.volume :=
    (hcf.integrable_of_hasCompactSupport refined_spline_compact).locallyIntegrable
  refine
    ⟨?_, hNeg.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hcNeg hL,
      hNeg.convolution (ContinuousLinearMap.lsmul ℝ ℝ) refined_spline_compact⟩
  intro x
  unfold refinedSplineCorrelation
  rw [←
    MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ ↦ refinedSplineLinear (-y) * refinedSplineLinear (-x - y)) (-x)]
  apply MeasureTheory.integral_congr_ae
  exact
    Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [show -(y + -x) = x - y by ring, show -x - (y + -x) = -y by ring, mul_comm]

/-- The correlation at the origin is the squared L² norm of the spline. -/
theorem refined_correlation_origin :
    refinedSplineCorrelation 0 = ∫ u : ℝ, refinedSplineLinear u ^ 2 := by
  simp only [refinedSplineCorrelation, zero_sub, pow_two]
  exact
    MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ refinedSplineLinear u * refinedSplineLinear u)
      MeasureTheory.volume

/-- The three pair-level conductor terms average to two thirds of log n times
the correlation at zero. The Gamma term is common to all three characters. -/
theorem refined_corr_ukt_formula {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {X K : ℝ} (hK : 0 ≤ K)
    (hDecay : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let χ₁ := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let χ₂ := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let χ₃ := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let f := refinedSplineCorrelation
    2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * f (Real.log m))) =
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
          ((1 / (2 * Real.pi) : ℝ) •
              AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
        (splineCharacterZeroTerm χ₁ f + splineCharacterZeroTerm χ₂ f +
            splineCharacterZeroTerm χ₃ f) /
          3 := by
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  let f := refinedSplineCorrelation
  obtain ⟨he, hf, hsupp⟩ := refined_correlation_test_regular
  obtain ⟨C, hC⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
  have hBound (x : ℝ) : |f x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (Set.mem_range_self x)
  have hOut (x : ℝ) (hx : 113 / 4 < |x|) : f x = 0 := refined_spline_correlation_zero hx.le
  let G :=
    ((1 / (2 * Real.pi) : ℝ) •
        AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re
  have hChar {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d} (hp' : χ.IsPrimitive)
    (hne : χ ≠ 1) (he' : χ.Even) :
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f).re =
      Real.log d * f 0 + G - splineCharacterZeroTerm χ f := by
    have hRH := hGRH d χ hp'
    have hinv := inv_ne_one.mpr hne
    have h :=
      spline_dirichlet_explicit_formula hd hRH he' hp' hne hinv he hf
        (hf.integrable_of_hasCompactSupport hsupp) hsupp hOut hBound hK hDecay
    rw [spline_dirichlet_zero_fourier hRH hp' hinv he] at h
    have hRe := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hRe
    change splineCharacterZeroTerm χ f + _ = Real.log d * f 0 + G at hRe
    linarith only [hRe]
  have hAvg := spline_pair_arithmetic_average hp hq hr hOut
  dsimp only at hAvg ⊢
  rw [hAvg, hChar hpq ha.1 ha.2.1 ha.2.2.2, hChar hpr hb.1 hb.2.1 hb.2.2.2,
    hChar hqr hc.1 hc.2.1 hc.2.2.2, show f 0 = _ from refined_correlation_origin]
  have hP : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hQ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  simp only [hprod, Nat.cast_mul, Real.log_mul hP hQ, Real.log_mul hP hR, Real.log_mul hQ hR,
    Real.log_mul (mul_ne_zero hP hQ) hR, G, f]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
