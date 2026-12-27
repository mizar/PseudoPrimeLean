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
