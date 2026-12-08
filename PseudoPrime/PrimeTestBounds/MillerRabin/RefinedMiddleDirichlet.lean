/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPairFormula
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCharacterZeroCompare
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Signed Dirichlet formulas retaining the conductor correction -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed even test has compact support at every shift and logarithmic cutoff. -/
theorem refined_signed_test_compact_at (e S : ℝ) :
    HasCompactSupport (splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S) := by
  let R := |S - e| + 51
  apply HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc
  intro x hx
  exact refined_signed_test_zero_outside e S (lt_of_not_ge (fun h ↦ hx (abs_le.mp h)))

/-- The signed spline satisfies the primitive even character formula for every shift and
cutoff. The conductor term is retained as `log q` times the signed test at zero. -/
theorem refined_signed_dirichlet_with_origin {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ)
    (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {e S K : ℝ} (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f =
      ((Real.log q : ℝ) : ℂ) * (f 0 : ℂ) +
          (1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2) -
        splineDirichletMellinZeros χ f := by
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  have he : Function.Even f := spline_signed_test_even _ _
  have hc : Continuous f := continuous_refined_signed_test e S
  have hR : ∀ y : ℝ, |S - e| + 51 < |y| → f y = 0 := fun _ hy ↦
    refined_signed_test_zero_outside e S hy
  have hsupp : HasCompactSupport f := refined_signed_test_compact_at e S
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
  have hb (x : ℝ) : |f x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (Set.mem_range_self x)
  have h :=
    spline_dirichlet_explicit_formula hq hRH hEven hp hne hinv he hc
      (hc.integrable_of_hasCompactSupport hsupp) hsupp hR hb hK
      (fun t ↦ (refined_signed_fourier_le_corr e S t).trans (hFourier t))
  exact
    eq_sub_of_add_eq
      (by
        rw [add_comm]; exact h)

/-- Average the signed formulas of three primitive even pair characters at any cutoff.
The mean of their logarithmic conductors multiplies the value of the signed test at zero. -/
theorem refined_signed_pair_with_origin {p q r : ℕ} [NeZero (p * q)] [NeZero (p * r)]
    [NeZero (q * r)] (hp : Odd p) (hq : Odd q) (hr : Odd r) (hpq : 2 ≤ p * q) (hpr : 2 ≤ p * r)
    (hqr : 2 ≤ q * r) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {e S K : ℝ}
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
            ((Real.log (p * q : ℕ) + Real.log (p * r : ℕ) + Real.log (q * r : ℕ)) / 3) * f 0 +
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
      Real.log d * f 0 + G - splineCharacterZeroTerm χ f := by
    obtain ⟨he, hprim, hne⟩ := hχ
    have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
    have hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ := hGRH d χ hprim
    have h :=
      refined_signed_dirichlet_with_origin hd hRH he hprim hne hinv (e := e) (S := S) hK hFourier
    dsimp only at h
    rw [spline_dirichlet_zero_fourier hRH hprim hinv (spline_signed_test_even _ _)] at h
    have hReal := congrArg Complex.re h
    simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, G, f, splineCharacterZeroTerm] using hReal
  have hAvg :=
    spline_pair_arithmetic_average hp hq hr (fun _ hy ↦ refined_signed_test_zero_outside e S hy)
  dsimp only at hAvg
  rw [hAvg, hChar hpq h₁, hChar hpr h₂, hChar hqr h₃]
  unfold G
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
