/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSignedBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaFormula
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Signed prime-power upper bound for the refined UKT tail -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed upper bound follows once the signed Gamma term and zeta
correlation zero term fit within the zeta correlation pole term. -/
theorem refined_signed_ukt_upper_of_gamma {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hRH : RiemannHypothesis) {X e K : ℝ} (hX : 0 < X) (hS : 50 + e ≤ Real.log X)
    (hcut : 113 / 4 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2))
    (hbudget :
      let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) (Real.log X)
      ((1 / (2 * Real.pi) : ℝ) •
              AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re +
          (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
            (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
              (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re) ≤
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    (∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - e)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m *
            refinedSplineTranslatedKernel e (Real.log X - Real.log m))) ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 := by
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
  let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
  let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
  have za :=
    refined_character_zero_compare hpq (hGRH (p * q) a ha.1) ha.1 ha.2.1 e (Real.log X) hFourier
  have zb :=
    refined_character_zero_compare hpr (hGRH (p * r) b hb.1) hb.1 hb.2.1 e (Real.log X) hFourier
  have zc :=
    refined_character_zero_compare hqr (hGRH (q * r) c hc.1) hc.1 hc.2.1 e (Real.log X) hFourier
  have hsign := refined_signed_ukt_formula hn ho hu hprod hp hq hr hGRH hS hK hFourier hpass
  have hcorr := refined_corr_ukt_formula hn ho hu hprod hp hq hr hGRH hK hFourier hpass
  have hzeta := refined_correlation_zeta_real hRH hK hFourier
  have hcancel :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * refinedSplineCorrelation (Real.log m))) =
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedSplineCorrelation (Real.log m) := by
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
    · by_cases hle : (m : ℝ) ≤ X
      · rw [spline_pair_trace_one hn ho hu hprod hp hq hr hpass (Nat.pos_of_ne_zero hm) hle,
          one_mul]
      · have hl := Real.log_le_log hX (le_of_not_ge hle)
        have hh := (hcut.trans hl).trans (le_abs_self (Real.log (m : ℝ)))
        rw [refinedSplineCorrelation, refined_spline_correlation_zero hh, mul_zero, mul_zero]
  dsimp only at hsign hcorr hbudget
  dsimp only [a, b, c] at za zb zc
  rw [refined_signed_prime_sum_eq hp hq hr hS] at hsign
  rw [hcancel] at hcorr
  linarith only [za, zb, zc, hsign, hcorr, hzeta, hbudget]

/-- The numerical Fourier decay estimate supplies the remaining budget in
the signed upper bound for uniform Korselt triples. -/
theorem refined_signed_ukt_upper_tail {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X) (hS : 113 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    (∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m *
            refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X - Real.log m))) ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 := by
  apply
    refined_signed_ukt_upper_of_gamma hn ho hu hprod hp hq hr hGRH hRH hX (by linarith only [hS])
      (by linarith only [hS]) hpass (by norm_num only) hFourier
  exact refined_signed_budget_le_pole hS hRH hFourier hpole

end PseudoPrime.PrimeTestBounds.MillerRabin
