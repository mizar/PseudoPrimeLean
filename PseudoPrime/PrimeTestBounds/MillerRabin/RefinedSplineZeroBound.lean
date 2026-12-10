/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMellin
import PseudoPrime.AnalyticNumberTheory.RiemannXi.FinerLLSConstants2
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroExclusion
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Quantitative zero sum for the refined spline correlation -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A Fourier bound at the xi ordinates suffices for the zero contribution,
including multiplicities under RH. -/
private theorem refined_zero_le_of_ordinates {K : ℝ} (hK : 0 ≤ K) (hRH : RiemannHypothesis)
    (hFourier :
      ∀ ρ : AnalyticNumberTheory.RiemannXi.Zero,
        ‖splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im‖ ≤ K / (1 / 4 + (ρ : ℂ).im ^ 2)) :
    (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
          (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re) ≤
      K * (462 / 10000) := by
  let Z := AnalyticNumberTheory.RiemannXi.Zero
  let w (ρ : Z) : ℝ := AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ)
  let a (ρ : Z) := w ρ * (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re
  let b (ρ : Z) := w ρ / ‖(ρ : ℂ)‖ ^ 2
  have hb : Summable b := AnalyticNumberTheory.RiemannXi.summable_inverse_square_mass_RH hRH
  have ha0 (ρ : Z) : 0 ≤ a ρ := by
    dsimp only [a]
    rw [refined_correlation_frequency, Complex.ofReal_re]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hab (ρ : Z) : a ρ ≤ K * b ρ := by
    have hρ : ‖(ρ : ℂ)‖ ^ 2 = 1 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        AnalyticNumberTheory.RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property]
      ring
    calc
      _ ≤ w ρ * ‖splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _)
      _ ≤ w ρ * (K / (1 / 4 + (ρ : ℂ).im ^ 2)) :=
        mul_le_mul_of_nonneg_left (hFourier ρ) (Nat.cast_nonneg _)
      _ = K * b ρ := by
        dsimp only [b]; rw [hρ]; ring
  change ∑' ρ, a ρ ≤ _
  calc
    _ ≤ ∑' ρ, K * b ρ :=
      (Summable.of_nonneg_of_le ha0 hab (hb.mul_left K)).tsum_le_tsum hab (hb.mul_left K)
    _ = K * (2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass) := by
      rw [tsum_mul_left, AnalyticNumberTheory.RiemannXi.tsum_zeroInvSq_eq_two_mass_RH hRH]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (by linarith only [AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_231_div_10000]) hK

/-- A rational Fourier decay constant bounds the correlation contribution of
all xi zeros under RH, including their multiplicities. -/
theorem refined_correlation_zero_le {K : ℝ} (hK : 0 ≤ K) (hRH : RiemannHypothesis)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
          (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re) ≤
      K * (462 / 10000) :=
  refined_zero_le_of_ordinates hK hRH fun ρ ↦ hFourier (ρ : ℂ).im

/-- The numerical zero budget follows from a uniform decay constant of
`7.44` for the refined spline correlation. -/
theorem refined_correlation_zero_le_budget (hRH : RiemannHypothesis)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
          (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re) <
      0.344 :=
  (refined_correlation_zero_le (by norm_num only) hRH hFourier).trans_lt (by norm_num only)

/-- The actual xi ordinates lie in the range with Fourier constant 4.2.
This gives a correlation zero budget of 0.195 under RH. -/
theorem refined_correlation_zero_sharp (hRH : RiemannHypothesis) :
    (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
          (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re) <
      0.195 := by
  have h :=
    refined_zero_le_of_ordinates (K := 4.2) (by norm_num only) hRH
      (fun ρ ↦ by
        apply refined_correlation_decay_large
        have hz := AnalyticNumberTheory.RiemannXi.riemannZeta_zero_of_riemannXi_zero ρ.property
        have hr := AnalyticNumberTheory.RiemannXi.riemannXi_zero_re_nonneg ρ.property
        have ht := AnalyticNumberTheory.RiemannZeta.zero_height_gt_two_pi hRH hz hr
        linarith only [ht, Real.pi_gt_three])
  exact h.trans_lt (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
