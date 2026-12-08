/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSignedGammaTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZeroBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Combined Gamma and zero bound for the signed UKT test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- In the UKT tail, the absolute Gamma term and the zeta correlation zero
term fit below a certified lower bound for the correlation pole. -/
theorem refined_signed_budget_le_pole {S : ℝ} (hS : 113 ≤ S) (hRH : RiemannHypothesis)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) S
    ((1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re +
        (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
          (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) *
            (splineAngularFourier refinedSplineCorrelation (ρ : ℂ).im).re) ≤
      2 *
        (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re := by
  have hg := (abs_lt.mp (refined_signed_gamma_pair_abs_lt_one hS (by norm_num only) hFourier)).2
  have hz := refined_correlation_zero_le_budget hRH hFourier
  dsimp only
  linarith only [hg, hz, hpole]

/-- The refined UKT cutoff is inside the signed Gamma decay range for the final tail. -/
theorem refined_appendix_tail_cutoff_gamma {L : ℝ} (hL : 10 ^ 25 ≤ L) :
    0 < 0.2700612758898217516112 * L ^ 2 ∧ 113 ≤ Real.log (0.2700612758898217516112 * L ^ 2) := by
  have hL0 : 0 < L := (by norm_num only : (0 : ℝ) < 10 ^ 25).trans_le hL
  have hX : 0 < 0.2700612758898217516112 * L ^ 2 := mul_pos (by norm_num only) (sq_pos_of_pos hL0)
  refine ⟨hX, ?_⟩
  have hSq : (10 ^ 25 : ℝ) ^ 2 ≤ L ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L + 10 ^ 25 by positivity)]
  have hLower : (2 : ℝ) ^ 164 ≤ 0.2700612758898217516112 * L ^ 2 := by
    calc
      _ ≤ 0.2700612758898217516112 * (10 ^ 25 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by norm_num only)
  have hLog := Real.log_le_log (show 0 < (2 : ℝ) ^ 164 by positivity) hLower
  rw [Real.log_pow] at hLog
  have h2 := Real.log_two_gt_d9
  norm_num only [Nat.cast_ofNat, OfNat.ofNat] at hLog
  linarith only [hLog, h2]

end PseudoPrime.PrimeTestBounds.MillerRabin
