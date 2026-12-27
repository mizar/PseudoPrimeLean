/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.MellinZeroIntegral
public import PseudoPrime.AnalyticNumberTheory.General.MellinCompletionIntegrals

/-!
# Completion-zero and arithmetic Mellin identities

Combine the actual completion-zero formula with the evaluated arithmetic pair.
Functional reflection and coefficient convergence also supply integrability
of both ordinary and dual terms, allowing the difference inside the integrals.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- Absolute coefficient convergence, a vertically integrable weight and the
negative L-series formula for the ordinary logarithmic derivative imply
integrability of both the original and reflected conjugate weighted derivatives.
Use termwise integral convergence for the original and conjugate coefficients.
This permits subtraction of arithmetic terms inside the completion integrals. -/
theorem integrable_paired_logDeriv_mellin_of_LSeries (L : ℂ → ℂ) (a : ℕ → ℂ) (σ : ℝ) (W : ℂ → ℂ)
    (hs : LSeriesSummable a (σ : ℂ)) (hw : Complex.VerticalIntegrable W σ)
    (hlog : ∀ T : ℝ, logDeriv L ((σ : ℂ) + T * Complex.I) = -LSeries a ((σ : ℂ) + T * Complex.I)) :
    MeasureTheory.Integrable
        (fun T : ℝ ↦ logDeriv L ((σ : ℂ) + T * Complex.I) * W ((σ : ℂ) + T * Complex.I)) ∧
      MeasureTheory.Integrable
        (fun T : ℝ ↦
          star (logDeriv L ((σ : ℂ) + (-T) * Complex.I)) * W ((σ : ℂ) + T * Complex.I)) := by
  have hb : LSeriesSummable (fun n ↦ star (a n)) (σ : ℂ) := by
    apply PseudoPrime.NumberTheory.lSeriesSummable_star
    simpa only [Complex.star_def, Complex.conj_ofReal] using hs
  constructor
  · apply (integrable_LSeries_mellin a W σ hs hw).neg.congr
    exact
      MeasureTheory.ae_of_all _ fun T ↦ by
        dsimp only [Pi.neg_apply]
        rw [hlog, neg_mul]
  · apply (integrable_LSeries_mellin (fun n ↦ star (a n)) W σ hb hw).neg.congr
    exact
      MeasureTheory.ae_of_all _ fun T ↦ by
        dsimp only [Pi.neg_apply]
        rw [PseudoPrime.NumberTheory.lSeries_star]
        have hp : star ((σ : ℂ) + T * Complex.I) = (σ : ℂ) + (-T : ℝ) * Complex.I := by
          simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
            Complex.ofReal_neg]
          ring
        have hh :
          logDeriv L ((σ : ℂ) + (-T) * Complex.I) = -LSeries a ((σ : ℂ) + (-T) * Complex.I) := by
          simpa only [Complex.ofReal_neg] using hlog (-T)
        rw [hp, Complex.ofReal_neg, hh, star_neg]
        simp only [neg_mul]

end PseudoPrime.AnalyticNumberTheory.General
