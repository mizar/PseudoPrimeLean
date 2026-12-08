/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedZeroDeriv

/-! # Character zero comparison for the signed UKT test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The multiplicity-weighted real Fourier sum for one completed character. -/
noncomputable def splineCharacterZeroTerm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (f : ℝ → ℝ) : ℝ :=
  ∑' ρ : AnalyticNumberTheory.DirichletLFunction.CompletedZero χ,
    (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) * (splineAngularFourier f (ρ : ℂ).im).re

/-- For each primitive character under RH, the negative signed zero term
is bounded by the corresponding correlation term. -/
theorem refined_character_zero_compare {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (e S : ℝ) {K : ℝ}
    (hD : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    -splineCharacterZeroTerm χ (splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S) ≤
      splineCharacterZeroTerm χ refinedSplineCorrelation := by
  let Z := AnalyticNumberTheory.DirichletLFunction.CompletedZero χ
  let γ (ρ : Z) := (ρ : ℂ).im
  let w (ρ : Z) : ℝ := analyticOrderNatAt χ.completedLFunction (ρ : ℂ)
  let f (u : ℝ) := refinedSplineLinear (u - e / 2)
  have hw (ρ : Z) : 0 ≤ w ρ := Nat.cast_nonneg _
  have hi : MeasureTheory.Integrable f := refined_shifted_spline_integrable e
  have hinv := inv_ne_one.mpr hne
  have hs : Summable (fun ρ : Z ↦ w ρ / ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ 2) :=
    AnalyticNumberTheory.DirichletLFunction.summable_zero_invSquare_RH hq hRH hp hne hinv le_rfl
  have hm : Summable (fun ρ : Z ↦ w ρ * ‖splineAngularFourier f (γ ρ)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun ρ ↦ mul_nonneg (hw ρ) (sq_nonneg _)) _ (hs.mul_left K)
    intro ρ
    have hr :=
      AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
    have hsq : ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 + (γ ρ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, γ]
      ring
    have h := spline_angular_correlation hi (γ ρ)
    change
      splineAngularFourier
          (fun u ↦ ∫ y, refinedSplineLinear (-y - e / 2) * refinedSplineLinear (u - y - e / 2))
          (γ ρ) =
        _ at h
    rw [refined_shifted_correlation_eq] at h
    have hn := congrArg norm h
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
    rw [← hn, hsq]
    exact (mul_le_mul_of_nonneg_left (hD (γ ρ)) (hw ρ)).trans_eq (by ring)
  have h := spline_weighted_test_zero_sum_le γ w hw hi S hm
  change
    -splineCharacterZeroTerm χ (splineSignedTest f S) ≤
      ∑' ρ : Z,
        w ρ *
          (splineAngularFourier
              (fun u ↦ ∫ y, refinedSplineLinear (-y - e / 2) * refinedSplineLinear (u - y - e / 2))
              (γ ρ)).re at h
  rw [refined_shifted_correlation_eq] at h
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
