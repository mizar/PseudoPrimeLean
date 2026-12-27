/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevXiIntegral
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonMassTail
public import PseudoPrime.Analysis.MellinTentError
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Replacing the real xi derivative by approximations in the psi integral -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The tent integral with any real approximation J to the
Poisson mass at displacement a. The elementary and gamma factors
are unchanged, so its error involves only the difference in masses. -/
noncomputable def psiSampleIntegral (a u h : ℝ) (J : ℝ → ℝ) : ℝ :=
  (∫ t : ℝ, 2 * (psiGamma a t - J t / a) * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re) / h ^ 2

/-- The exact integral for any nonnegative logarithmic shift u.
Use the real density to expose the Fourier pairing with the tent.
A positive integer endpoint is obtained by taking u = log n. -/
noncomputable def psiMassIntegral (a u h : ℝ) : ℝ :=
  (∫ t : ℝ, psiDensity a t * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re) / h ^ 2

/-- At u = log n the shifted integral is exactly the original
integer-cell integral, since all of their factors agree. -/
theorem psiMassIntegral_log (a : ℝ) (n : ℕ) (h : ℝ) :
    psiMassIntegral a (Real.log n) h = psiTentIntegral a n h := by rfl

/-- Split the new integrand into the original part and a term
linear in the difference M-J. This avoids independent growth
conditions on the gamma function in the approximate integral. -/
private theorem sample_decomposition (a u h : ℝ) (J : ℝ → ℝ) (t : ℝ) :
    2 * (psiGamma a t - J t / a) * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re =
      psiDensity a t * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re +
        (2 / a) *
          ((RiemannXi.poissonMass a t - J t) *
            (Analysis.mellinTentKernel (1 / 2 + a) h u t).re) := by
  rw [psiDensity]
  ring

/-- When the mass difference times the kernel is integrable,
the change of the real integral is exactly the corresponding
integral times 2/(a h²). Use linearity after the pointwise split. -/
theorem psiSampleIntegral_sub (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2)
    {u : ℝ} (hs : 0 ≤ u) (h : ℝ) {J : ℝ → ℝ}
    (hi :
      MeasureTheory.Integrable
        (fun t =>
          (RiemannXi.poissonMass a t - J t) * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re)) :
    psiSampleIntegral a u h J - psiMassIntegral a u h =
      2 / a *
          (∫ t,
            (RiemannXi.poissonMass a t - J t) * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re) /
        h ^ 2 := by
  have he := psiDensity_integrable hRH ha hb hs h
  simp only [psiSampleIntegral, psiMassIntegral, sample_decomposition,
    MeasureTheory.integral_add he (hi.const_mul (2 / a)), MeasureTheory.integral_const_mul, add_div,
    add_sub_cancel_left]

/-- Positive a and h allow division by h² after the envelope
estimate. The Fourier normalization then leaves the factor 4/a
times the kernel amplitude, independent of the small h². -/
private theorem sample_div_bound {a h T A B : ℝ} (ha : 0 < a) (hh : 0 < h)
    (he : |T| ≤ 2 * (A * h ^ 2) * B) : |2 / a * T / h ^ 2| ≤ 4 * A / a * B := by
  have hp := div_nonneg zero_le_two ha.le
  rw [abs_div, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sq_nonneg h),
    div_le_iff₀ (sq_pos_of_pos hh)]
  exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)

/-- At a nonnegative logarithmic shift u under RH with a in (0,1/2), h > 0,
U ≥ 1 and hU ≥ 2, a real mass approximation with absolute error
at most δ below U and at most d |t|/U above U gives a change at
most (4 A/a)(δ(2 + log U) + d). Integrate in three ranges and
cancel h² using the exact difference formula. -/
theorem psiSample_error (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) {u : ℝ}
    (hs : 0 ≤ u) {h U δ d : ℝ} (hh : 0 < h) (hU : 1 ≤ U) (hw : 2 ≤ h * U) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    {J : ℝ → ℝ} (hc : MeasureTheory.AEStronglyMeasurable J)
    (h0 : ∀ t, |t| ≤ U → |RiemannXi.poissonMass a t - J t| ≤ δ)
    (h1 : ∀ t, U < |t| → |RiemannXi.poissonMass a t - J t| * (U * |t|⁻¹) ≤ d) :
    |psiSampleIntegral a u h J - psiMassIntegral a u h| ≤
      4 * Analysis.tentAmplitude (1 / 2 + a) h u / a * (δ * (2 + Real.log U) + d) := by
  have hm := (RiemannXi.continuous_poissonMass hRH ha).aestronglyMeasurable.sub hc
  obtain ⟨hi, he⟩ :=
    Analysis.integral_tent_error (le_add_of_nonneg_right ha.le) hh.le hU hw hδ hd hm h0 h1 u
  rw [psiSampleIntegral_sub hRH ha hb hs h hi]
  exact sample_div_bound ha hh he

/-- For U ≥ 1, hU ≥ 2 and Y ≥ max(9, log(U+2)), it suffices to
control the absolute mass error by δ up to log height Y and by
the Poisson mass everywhere. If δ also dominates (U+2)Y exp(-Y),
then the outer cost is at most one additional δ by the analytic
tail bound under RH. The conclusion concerns the full integral. -/
theorem psiSample_error_log (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) {u : ℝ}
    (hs : 0 ≤ u) {h U Y δ : ℝ} (hh : 0 < h) (hU : 1 ≤ U) (hw : 2 ≤ h * U) (hY : 9 ≤ Y)
    (hu : Real.log (U + 2) ≤ Y) (hδ : 0 ≤ δ) (hd : (U + 2) * Y * Real.exp (-Y) ≤ δ) {J : ℝ → ℝ}
    (hc : MeasureTheory.AEStronglyMeasurable J)
    (hm : ∀ t, |RiemannXi.poissonMass a t - J t| ≤ RiemannXi.poissonMass a t)
    (he : ∀ t, Real.log (|t| + 2) ≤ Y → |RiemannXi.poissonMass a t - J t| ≤ δ) :
    |psiSampleIntegral a u h J - psiMassIntegral a u h| ≤
      4 * Analysis.tentAmplitude (1 / 2 + a) h u / a * (δ * (3 + Real.log U)) := by
  have hl (t : ℝ) (ht : |t| ≤ U) :=
    he t
      ((Real.log_le_log (add_pos_of_nonneg_of_pos (abs_nonneg t) zero_lt_two)
            (add_le_add_left ht 2)).trans
        hu)
  have hr (t : ℝ) (ht : U < |t|) :=
    (RiemannXi.poissonError_outer hRH ha hb.le (zero_lt_one.trans_le hU) hY ht (hm t) (he t)).trans
      (max_le le_rfl hd)
  exact (psiSample_error hRH ha hb hs hh hU hw hδ hδ hc hl hr).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
