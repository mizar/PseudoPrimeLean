/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSmooth
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonFactors
public import PseudoPrime.Analysis.MellinTentPair
import PseudoPrime.AnalyticNumberTheory.RiemannXi.LogDerivZeta
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaLogHalfPlaneRH
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real-part transform of the Chebyshev error -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The real gamma term at s = 1/2+a+it in the completed
logarithmic derivative. The subtraction of one accounts for
centering the Chebyshev function by x. -/
noncomputable def psiGamma (a t : ℝ) : ℝ :=
  (Complex.digamma (RiemannXi.horizontalPoint a t / 2 + 1)).re / 2 - 1 - Real.log Real.pi / 2

/-- The real density used in the exact integral. At displacement
0 < a < 1/2 under RH it equals twice the real part of the regularized
psi transform multiplied by its argument. -/
noncomputable def psiDensity (a t : ℝ) : ℝ :=
  2 * (psiGamma a t - RiemannXi.poissonMass a t / a)

/-- Express the Fourier transform in unscaled angular frequency
on a vertical line. Use the damped Mellin identity on the
positive ray and the zero extension on its complement. -/
theorem psiSignal_angular (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b) (t : ℝ) :
    Analysis.angularFourier (psiSignal b) t = psiTransform (Analysis.linePoint b t) := by
  have he (y : ℝ) :
    psiSignal b y * Analysis.angularPhase y t =
      (Set.Ici 0).indicator
        (fun u => (psiDamped b u : ℂ) * Complex.exp (((-(t * u) : ℝ) : ℂ) * Complex.I)) y := by
    rw [psiSignal, psiProfile, Set.indicator_mul_left, Analysis.angularPhase_comm]
    by_cases hy : y ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Complex.ofReal_zero, zero_mul,
        zero_mul]
  simp only [Analysis.angularFourier, he, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact (psi_damped_fourier hRH hb t).2

/-- The Mellin variable times the centered transform simplifies
to the negative zeta logarithmic derivative, the pole and the
constant -1. Cancel the two nonzero denominators separately. -/
private theorem line_mul_psiTransform (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (h1 : s ≠ 1) : s * psiTransform s = -logDeriv riemannZeta s - (1 + 1 / (s - 1)) := by
  have hn := Complex.ne_zero_of_re_pos ((half_pos zero_lt_one).trans hs)
  have hp : s * (1 / (s - 1)) = 1 + 1 / (s - 1) := by
    have hc := mul_div_cancel₀ (1 : ℂ) (sub_ne_zero.mpr h1)
    rw [sub_mul, one_mul] at hc
    exact sub_eq_iff_eq_add.mp hc
  rw [psiTransform_eq_zeta hRH hs h1, mul_sub, hp, mul_comm s (riemannZeta s), div_mul_eq_div_div,
    mul_div_cancel₀ _ hn, logDeriv_apply, neg_div]

/-- At a displacement strictly between zero and one half the
point is to the right of the critical line and distinct from one.
These are precisely the two regularity conditions used below. -/
private theorem psiDensity_strip {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) (t : ℝ) :
    1 / 2 < (RiemannXi.horizontalPoint a t).re ∧ RiemannXi.horizontalPoint a t ≠ 1 := by
  have he := RiemannXi.horizontalPoint_re a t
  refine ⟨by linarith only [he, ha], fun hz => ?_⟩
  rw [hz, Complex.one_re] at he
  linarith only [hb, he]

/-- For a positive displacement below one half, the paired
transform contains only the gamma term and the scaled real xi
logarithmic derivative. All pole terms cancel before estimation. -/
theorem psiDensity_eq (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) (t : ℝ) :
    psiDensity a t =
      2 *
        (Analysis.linePoint (1 / 2 + a) t *
            Analysis.angularFourier (psiSignal (1 / 2 + a)) t).re := by
  let s := RiemannXi.horizontalPoint a t
  obtain ⟨hs, h1⟩ := psiDensity_strip ha hb t
  have hf :=
    RiemannXi.logDeriv_eq_pole_gamma_zeta_of_regular (show -2 < s.re from by linarith only [hs]) h1
      (zeta_ne_zero_right_of_RH hRH hs h1)
  rw [psiSignal_angular hRH (lt_add_of_pos_right _ ha)]
  change psiDensity a t = 2 * (s * psiTransform s).re
  rw [line_mul_psiTransform hRH hs h1, psiDensity, psiGamma, RiemannXi.poissonMass,
    mul_div_cancel_left₀ _ ha.ne', hf]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.log_re, Complex.norm_of_nonneg Real.pi_pos.le]
  ring

/-- The real-density kernel is absolutely integrable whenever the
displacement lies in (0,1/2) under RH and u is nonnegative. Apply
the general absolute convergence theorem to the damped psi input. -/
theorem psiDensity_integrable (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2)
    {u : ℝ} (hu : 0 ≤ u) (h : ℝ) :
    MeasureTheory.Integrable
      (fun t => psiDensity a t * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re) := by
  have he := lt_add_of_pos_right (1 / 2 : ℝ) ha
  simp only [psiDensity_eq hRH ha hb]
  exact
    Analysis.integrable_real_tent (g := psiProfile (1 / 2 + a)) (psiSignal_integrable hRH he)
      ((half_pos zero_lt_one).trans he) hu h

/-- Under RH integrate the density against a tent kernel to obtain
the difference of two weighted real tent averages of the damped
psi profile. The initial endpoint at zero is included in the support. -/
theorem psiDensity_integral (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2)
    {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    (∫ t : ℝ, psiDensity a t * (Analysis.mellinTentKernel (1 / 2 + a) h u t).re) =
      ∫ y : ℝ,
        psiProfile (1 / 2 + a) y *
          (Real.exp ((1 / 2 + a) * y) * (Analysis.logTent h (y - u) - Analysis.logTent h y)) := by
  have he := lt_add_of_pos_right (1 / 2 : ℝ) ha
  simp only [psiDensity_eq hRH ha hb]
  refine
    Analysis.integral_real_tent (g := psiProfile (1 / 2 + a)) (psiSignal_integrable hRH he) ?_
      ((half_pos zero_lt_one).trans he) hh hu
  intro y hy
  exact Set.indicator_of_notMem (not_le.mpr hy) _

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
