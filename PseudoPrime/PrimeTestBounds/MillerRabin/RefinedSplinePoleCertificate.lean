/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Reduction of the zeta pole to weighted sums of spline heights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exponential moment of a unit grid hat. The same factor multiplies
every height in a uniform spline grid. -/
noncomputable def splineHatMoment (s : ℝ) : ℝ :=
  ∫ x, Real.exp (s * x) * splineGridHat x

/-- The unit hat vanishes outside its closed support interval. -/
private theorem compact_spline_grid_hat : HasCompactSupport splineGridHat := by
  apply HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc
  intro x hx
  have habs : 1 < |x| := lt_of_not_ge fun h ↦ hx (abs_le.mp h)
  rw [splineGridHat, max_eq_left (by linarith only [habs])]

/-- The hat and each of its exponential moments are continuous. -/
private theorem continuous_spline_hat_weight (s : ℝ) :
    Continuous (fun x ↦ Real.exp (s * x) * splineGridHat x) := by
  unfold splineGridHat
  fun_prop

/-- The hat has unit integral, obtained by integrating the two affine
pieces between the three grid knots. -/
private theorem integral_spline_grid_hat : (∫ x, splineGridHat x) = 1 := by
  have hc : Continuous splineGridHat := by
    unfold splineGridHat
    fun_prop
  have hsupport : Function.support splineGridHat ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro x hx
    have habs : |x| < 1 := by
      by_contra! h
      exact hx (by rw [splineGridHat, max_eq_left (sub_nonpos.mpr h)])
    exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport, ←
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1)]
  have hl : (∫ x in (-1 : ℝ)..0, splineGridHat x) = ∫ x in (-1 : ℝ)..0, (1 + x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num only : (-1 : ℝ) ≤ 0)] at hx
    rw [splineGridHat, abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_right (by linarith only [hx.1])]
  have hr : (∫ x in (0 : ℝ)..1, splineGridHat x) = ∫ x in (0 : ℝ)..1, (1 - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [splineGridHat, abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr hx.2)]
  have hl₁ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume (-1) 0 :=
    continuous_const.intervalIntegrable _ _
  have hr₁ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hl₂ : IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume (-1) 0 :=
    continuous_id.intervalIntegrable _ _
  have hr₂ : IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [hl, hr, intervalIntegral.integral_add hl₁ hl₂, intervalIntegral.integral_sub hr₁ hr₂]
  norm_num only [intervalIntegral.integral_const, integral_id, sub_neg_eq_add, zero_add,
    smul_eq_mul]

/-- By symmetry and the tangent bound for the exponential, every
exponential moment of the unit hat is at least its unweighted area. -/
theorem one_le_spline_hat_moment (s : ℝ) : 1 ≤ splineHatMoment s := by
  let f (x : ℝ) := Real.exp (s * x) * splineGridHat x
  let g (x : ℝ) := Real.exp (-s * x) * splineGridHat x
  have hf : MeasureTheory.Integrable f :=
    (continuous_spline_hat_weight s).integrable_of_hasCompactSupport
      compact_spline_grid_hat.mul_left
  have hg : MeasureTheory.Integrable g :=
    (continuous_spline_hat_weight (-s)).integrable_of_hasCompactSupport
      compact_spline_grid_hat.mul_left
  have he : (∫ x, g x) = splineHatMoment s := by
    unfold splineHatMoment
    rw [← MeasureTheory.integral_neg_eq_self f MeasureTheory.volume]
    simp only [f, g, splineGridHat, abs_neg, mul_neg, neg_mul]
  have hh : MeasureTheory.Integrable splineGridHat := by
    have hc : Continuous splineGridHat := by
      unfold splineGridHat; fun_prop
    exact hc.integrable_of_hasCompactSupport compact_spline_grid_hat
  have h :=
    MeasureTheory.integral_mono (hh.const_mul 2) (hf.add hg)
      (show ∀ x, 2 * splineGridHat x ≤ f x + g x from fun x ↦ by
        have hw : (2 : ℝ) ≤ Real.exp (s * x) + Real.exp (-s * x) := by
          have ha := Real.add_one_le_exp (s * x)
          have hb := Real.add_one_le_exp (-(s * x))
          rw [neg_mul]
          linarith only [ha, hb]
        have hhat : 0 ≤ splineGridHat x := by
          unfold splineGridHat; exact le_max_left _ _
        simpa only [f, g, add_mul, neg_mul] using mul_le_mul_of_nonneg_right hw hhat)
  change (∫ x, 2 * splineGridHat x) ≤ ∫ x, f x + g x at h
  rw [MeasureTheory.integral_const_mul, integral_spline_grid_hat, MeasureTheory.integral_add hf hg,
    he] at h
  change 2 * 1 ≤ splineHatMoment s + splineHatMoment s at h
  linarith only [h]

/-- The weighted height sum for the refined grid, normalized by the
height scale and the grid width. -/
noncomputable def refinedSplineExpSum (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 289281,
      (refinedSplineSample i : ℝ) * Real.exp (s * ((i : ℝ) / 10240 - 13 / 4))) /
    (10240 * 10 ^ 15)

/-- The continuous spline moment factors into a universal hat moment
and the normalized weighted sum of its grid heights. -/
theorem refined_spline_exp_moment_eq (s : ℝ) :
    (∫ u, Real.exp (s * u) * refinedSplineLinear u) =
      splineHatMoment (s / 10240) * refinedSplineExpSum s := by
  let A (i : ℕ) : ℝ := (i : ℝ) - 10240 * (13 / 4)
  let H (x : ℝ) := Real.exp ((s / 10240) * x) * splineGridHat x
  let c (i : ℕ) : ℝ := refinedSplineSample i * Real.exp (s * ((i : ℝ) / 10240 - 13 / 4))
  let F (i : ℕ) (u : ℝ) := c i * H (10240 * u - A i)
  have hH : MeasureTheory.Integrable H :=
    (continuous_spline_hat_weight (s / 10240)).integrable_of_hasCompactSupport
      compact_spline_grid_hat.mul_left
  have hFi (i : ℕ) : MeasureTheory.Integrable (F i) := by
    have hs := hH.comp_sub_right (A i)
    exact (hs.comp_mul_left' (by norm_num only : (10240 : ℝ) ≠ 0)).const_mul _
  have he (i : ℕ) (u : ℝ) :
    Real.exp (s * u) * ((refinedSplineSample i : ℝ) * splineGridHat (10240 * (u + 13 / 4) - i)) =
      F i u := by
    dsimp only [F, c, H, A]
    rw [show 10240 * u - ((i : ℝ) - 10240 * (13 / 4)) = 10240 * (u + 13 / 4) - i by ring]
    rw [show s * u = s * ((i : ℝ) / 10240 - 13 / 4) + s / 10240 * (10240 * (u + 13 / 4) - i) by
        ring,
      Real.exp_add]
    ring
  have hrow (i : ℕ) : (∫ u, F i u) = c i * (splineHatMoment (s / 10240) / 10240) := by
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun x ↦ H (x - A i)),
      MeasureTheory.integral_sub_right_eq_self]
    simp only [abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10240⁻¹), smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm (10240⁻¹ : ℝ)]
    simp only [H, splineHatMoment, div_eq_mul_inv]
  have hfun (u : ℝ) :
    Real.exp (s * u) * refinedSplineLinear u = (∑ i ∈ Finset.range 289281, F i u) / 10 ^ 15 := by
    simp only [refinedSplineLinear, ← mul_div_assoc, Finset.mul_sum, he]
  simp only [hfun, MeasureTheory.integral_div, MeasureTheory.integral_finsetSum _ (fun i _ ↦ hFi i),
    hrow, ← Finset.sum_mul]
  change
    (∑ i ∈ Finset.range 289281, c i) * (splineHatMoment (s / 10240) / 10240) / 10 ^ 15 =
      splineHatMoment (s / 10240) * ((∑ i ∈ Finset.range 289281, c i) / (10240 * 10 ^ 15))
  ring

/-- Positive lower certificates for the two weighted height sums give
a certified lower bound on twice the autocorrelation pole contribution. -/
theorem refined_correlation_pole_lower {a b : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : a ≤ refinedSplineExpSum (-(1 / 2))) (hb : b ≤ refinedSplineExpSum (1 / 2)) :
    2 * a * b ≤
      2 *
        (AnalyticNumberTheory.General.fourierLaplace (fun u ↦ (refinedSplineCorrelation u : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re := by
  rw [refined_correlation_fourier_pole, Complex.ofReal_re, refined_spline_exp_moment_eq,
    refined_spline_exp_moment_eq]
  have hl :=
    ha.trans (le_mul_of_one_le_left (ha₀.trans ha) (one_le_spline_hat_moment (-(1 / 2) / 10240)))
  have hr :=
    hb.trans (le_mul_of_one_le_left (hb₀.trans hb) (one_le_spline_hat_moment ((1 / 2) / 10240)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hl hr hb₀ (ha₀.trans hl)) (by norm_num only)

/-- Common scale for the two executable weighted height enclosures. -/
def refinedPoleScale : ℤ :=
  10 ^ 20

/-- Enclose the exponential at half the first grid exponent, allowing
the full initial factor to be obtained by squaring. -/
private def refinedPoleHalfFirst (positive : Bool) : Analysis.IntegerInterval :=
  if positive then ⟨44374731008107987184, 44374731008107987185⟩
  else ⟨225353478721320854485, 225353478721320854486⟩

/-- Enclose the exponential ratio for either direction of the weight. -/
private def refinedPoleRatio (positive : Bool) : Analysis.IntegerInterval :=
  if positive then ⟨100004882931711229829, 100004882931711229830⟩
  else ⟨99995117306707349319, 99995117306707349320⟩

/-- The small exponential enclosures follow from the Taylor remainder. -/
private theorem refined_pole_ratio_contains (positive : Bool) :
    (refinedPoleRatio positive).Contains refinedPoleScale
      (Real.exp ((if positive then (1 / 2 : ℝ) else -(1 / 2)) / 10240)) := by
  cases positive
  · have h := Real.exp_bound (x := (-(1 / 20480) : ℝ)) (n := 12) (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;>
      norm_num only [refinedPoleRatio, refinedPoleScale, Bool.false_eq_true, ite_false] <;>
      linarith only [hl, hu]
  · have h := Real.exp_bound (x := (1 / 20480 : ℝ)) (n := 12) (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;> norm_num only [refinedPoleRatio, refinedPoleScale, ite_true] <;>
      linarith only [hl, hu]

/-- The starting factors are certified by Taylor bounds at arguments
of magnitude less than one, before applying the squaring step. -/
private theorem refined_pole_half_first_contains (positive : Bool) :
    (refinedPoleHalfFirst positive).Contains refinedPoleScale
      (Real.exp ((if positive then (1 / 2 : ℝ) else -(1 / 2)) * (-13 / 8))) := by
  cases positive
  · have h := Real.exp_bound (x := (13 / 16 : ℝ)) (n := 24) (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;>
      norm_num only [refinedPoleHalfFirst, refinedPoleScale, Bool.false_eq_true, ite_false] <;>
      linarith only [hl, hu]
  · have h := Real.exp_bound (x := (-(13 / 16) : ℝ)) (n := 24) (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;> norm_num only [refinedPoleHalfFirst, refinedPoleScale, ite_true] <;>
      linarith only [hl, hu]

end PseudoPrime.PrimeTestBounds.MillerRabin
