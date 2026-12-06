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
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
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
    have hc : Continuous splineGridHat := by unfold splineGridHat; fun_prop
    exact hc.integrable_of_hasCompactSupport compact_spline_grid_hat
  have h := MeasureTheory.integral_mono (hh.const_mul 2) (hf.add hg) (show
      ∀ x, 2 * splineGridHat x ≤ f x + g x from fun x ↦ by
    have hw : (2 : ℝ) ≤ Real.exp (s * x) + Real.exp (-s * x) := by
      have ha := Real.add_one_le_exp (s * x)
      have hb := Real.add_one_le_exp (-(s * x))
      rw [neg_mul]
      linarith only [ha, hb]
    have hhat : 0 ≤ splineGridHat x := by unfold splineGridHat; exact le_max_left _ _
    simpa only [f, g, add_mul, neg_mul] using mul_le_mul_of_nonneg_right hw hhat)
  change (∫ x, 2 * splineGridHat x) ≤ ∫ x, f x + g x at h
  rw [MeasureTheory.integral_const_mul, integral_spline_grid_hat, MeasureTheory.integral_add hf hg,
    he] at h
  change 2 * 1 ≤ splineHatMoment s + splineHatMoment s at h
  linarith only [h]

/-- The weighted height sum for the refined grid, normalized by the
height scale and the grid width. -/
noncomputable def refinedSplineExpSum (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 289281, (refinedSplineSample i : ℝ) *
    Real.exp (s * ((i : ℝ) / 10240 - 13 / 4))) / (10240 * 10 ^ 15)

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
  have he (i : ℕ) (u : ℝ) : Real.exp (s * u) *
    ((refinedSplineSample i : ℝ) * splineGridHat (10240 * (u + 13 / 4) - i)) = F i u := by
    dsimp only [F, c, H, A]
    rw [show 10240 * u - ((i : ℝ) - 10240 * (13 / 4)) = 10240 * (u + 13 / 4) - i by ring]
    rw [show s * u = s * ((i : ℝ) / 10240 - 13 / 4) +
      s / 10240 * (10240 * (u + 13 / 4) - i) by ring, Real.exp_add]
    ring
  have hrow (i : ℕ) : (∫ u, F i u) = c i * (splineHatMoment (s / 10240) / 10240) := by
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun x ↦ H (x - A i)),
      MeasureTheory.integral_sub_right_eq_self]
    simp only [abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10240⁻¹), smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm (10240⁻¹ : ℝ)]
    simp only [H, splineHatMoment, div_eq_mul_inv]
  have hfun (u : ℝ) : Real.exp (s * u) * refinedSplineLinear u =
      (∑ i ∈ Finset.range 289281, F i u) / 10 ^ 15 := by
    simp only [refinedSplineLinear, ← mul_div_assoc, Finset.mul_sum, he]
  simp only [hfun, MeasureTheory.integral_div,
    MeasureTheory.integral_finsetSum _ (fun i _ ↦ hFi i), hrow, ← Finset.sum_mul]
  change (∑ i ∈ Finset.range 289281, c i) * (splineHatMoment (s / 10240) / 10240) /
    10 ^ 15 = splineHatMoment (s / 10240) * ((∑ i ∈ Finset.range 289281, c i) / (10240 * 10 ^ 15))
  ring

/-- Positive lower certificates for the two weighted height sums give
a certified lower bound on twice the autocorrelation pole contribution. -/
theorem refined_correlation_pole_lower {a b : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : a ≤ refinedSplineExpSum (-(1 / 2))) (hb : b ≤ refinedSplineExpSum (1 / 2)) :
    2 * a * b ≤
      2 * (AnalyticNumberTheory.General.fourierLaplace (fun u ↦ (refinedSplineCorrelation u : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re := by
  rw [refined_correlation_fourier_pole, Complex.ofReal_re,
    refined_spline_exp_moment_eq, refined_spline_exp_moment_eq]
  have hl := ha.trans (le_mul_of_one_le_left (ha₀.trans ha)
    (one_le_spline_hat_moment (-(1 / 2) / 10240)))
  have hr := hb.trans (le_mul_of_one_le_left (hb₀.trans hb)
    (one_le_spline_hat_moment ((1 / 2) / 10240)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hl hr hb₀ (ha₀.trans hl)) (by norm_num only)

/-- Read the cached interior height and retain zero at both endpoints. -/
private def refinedPoleSample (i : ℕ) : ℤ :=
  if 0 < i ∧ i < 289280 then refinedSplineCachedSample (i - 1) else 0

/-- The cached height agrees with the spline grid through its last knot. -/
private theorem refined_pole_sample_eq {i : ℕ} (hi : i < 289281) :
    refinedPoleSample i = refinedSplineSample i := by
  by_cases h : 0 < i ∧ i < 289280
  · have he := Nat.sub_add_cancel (Nat.succ_le_of_lt h.1)
    have hj : i - 1 < 289279 := Nat.lt_of_succ_lt_succ (he.symm ▸ h.2)
    rw [refinedPoleSample, ite_eq_left h, refined_spline_cached_sample_eq hj, he]
  · rw [refinedPoleSample, ite_eq_right h]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact refined_spline_start_zero.symm
    · have he : i = 289280 := le_antisymm (Nat.le_of_lt_succ hi)
        (Nat.le_of_not_gt fun hj ↦ h ⟨hp, hj⟩)
      rw [he, refined_spline_end_zero]

/-- Convert a cached height to an exact fixed-point row. -/
private def refinedPoleRow (G : ℤ) (i : ℕ) : Analysis.IntegerInterval :=
  ⟨G * refinedPoleSample i, G * refinedPoleSample i⟩

/-- Fixed-point enclosure for the unnormalized weighted height sum.
The first factor is the weight at the left grid endpoint and the
ratio is the change in weight over one grid step. -/
def refinedPoleInterval (G : ℤ) (first ratio : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  Analysis.roundedProduct G first
    (refinedMassBlock G ratio (refinedPoleRow G) 0 289281 ⟨0, 0⟩)

/-- The interval Horner calculation encloses the height sum after the
grid width and the height normalization are restored. -/
theorem refined_pole_interval_contains {G : ℤ} (hG : 0 < G) {s : ℝ}
    {first ratio : Analysis.IntegerInterval}
    (hfirst : first.Contains G (Real.exp (s * (-13 / 4))))
    (hratio : ratio.Contains G (Real.exp (s / 10240))) :
    (refinedPoleInterval G first ratio).Contains G
      ((10240 * 10 ^ 15) * refinedSplineExpSum s) := by
  have hGR : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hrow (j : ℕ) (hj : j < 289281) :
      (refinedPoleRow G (0 + j)).Contains G (refinedSplineSample (0 + j)) := by
    simp only [refinedPoleRow, Nat.zero_add, refined_pole_sample_eq hj,
      Analysis.IntegerInterval.Contains, Int.cast_mul]
    rw [mul_div_cancel_left₀ _ hGR.ne']
    exact ⟨le_rfl, le_rfl⟩
  have hz : (⟨0, 0⟩ : Analysis.IntegerInterval).Contains G 0 := by
    simp only [Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div]
    exact ⟨le_rfl, le_rfl⟩
  have h := Analysis.roundedProduct_contains hG hfirst
    (refined_mass_block_contains hG hratio (refinedPoleRow G) (fun i ↦ (refinedSplineSample i : ℝ))
      0 289281 hrow hz)
  simp only [Nat.zero_add, mul_zero, add_zero] at h
  have he : Real.exp (s * (-13 / 4)) *
      (∑ j ∈ Finset.range 289281, Real.exp (s / 10240) ^ j * (refinedSplineSample j : ℝ)) =
      (10240 * 10 ^ 15) * refinedSplineExpSum s := by
    have hc (x : ℝ) : (10240 * 10 ^ 15) * (x / (10240 * 10 ^ 15)) = x := by ring
    rw [refinedSplineExpSum, hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add,
      show s * (-13 / 4) + (i : ℝ) * (s / 10240) =
        s * ((i : ℝ) / 10240 - 13 / 4) by ring, mul_comm]
  exact he ▸ h

/-- Common scale for the two executable weighted height enclosures. -/
def refinedPoleScale : ℤ := 10 ^ 20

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
  · have h := Real.exp_bound (x := (-(1 / 20480) : ℝ)) (n := 12)
      (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;> norm_num only [refinedPoleRatio, refinedPoleScale, Bool.false_eq_true,
      ite_false] <;> linarith only [hl, hu]
  · have h := Real.exp_bound (x := (1 / 20480 : ℝ)) (n := 12)
      (by norm_num only) (by decide)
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
  · have h := Real.exp_bound (x := (13 / 16 : ℝ)) (n := 24)
      (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;> norm_num only [refinedPoleHalfFirst, refinedPoleScale, Bool.false_eq_true,
      ite_false] <;>
      linarith only [hl, hu]
  · have h := Real.exp_bound (x := (-(13 / 16) : ℝ)) (n := 24)
      (by norm_num only) (by decide)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
    constructor <;> norm_num only [refinedPoleHalfFirst, refinedPoleScale, ite_true] <;>
      linarith only [hl, hu]

/-- The complete Horner interval for the selected half-exponential weight. -/
def refinedPoleFixed (positive : Bool) : Analysis.IntegerInterval :=
  refinedPoleInterval refinedPoleScale
    (Analysis.roundedProduct refinedPoleScale (refinedPoleHalfFirst positive)
      (refinedPoleHalfFirst positive)) (refinedPoleRatio positive)

/-- The concrete executable pole interval encloses the corresponding
weighted grid sum. The only large computation is the Horner evaluation. -/
theorem refined_pole_fixed_contains (positive : Bool) :
    (refinedPoleFixed positive).Contains refinedPoleScale
      ((10240 * 10 ^ 15) * refinedSplineExpSum (if positive then (1 / 2 : ℝ) else -(1 / 2))) := by
  let s : ℝ := if positive then 1 / 2 else -(1 / 2)
  have hG : 0 < refinedPoleScale := by decide +kernel
  have h := refined_pole_half_first_contains positive
  have hm := Analysis.roundedProduct_contains hG h h
  change Analysis.IntegerInterval.Contains _ refinedPoleScale
    (Real.exp (s * (-13 / 8)) * Real.exp (s * (-13 / 8))) at hm
  rw [← Real.exp_add, show s * (-13 / 8) + s * (-13 / 8) = s * (-13 / 4) by ring] at hm
  exact refined_pole_interval_contains hG hm (refined_pole_ratio_contains positive)

/-- These two integer lower-endpoint checks suffice for the pole budget
used in Appendix A. No exponential arithmetic remains in the checks. -/
theorem refined_pole_lower_of_ticks
    (hneg : 198515 * (10240 * (10 : ℤ) ^ 30) ≤ (refinedPoleFixed false).lower)
    (hpos : 3883685 * (10240 * (10 : ℤ) ^ 30) ≤ (refinedPoleFixed true).lower) :
    (154.19 : ℝ) <
      2 * (AnalyticNumberTheory.General.fourierLaplace (fun u ↦ (refinedSplineCorrelation u : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re := by
  have hl := (Int.cast_le (R := ℝ)).mpr hneg
  have hr := (Int.cast_le (R := ℝ)).mpr hpos
  have hn := (refined_pole_fixed_contains false).1
  have hp := (refined_pole_fixed_contains true).1
  have hscale : (0 : ℝ) < refinedPoleScale := by norm_num only [refinedPoleScale, Int.cast_pow,
    Int.cast_ofNat]
  have ha : (1.98515 : ℝ) ≤ refinedSplineExpSum (-(1 / 2)) := by
    have h := (div_le_div_of_nonneg_right hl hscale.le).trans hn
    norm_num only [refinedPoleScale, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Bool.false_eq_true, ite_false] at h
    linarith only [h]
  have hb : (38.83685 : ℝ) ≤ refinedSplineExpSum (1 / 2) := by
    have h := (div_le_div_of_nonneg_right hr hscale.le).trans hp
    norm_num only [refinedPoleScale, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ite_true] at h
    linarith only [h]
  exact (show (154.19 : ℝ) < 2 * 1.98515 * 38.83685 from by norm_num only).trans_le
    (refined_correlation_pole_lower (by norm_num only) (by norm_num only) ha hb)

/-- Kernel-friendly Horner evaluation. Heights advance forward from an
explicit seed while Horner steps unwind from right to left. The pair
also returns the seed for the next interval. -/
private def refinedPoleRun (G : ℤ) (ratio : Analysis.IntegerInterval)
    (acc : Analysis.IntegerInterval) (i : ℕ) (a : ℤ) :
    ℕ → Analysis.IntegerInterval × ℤ
  | 0 => (acc, a)
  | len + 1 =>
    let tail := refinedPoleRun G ratio acc (i + 1) (refinedEnergyNext i a) len
    ((⟨G * a, G * a⟩ : Analysis.IntegerInterval).add
      (Analysis.roundedProduct G ratio tail.1), tail.2)

/-- When supplied with the actual seed, the local recurrence matches
the cached height Horner block and returns the actual next height. -/
private theorem refined_pole_run_eq (G : ℤ) (ratio acc : Analysis.IntegerInterval) (i len : ℕ)
    (hi : i + len ≤ 289281) :
    refinedPoleRun G ratio acc i (refinedSplineSample i) len =
      (refinedMassBlock G ratio (refinedPoleRow G) i len acc, refinedSplineSample (i + len)) := by
  induction len generalizing i with
  | zero => simp only [refinedPoleRun, refinedMassBlock, List.range'_zero, List.reverse_nil,
      List.foldl_nil, Nat.add_zero]
  | succ len ih =>
    have hb : i + 1 + len ≤ 289281 := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 len] using hi
    have hlt : i < 289281 :=
      (Nat.lt_add_of_pos_right (Nat.succ_pos len)).trans_le hi
    rw [refinedPoleRun, refined_energy_next_eq, ih (i + 1) hb]
    simp only [refinedMassBlock, List.range'_succ, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil, refinedPoleRow, refined_pole_sample_eq hlt,
      Nat.add_assoc, Nat.add_comm 1 len]

/-- A checked local run with a certified seed yields both the cached
Horner result and the seed at the next grid vertex. -/
private theorem refined_pole_run_checked {G : ℤ} {ratio acc out : Analysis.IntegerInterval}
    {i len : ℕ} {a b : ℤ} (hi : i + len ≤ 289281)
    (ha : refinedSplineSample i = a)
    (h : refinedPoleRun G ratio acc i a len = (out, b)) :
    refinedMassBlock G ratio (refinedPoleRow G) i len acc = out ∧
      refinedSplineSample (i + len) = b := by
  rw [← ha, refined_pole_run_eq G ratio acc i len hi] at h
  exact Prod.mk.inj h

/-- Within a single cubic piece, advance the numerator by its three
finite differences and unwind the rounded Horner steps. -/
private def refinedPoleCubicRun (G : ℤ) (ratio acc : Analysis.IntegerInterval) :
    ℕ → ℤ → ℤ → ℤ → ℤ → Analysis.IntegerInterval
  | 0, _, _, _, _ => acc
  | len + 1, p, d, e, f =>
    let h := G * refinedLocalRound p
    let tail := refinedPoleCubicRun G ratio acc len (p + d) (d + e) (e + f) f
    (⟨h, h⟩ : Analysis.IntegerInterval).add (Analysis.roundedProduct G ratio tail)

/-- The finite differences of a cubic generate precisely its rounded
Horner rows, with the same order and rounding as the cached evaluation. -/
private theorem refined_pole_diff_eq (G : ℤ) (ratio acc : Analysis.IntegerInterval)
    (P : ℕ → ℤ)
    (hP : ∀ i, P (i + 4) - 3 * P (i + 3) + 3 * P (i + 2) - P (i + 1) =
      P (i + 3) - 3 * P (i + 2) + 3 * P (i + 1) - P i) (i len : ℕ) :
    refinedPoleCubicRun G ratio acc len (P i) (P (i + 1) - P i)
        (P (i + 2) - 2 * P (i + 1) + P i)
        (P (i + 3) - 3 * P (i + 2) + 3 * P (i + 1) - P i) =
      refinedMassBlock G ratio
        (fun j ↦ ⟨G * refinedLocalRound (P j), G * refinedLocalRound (P j)⟩)
        i len acc := by
  induction len generalizing i with
  | zero =>
    simp only [refinedPoleCubicRun, refinedMassBlock, List.range'_zero, List.reverse_nil,
      List.foldl_nil]
  | succ len ih =>
    have h₀ : P i + (P (i + 1) - P i) = P (i + 1) := by ring
    have h₁ : P (i + 1) - P i + (P (i + 2) - 2 * P (i + 1) + P i) =
        P (i + 2) - P (i + 1) := by ring
    have h₂ : (P (i + 2) - 2 * P (i + 1) + P i) +
        (P (i + 3) - 3 * P (i + 2) + 3 * P (i + 1) - P i) =
        P (i + 3) - 2 * P (i + 2) + P (i + 1) := by ring
    have ht := ih (i + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at ht
    rw [hP i] at ht
    rw [refinedPoleCubicRun, h₀, h₁, h₂, ht]
    simp only [refinedMassBlock, List.range'_succ, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

/-- Start a cubic Horner block using only its four knots and the first
four integer numerators. -/
private def refinedPoleCubicBlock (G : ℤ) (ratio acc : Analysis.IntegerInterval)
    (k i len : ℕ) : Analysis.IntegerInterval :=
  let P := refinedLocalNum k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
    (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0)
  let a := P i
  let b := P (i + 1)
  let c := P (i + 2)
  let d := P (i + 3)
  refinedPoleCubicRun G ratio acc len a (b - a) (c - 2 * b + a) (d - 3 * c + 3 * b - a)

/-- Matching piece indices at the two ends of a positive cubic block
certify every row of the piece-local Horner evaluation. -/
private theorem refined_pole_cubic_eq (G : ℤ) (ratio acc : Analysis.IntegerInterval)
    {k i len : ℕ} (h₀ : 0 < i) (h₁ : i + len - 1 ≤ 66560)
    (hl : refinedCubicPieceIndex i = k) (hr : refinedCubicPieceIndex (i + len - 1) = k) :
    refinedPoleCubicBlock G ratio acc k i len =
      refinedMassBlock G ratio (refinedPoleRow G) i len acc := by
  unfold refinedPoleCubicBlock
  dsimp only
  rw [refined_pole_diff_eq G ratio acc _ (refined_local_num_diff k _ _ _ _)]
  refine refined_mass_block_congr G ratio (fun j hlo hhi ↦ ?_) acc
  have hj : j ≤ i + len - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hhi)
  have hk : refinedCubicPieceIndex j = k := le_antisymm
    ((refined_cubic_index_monotone hj).trans_eq hr)
    (hl.ge.trans (refined_cubic_index_monotone hlo))
  let z := refinedLocalHeight k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
    (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0) j
  have hc : z = refinedSplineSample j := refined_local_height_eq (h₀.trans_le hlo) (hj.trans h₁) hk
  change (⟨G * z, G * z⟩ : Analysis.IntegerInterval) = refinedPoleRow G j
  rw [hc, refinedPoleRow, refined_pole_sample_eq ((hj.trans h₁).trans_lt (by decide))]

end PseudoPrime.PrimeTestBounds.MillerRabin
