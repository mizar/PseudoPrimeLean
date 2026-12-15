/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
import PseudoPrime.Analysis.AffineFourier
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm

/-! # Fourier bounds from the refined spline grid -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The total absolute change of the integer spline heights along the grid. -/
def refinedSplineVariation : ℤ :=
  ∑ i ∈ Finset.range 289280, |refinedSplineSample (i + 1) - refinedSplineSample i|

/-- The frequency-weighted Fourier magnitude is bounded by the grid variation
divided by the height scale. The spline vanishes at both outer knots. -/
theorem refined_fourier_le_variation (t : ℝ) :
    |t| * ‖splineAngularFourier refinedSplineLinear t‖ ≤
      (refinedSplineVariation : ℝ) / 10 ^ 15 := by
  let a (i : ℕ) : ℝ := (i : ℝ) / 10240 - 13 / 4
  let D (i : ℕ) : ℝ := (↑(refinedSplineSample (i + 1) - refinedSplineSample i : ℤ) : ℝ)
  let d (i : ℕ) : ℝ := D i * 10240 / 10 ^ 15
  let c (i : ℕ) : ℝ := (refinedSplineSample i : ℝ) / 10 ^ 15 - d i * a i
  let z : ℂ := (-(t : ℂ)) * Complex.I
  have h0 : a 0 = -13 / 4 := by norm_num only [a, Nat.cast_zero, zero_div, zero_sub, neg_div]
  have hN : a 289280 = 25 := by norm_num only [a, Nat.cast_ofNat]
  have ha : Monotone a := fun i j hij ↦
    sub_le_sub_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num only)) _
  have hcell (i : ℕ) (hi : i < 289280) (x : ℝ) (hx : x ∈ Set.Icc (a i) (a (i + 1))) :
    refinedSplineLinear x = c i + d i * x := by
    let u := (x - a i) * 10240
    have hu0 : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hx.1) (by norm_num only)
    have hu1 : u ≤ 1 := by
      have h := hx.2
      simp only [a, Nat.cast_add, Nat.cast_one] at h
      dsimp only [u, a]
      linarith only [h]
    have h := refined_spline_linear_cell hi hu0 hu1
    rw [show ((i : ℝ) + u) / 10240 - 13 / 4 = x by
        dsimp only [u, a]; ring] at h
    rw [h]
    simp only [c, d, D, u, Int.cast_sub]
    ring
  have hz : z.re = 0 := by
    simp only [z, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, neg_zero, zero_mul, sub_self]
  have h :=
    Analysis.affine_fourier_partition (f := fun x ↦ (refinedSplineLinear x : ℂ))
      (Complex.continuous_ofReal.comp continuous_refined_spline_linear) a (fun i ↦ (c i : ℂ))
      (fun i ↦ (d i : ℂ)) ha
      (fun i hi x hx ↦ by simp only [hcell i hi x hx, Complex.ofReal_add, Complex.ofReal_mul])
      (by rw [h0, refined_spline_linear_zero (Or.inl le_rfl), Complex.ofReal_zero])
      (by rw [hN, refined_spline_linear_zero (Or.inr le_rfl), Complex.ofReal_zero]) hz
  have hzNorm : ‖z‖ = |t| := by
    simp only [z, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hI :
    (∫ x in a 0..a 289280, (refinedSplineLinear x : ℂ) * Complex.exp (z * (x : ℂ))) =
      splineAngularFourier refinedSplineLinear t := by
    rw [h0, hN, intervalIntegral.integral_of_le (by norm_num only), spline_angular_integral]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hx : x ∈ Set.Ioc (-13 / 4 : ℝ) 25
    · rw [Set.indicator_of_mem hx]
      rw [show z * (x : ℂ) = ((-(x * t) : ℝ) : ℂ) * Complex.I by
          simp only [z, Complex.ofReal_neg, Complex.ofReal_mul]; ring,
        mul_comm]
    · have hx' : x ≤ -13 / 4 ∨ 25 ≤ x := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        exact hx.imp_right le_of_lt
      rw [Set.indicator_of_notMem hx, refined_spline_linear_zero hx', Complex.ofReal_zero, mul_zero]
  rw [hzNorm, hI] at h
  apply h.trans_eq
  rw [refinedSplineVariation, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.norm_real, Real.norm_eq_abs, Int.cast_abs]
  simp only [a, d, Nat.cast_add, Nat.cast_one, abs_div, abs_mul,
    show |(10240 : ℝ)| = 10240 by norm_num only, show |(10 : ℝ) ^ 15| = 10 ^ 15 by norm_num only]
  change _ = |D i| / 10 ^ 15
  ring

/-- The sum of the absolute integer heights at both ends of each grid cell. -/
def refinedSplineAbsHeights : ℤ :=
  ∑ i ∈ Finset.range 289280, (|refinedSplineSample i| + |refinedSplineSample (i + 1)|)

/-- Integrating the affine interpolant of the absolute endpoint values bounds
the integral of the absolute interpolant. -/
private theorem integral_abs_affine_unit (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, |(1 - t) * a + t * b|) ≤ (|a| + |b|) / 2 := by
  let g (t : ℝ) := (1 - t) * |a| + t * |b|
  have hf : Continuous (fun t : ℝ ↦ |(1 - t) * a + t * b|) := by fun_prop
  have hg : Continuous g := by
    unfold g; fun_prop
  have h :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
      (fun t ht ↦ by
        dsimp only [g]
        exact
          (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]))
  have hInt : (∫ t in (0 : ℝ)..1, g t) = (|a| + |b|) / 2 := by
    let G (t : ℝ) := |a| * t + (|b| - |a|) * t ^ 2 / 2
    have hd (t : ℝ) : HasDerivAt G (g t) t := by
      have H :=
        ((hasDerivAt_id t).const_mul |a|).add
          ((((hasDerivAt_id t).pow 2).const_mul (|b| - |a|)).div_const 2)
      convert H using 1
      · rfl
      · simp only [g, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hg.intervalIntegrable 0 1)]
    dsimp only [G]
    ring
  exact h.trans_eq hInt

/-- The integral of the absolute spline on a cell is at most the trapezoid
area formed by the absolute knot heights. -/
private theorem refined_spline_cell_abs_le {i : ℕ} (hi : i < 289280) :
    (∫ u in refinedKnot i..refinedKnot (i + 1), |refinedSplineLinear u|) ≤
      (|(refinedSplineSample i : ℝ)| + |(refinedSplineSample (i + 1) : ℝ)|) /
        (2 * 10240 * 10 ^ 15) := by
  let f (u : ℝ) := |refinedSplineLinear u|
  let a : ℝ := refinedSplineSample i
  let b : ℝ := refinedSplineSample (i + 1)
  have h :=
    intervalIntegral.integral_comp_div_add (a := 0) (b := 1) f (by norm_num only : (10240 : ℝ) ≠ 0)
      (refinedKnot i)
  rw [zero_div, zero_add,
    show (1 : ℝ) / 10240 + refinedKnot i = refinedKnot (i + 1) by
      simp only [refinedKnot, Nat.cast_add, Nat.cast_one]; ring,
    smul_eq_mul] at h
  have hc :
    (∫ t in (0 : ℝ)..1, f (t / 10240 + refinedKnot i)) =
      (∫ t in (0 : ℝ)..1, |(1 - t) * a + t * b|) / 10 ^ 15 := by
    rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change |refinedSplineLinear (t / 10240 + refinedKnot i)| = _
    rw [show t / 10240 + refinedKnot i = ((i : ℝ) + t) / 10240 - 13 / 4 by
        unfold refinedKnot; ring,
      refined_spline_linear_cell hi ht.1.le ht.2.le]
    rw [abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 10 ^ 15), div_eq_mul_inv]
  rw [hc] at h
  change (∫ u in refinedKnot i..refinedKnot (i + 1), f u) ≤ (|a| + |b|) / (2 * 10240 * 10 ^ 15)
  linarith only [h, integral_abs_affine_unit a b]

/-- The absolute Fourier magnitude is bounded by the normalized sum of
absolute heights of the spline cells. -/
theorem refined_fourier_le_abs_heights (t : ℝ) :
    ‖splineAngularFourier refinedSplineLinear t‖ ≤
      (refinedSplineAbsHeights : ℝ) / (2 * 10240 * 10 ^ 15) := by
  have hf :=
    Real.norm_fourier_le_integral_norm (fun x ↦ (refinedSplineLinear x : ℂ)) (t / (2 * Real.pi))
  unfold splineAngularFourier
  simp only [Complex.norm_real, Real.norm_eq_abs] at hf
  apply hf.trans
  let I := Set.Ioc (-13 / 4 : ℝ) 25
  have he : I.indicator (fun u ↦ |refinedSplineLinear u|) = fun u ↦ |refinedSplineLinear u| := by
    funext u
    by_cases hu : u ∈ I
    · rw [Set.indicator_of_mem hu]
    · have hu' : u ≤ -13 / 4 ∨ 25 ≤ u := by
        simp only [I, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
        exact hu.imp_right le_of_lt
      rw [Set.indicator_of_notMem hu, refined_spline_linear_zero hu', abs_zero]
  rw [← he, MeasureTheory.integral_indicator measurableSet_Ioc]
  change (∫ u in Set.Ioc (-13 / 4 : ℝ) 25, |refinedSplineLinear u|) ≤ _
  rw [← intervalIntegral.integral_of_le (by norm_num only : (-13 / 4 : ℝ) ≤ 25)]
  have h :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := refinedKnot)
      (n := 289280)
      (fun i _ ↦
        continuous_refined_spline_linear.abs.intervalIntegrable (refinedKnot i)
          (refinedKnot (i + 1)))
  rw [show refinedKnot 0 = -13 / 4 by norm_num only [refinedKnot, Nat.cast_zero],
    show refinedKnot 289280 = 25 by norm_num only [refinedKnot, Nat.cast_ofNat]] at h
  rw [← h, refinedSplineAbsHeights, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  simpa only [Int.cast_add, Int.cast_abs] using refined_spline_cell_abs_le (Finset.mem_range.mp hi)

/-- The frequency transform of the refined correlation is a real nonnegative square. -/
theorem refined_correlation_frequency (t : ℝ) :
    splineAngularFourier refinedSplineCorrelation t =
      (‖splineAngularFourier refinedSplineLinear t‖ ^ 2 : ℝ) := by
  exact
    spline_angular_correlation
      (continuous_refined_spline_linear.integrable_of_hasCompactSupport refined_spline_compact) t

/-- Bounds for the transform and its frequency-weighted magnitude yield the
inverse-square decay constant needed by the correlation zero estimate. -/
theorem refined_correlation_decay_of_bounds
    (hL : ∀ t : ℝ, ‖splineAngularFourier refinedSplineLinear t‖ ≤ 3.39)
    (hV : ∀ t : ℝ, |t| * ‖splineAngularFourier refinedSplineLinear t‖ ≤ 2.04) :
    ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2) := by
  intro t
  let q := ‖splineAngularFourier refinedSplineLinear t‖
  have hq : 0 ≤ q := norm_nonneg _
  have hL2 := pow_le_pow_left₀ hq (hL t) 2
  have hV2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) hq) (hV t) 2
  change q ^ 2 ≤ (3.39 : ℝ) ^ 2 at hL2
  change (|t| * q) ^ 2 ≤ (2.04 : ℝ) ^ 2 at hV2
  rw [mul_pow, sq_abs] at hV2
  rw [refined_correlation_frequency, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  change q ^ 2 ≤ _
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg t))).mpr
  nlinarith only [hL2, hV2]

end PseudoPrime.PrimeTestBounds.MillerRabin
