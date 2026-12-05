/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSamples
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convolution of positive parts and spline hats -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The quadratic between the two endpoints is continuous on the line. -/
private theorem continuous_between_product (a b : ℝ) :
    Continuous (fun t : ℝ ↦ (t - a) * (b - t)) :=
  (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)

/-- The product of the two opposed positive parts is the corresponding
quadratic on their support interval. At either endpoint one factor vanishes. -/
private theorem positive_part_product_eq (a b : ℝ) :
    (fun t : ℝ ↦ max 0 (t - a) * max 0 (b - t)) =
      (Set.Ioc a b).indicator (fun t ↦ (t - a) * (b - t)) := by
  funext t
  by_cases ht : t ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem ht, max_eq_right (sub_nonneg.mpr ht.1.le),
      max_eq_right (sub_nonneg.mpr ht.2)]
  · rw [Set.indicator_of_notMem ht]
    rcases le_or_gt t a with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), zero_mul]
    · have hb : b < t := lt_of_not_ge (fun hb ↦ ht ⟨h, hb⟩)
      rw [max_eq_left (sub_nonpos.mpr hb.le), mul_zero]

/-- Opposed positive parts have integrable product because their common
support is bounded. -/
theorem integrable_positive_part_product (a b : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ max 0 (t - a) * max 0 (b - t)) := by
  rw [positive_part_product_eq]
  have hc : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t - a) * (b - t)) (Set.Icc a b) :=
    (continuous_between_product a b).integrableOn_Icc
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
    (hc.mono_set Set.Ioc_subset_Icc_self)

/-- Integrate the quadratic supported between its two roots using a
shifted cubic primitive. -/
private theorem integral_between_product (a b : ℝ) :
    (∫ t in a..b, (t - a) * (b - t)) = (b - a) ^ 3 / 6 := by
  have hd (t : ℝ) :
      HasDerivAt (fun v : ℝ ↦ (b - a) * (v - a) ^ 2 / 2 - (v - a) ^ 3 / 3)
        ((t - a) * (b - t)) t := by
    have h : HasDerivAt (fun v : ℝ ↦ v - a) 1 t := (hasDerivAt_id t).sub_const a
    convert ((((h.pow 2).const_mul (b - a)).div_const 2).sub ((h.pow 3).div_const 3)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((continuous_between_product a b).intervalIntegrable a b)]
  ring

/-- The integral of two opposed ramps is one sixth of the cube of the
nonnegative overlap length. This is the truncated-power term for the
convolution of two linear spline hats. -/
theorem integral_positive_part_product (a b : ℝ) :
    (∫ t : ℝ, max 0 (t - a) * max 0 (b - t)) = max 0 (b - a) ^ 3 / 6 := by
  rw [positive_part_product_eq, MeasureTheory.integral_indicator measurableSet_Ioc]
  rcases le_or_gt a b with h | h
  · rw [← intervalIntegral.integral_of_le h, integral_between_product,
      max_eq_right (sub_nonneg.mpr h)]
  · have hI : Set.Ioc a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ ht ↦ (not_le_of_gt h) (ht.1.le.trans ht.2)
    rw [hI, MeasureTheory.setIntegral_empty, max_eq_left (sub_nonpos.mpr h.le)]
    norm_num only

/-- The coefficients of the second difference of the positive part. -/
private def hatDifferenceWeight : Fin 3 → ℝ := ![1, -2, 1]

/-- The three centered shifts in the second difference for the linear hat. -/
private def hatDifferenceShift : Fin 3 → ℝ := ![-1, 0, 1]

/-- A linear hat is the second difference of three translated ramps. -/
private theorem spline_hat_eq_ramps (x : ℝ) :
    splineGridHat x =
      ∑ i : Fin 3, hatDifferenceWeight i * max 0 (x - hatDifferenceShift i) := by
  simp only [splineGridHat, hatDifferenceWeight, hatDifferenceShift, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, sub_neg_eq_add, sub_zero,
    one_mul, add_zero]
  rcases le_or_gt x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left h, max_eq_left (sub_nonpos.mpr (h.trans zero_le_one))]
    rw [sub_neg_eq_add, add_comm 1 x]
    ring
  · rw [abs_of_nonneg h.le, max_eq_right h.le, max_eq_right (by linarith only [h] :
      0 ≤ x + 1)]
    rcases le_or_gt x 1 with h₁ | h₁
    · rw [max_eq_right (sub_nonneg.mpr h₁), max_eq_left (sub_nonpos.mpr h₁)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h₁.le), max_eq_right (sub_nonneg.mpr h₁.le)]
      ring

/-- The weighted integrable term obtained by expanding the two linear hats
into their centered second differences. -/
private def hatRampTerm (a b : ℝ) (i j : Fin 3) (t : ℝ) : ℝ :=
  (hatDifferenceWeight i * hatDifferenceWeight j) *
    (max 0 (t - (a + hatDifferenceShift i)) *
      max 0 ((b - hatDifferenceShift j) - t))

/-- The expanded hat product can be integrated term by term. Each term is
the product of opposed ramps with bounded overlap. -/
private theorem integrable_hat_ramp_term (a b : ℝ) (i j : Fin 3) :
    MeasureTheory.Integrable (hatRampTerm a b i j) :=
  (integrable_positive_part_product _ _).const_mul _

/-- Two translated hats expand into a double sum of weighted ramp products. -/
private theorem spline_hat_product_eq (a b t : ℝ) :
    splineGridHat (t - a) * splineGridHat (b - t) =
      ∑ i : Fin 3, ∑ j : Fin 3, hatRampTerm a b i j t := by
  rw [spline_hat_eq_ramps, spline_hat_eq_ramps, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hatRampTerm, sub_sub]
  rw [add_comm t (hatDifferenceShift j)]
  ring

/-- The centered cubic spline in truncated powers at the five integer knots
from `-2` to `2`. This kernel is the convolution of two unit linear hats. -/
noncomputable def splineGridCubic (x : ℝ) : ℝ :=
  (max 0 (x + 2) ^ 3 - 4 * max 0 (x + 1) ^ 3 + 6 * max 0 x ^ 3 -
    4 * max 0 (x - 1) ^ 3 + max 0 (x - 2) ^ 3) / 6

/-- The centered cubic has support in the interval from `-2` to `2`
and vanishes at both endpoints. -/
theorem spline_grid_cubic_zero {x : ℝ} (h : x ≤ -2 ∨ 2 ≤ x) : splineGridCubic x = 0 := by
  rw [splineGridCubic]
  rcases h with h | h
  · rw [max_eq_left (by linarith only [h] : x + 2 ≤ 0),
      max_eq_left (by linarith only [h] : x + 1 ≤ 0),
      max_eq_left (by linarith only [h] : x ≤ 0),
      max_eq_left (by linarith only [h] : x - 1 ≤ 0),
      max_eq_left (by linarith only [h] : x - 2 ≤ 0)]
    norm_num only
  · rw [max_eq_right (by linarith only [h] : 0 ≤ x + 2),
      max_eq_right (by linarith only [h] : 0 ≤ x + 1),
      max_eq_right (by linarith only [h] : 0 ≤ x),
      max_eq_right (by linarith only [h] : 0 ≤ x - 1),
      max_eq_right (by linarith only [h] : 0 ≤ x - 2)]
    ring

/-- On a unit cell, only the four adjacent cubic translates can
contribute. These are their polynomial values at the cell coordinate
`s ∈ [0, 1]`, in order of increasing translate index. -/
theorem spline_grid_cubic_cell {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (splineGridCubic (s + 1), splineGridCubic s,
      splineGridCubic (s - 1), splineGridCubic (s - 2)) =
      ((1 - s) ^ 3 / 6, (4 - 6 * s ^ 2 + 3 * s ^ 3) / 6,
        (1 + 3 * s + 3 * s ^ 2 - 3 * s ^ 3) / 6, s ^ 3 / 6) := by
  have hp {x : ℝ} (hx : 0 ≤ x) : max 0 (s + x) = s + x := max_eq_right (add_nonneg h₀ hx)
  have hn {x : ℝ} (hx : 1 ≤ x) : max 0 (s - x) = 0 :=
    max_eq_left (sub_nonpos.mpr (h₁.trans hx))
  have e₁ : splineGridCubic (s + 1) = (1 - s) ^ 3 / 6 := by
    rw [splineGridCubic, add_assoc, add_assoc, add_sub_cancel_right,
      show s + 1 - 2 = s - 1 by ring, hp (by norm_num only), hp (by norm_num only),
      hp (by norm_num only), max_eq_right h₀, hn le_rfl]
    ring
  have e₂ : splineGridCubic s = (4 - 6 * s ^ 2 + 3 * s ^ 3) / 6 := by
    rw [splineGridCubic, hp (by norm_num only), hp (by norm_num only), max_eq_right h₀,
      hn le_rfl, hn (by norm_num only)]
    ring
  have e₃ : splineGridCubic (s - 1) = (1 + 3 * s + 3 * s ^ 2 - 3 * s ^ 3) / 6 := by
    rw [splineGridCubic, show s - 1 + 2 = s + 1 by ring, sub_add_cancel,
      sub_sub, sub_sub, hp (by norm_num only), max_eq_right h₀, hn le_rfl,
      hn (by norm_num only), hn (by norm_num only)]
    ring
  have e₄ : splineGridCubic (s - 2) = s ^ 3 / 6 := by
    rw [splineGridCubic, sub_add_cancel, show s - 2 + 1 = s - 1 by ring,
      sub_sub, sub_sub, max_eq_right h₀, hn le_rfl, hn (by norm_num only),
      hn (by norm_num only), hn (by norm_num only)]
    ring
  rw [e₁, e₂, e₃, e₄]

/-- Products of translated unit hats are integrable, as finite sums of
integrable ramp products. -/
theorem integrable_spline_grid_hat_mul (a b : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ splineGridHat (t - a) * splineGridHat (b - t)) := by
  simp only [spline_hat_product_eq]
  exact MeasureTheory.integrable_finsetSum _ (fun i _ ↦
    MeasureTheory.integrable_finsetSum _ (fun j _ ↦ integrable_hat_ramp_term a b i j))

/-- The integral of two unit hats centered at `a` and `b` is the
centered cubic spline evaluated at their signed separation. -/
theorem integral_spline_grid_hat_mul (a b : ℝ) :
    (∫ t : ℝ, splineGridHat (t - a) * splineGridHat (b - t)) =
      splineGridCubic (b - a) := by
  simp only [spline_hat_product_eq]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦
    MeasureTheory.integrable_finsetSum _ (fun j _ ↦ integrable_hat_ramp_term a b i j))]
  have h (i : Fin 3) : (∫ t : ℝ, ∑ j : Fin 3, hatRampTerm a b i j t) =
      ∑ j : Fin 3, ∫ t : ℝ, hatRampTerm a b i j t :=
    MeasureTheory.integral_finsetSum _ (fun j _ ↦ integrable_hat_ramp_term a b i j)
  simp only [h]
  simp only [hatRampTerm, MeasureTheory.integral_const_mul, integral_positive_part_product]
  simp only [splineGridCubic, hatDifferenceWeight, hatDifferenceShift, Fin.sum_univ_succ,
    Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, sub_neg_eq_add, sub_zero, add_zero]
  ring_nf

/-- Products of two hats on a grid of nonzero scale remain integrable under
the linear change to unit grid coordinates. -/
theorem integrable_scaled_hat_mul {q : ℝ} (hq : q ≠ 0) (a b : ℝ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ splineGridHat (q * t - a) * splineGridHat (b - q * t)) :=
  (MeasureTheory.integrable_comp_mul_left_iff _ hq).mpr (integrable_spline_grid_hat_mul a b)

/-- For a positive inverse grid spacing `q`, the hat convolution is the
unit cubic divided by `q`, the Jacobian of the change of variables. -/
theorem integral_scaled_hat_mul {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    (∫ t : ℝ, splineGridHat (q * t - a) * splineGridHat (b - q * t)) =
      splineGridCubic (b - a) / q := by
  rw [MeasureTheory.Measure.integral_comp_mul_left
    (fun x ↦ splineGridHat (x - a) * splineGridHat (b - x)) q]
  rw [integral_spline_grid_hat_mul, abs_of_pos (inv_pos.mpr hq), smul_eq_mul, div_eq_mul_inv,
    mul_comm]

end PseudoPrime.PrimeTestBounds.MillerRabin
