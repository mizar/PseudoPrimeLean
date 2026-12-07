/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSamples
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Overlap integrals of half-open staircase cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- One half-open cell of width `h` and height `c` starting at `a`. -/
@[expose] noncomputable def splineBox (h a c : ℝ) (v : ℝ) : ℝ :=
  (Set.Ico a (a + h)).indicator (fun _ ↦ c) v

/-- The product of a cell and a reflected cell is constant on their intersection. -/
private theorem box_product (h a b c d u : ℝ) :
    (fun v ↦ splineBox h a c v * splineBox h b d (u - v)) =
      (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)).indicator (fun _ ↦ c * d) := by
  funext v
  have he : u - v ∈ Set.Ico b (b + h) ↔ v ∈ Set.Ioc (u - b - h) (u - b) := by
    rw [Set.mem_Ico, Set.mem_Ioc]
    exact
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith only [h₂], by linarith only [h₁]⟩, fun ⟨h₁, h₂⟩ ↦
        ⟨by linarith only [h₂], by linarith only [h₁]⟩⟩
  simp only [splineBox, Set.indicator_apply, Set.mem_inter_iff, he]
  by_cases ha : v ∈ Set.Ico a (a + h) <;> by_cases hb : v ∈ Set.Ioc (u - b - h) (u - b) <;>
    simp only [ha, hb, true_and, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul]

/-- The product of two cells, one reflected, is integrable because the
intersection is measurable and is contained in a bounded interval. -/
theorem integrable_box_product (h a b c d u : ℝ) :
    MeasureTheory.Integrable (fun v ↦ splineBox h a c v * splineBox h b d (u - v)) := by
  rw [box_product]
  apply MeasureTheory.integrable_indicator_iff (measurableSet_Ico.inter measurableSet_Ioc) |>.2
  have hfinite : MeasureTheory.volume (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)) < ⊤ :=
    (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt
      (by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top)
  exact MeasureTheory.integrableOn_const hfinite.ne

/-- Removing the endpoints of the overlap interval does not affect its volume.
The resulting real measure is the nonnegative length of the intersection. -/
private theorem overlap_real_volume (h a b u : ℝ) :
    MeasureTheory.volume.real (Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b)) =
      max 0 (min (a + h) (u - b) - max a (u - b - h)) := by
  have he :
    Set.Ico a (a + h) ∩ Set.Ioc (u - b - h) (u - b) =ᵐ[MeasureTheory.volume]
      Set.Icc a (a + h) ∩ Set.Icc (u - b - h) (u - b) :=
    Filter.EventuallyEqSet.inter MeasureTheory.Ico_ae_eq_Icc MeasureTheory.Ioc_ae_eq_Icc
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_congr he, Set.Icc_inter_Icc,
    Real.volume_Icc, ENNReal.toReal_ofReal']
  exact max_comm _ _

/-- The integral of the overlap is the product of the heights times the
cell width and a unit triangular hat centered at the sum of the cell centers. -/
theorem integral_box_product {h : ℝ} (hh : 0 < h) (a b c d u : ℝ) :
    (∫ v : ℝ, splineBox h a c v * splineBox h b d (u - v)) =
      c * d * h * splineGridHat ((u - a - b) / h - 1) := by
  rw [box_product,
    MeasureTheory.integral_indicator_const _ (measurableSet_Ico.inter measurableSet_Ioc),
    smul_eq_mul, overlap_real_volume]
  have hlen :
    max 0 (min (a + h) (u - b) - max a (u - b - h)) = h * splineGridHat ((u - a - b) / h - 1) := by
    rw [splineGridHat]
    rcases le_total (u - b) (a + h) with he | he
    · have ha : u - b - h ≤ a := by linarith only [he]
      have hz : (u - a - b) / h - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hh, one_mul]
        linarith only [he]
      rw [min_eq_right he, max_eq_left ha, abs_of_nonpos hz, mul_max_of_nonneg _ _ hh.le, mul_zero]
      congr 1
      rw [mul_sub, mul_one, mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']
      ring
    · have ha : a ≤ u - b - h := by linarith only [he]
      have hz : 0 ≤ (u - a - b) / h - 1 := by
        rw [sub_nonneg, le_div_iff₀ hh, one_mul]
        linarith only [he]
      rw [min_eq_left he, max_eq_right ha, abs_of_nonneg hz, mul_max_of_nonneg _ _ hh.le, mul_zero]
      congr 1
      rw [mul_sub, mul_one, mul_sub, mul_one, mul_div_cancel₀ _ hh.ne']
      ring
  rw [hlen]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
