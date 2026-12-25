/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCellMellin

/-! # The two exact Mellin moments of the difference kernel -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A constant factor commutes with the weighted sum over the cells.
This extracts the Gamma factor and the Mellin normalization. -/
private theorem bin_factor (c : ℝ) (f : ℕ → ℕ → ℝ) :
    binMean (fun i j ↦ c * f i j) = c * binMean f := by
  unfold binMean
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum, mul_left_comm c]

/-- Averaging the normalized weights gives the normalized complement
of the difference kernel by linearity and unit mass. -/
private theorem bin_weight (p u : ℝ) :
    binMean (fun i j ↦ pairCell i j (cosineWeight p u)) = p * kernelComplement p u := by
  simp only [cell_weight_eq, bin_factor, sub_eq_add_neg, bin_mean_add, bin_mean_const]
  simp only [binMean, mul_neg, Finset.sum_neg_distrib, neg_div, kernelComplement, sub_eq_add_neg,
    differenceKernel, differenceAverage, pairCell]

/-- Absolute integrability on each cell allows the positive-ray integral
to pass through the two finite sums, leaving the same cell weights. -/
private theorem bin_integral (f : ℕ → ℕ → ℝ → ℝ)
    (hf : ∀ i j, MeasureTheory.IntegrableOn (f i j) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), binMean (fun i j ↦ f i j u)) =
      binMean (fun i j ↦ ∫ u in Set.Ioi (0 : ℝ), f i j u) := by
  have hi (i j : ℕ) := MeasureTheory.Integrable.const_mul (hf i j) ((binMass i : ℝ) * binMass j)
  unfold binMean
  rw [MeasureTheory.integral_div,
    MeasureTheory.integral_finsetSum _
      (fun i _ ↦ MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi i j))]
  simp only [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hi _ j),
    MeasureTheory.integral_const_mul]

/-- The scalar cosine identity averaged over the 48 bins gives the
positive-strip Mellin formula for the kernel complement. -/
theorem kernel_mellin {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * (∫ u in Set.Ioi (0 : ℝ), kernelComplement p u) =
      Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * differenceAverage (fun x ↦ |x| ^ p) := by
  rw [← MeasureTheory.integral_const_mul]
  simp only [← bin_weight]
  rw [bin_integral (fun i j u ↦ pairCell i j (cosineWeight p u)) (fun i j ↦ (cell_mellin hp i j).1)]
  simp only [(cell_mellin hp _ _).2, bin_factor]
  rfl

/-- The constant and logarithmic kernel integrals equal the shift and
half the second moment. Comparing the two Mellin expansions removes
the moment hypothesis from the spectral estimate. -/
theorem exact_kernel_moments : KernelMoments := by
  exact kernel_moments_of_complement fun _ hp ↦ kernel_mellin hp

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
