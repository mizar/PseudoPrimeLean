/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCellIntegral

/-! # Continuous histogram averages and their exact one-sided costs -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Average a real function of the sum of two independent histogram
draws minus the fixed translation. Each bin has uniform conditional law. -/
@[expose]
noncomputable def densityAverage (f : ℝ → ℝ) : ℝ :=
  binMean (fun i j ↦ cellAverage f (i + j))

/-- The weights sum to 100000 also in the real normalization. -/
theorem bin_mass_real : ∑ i ∈ Finset.range 48, (binMass i : ℝ) = 100000 := by
  rw [← Nat.cast_sum, bin_mass_sum, Nat.cast_ofNat]

/-- Exchanging the two iid draws leaves any bin mean unchanged.
Swap the two finite sums and commute the factors in their weights. -/
theorem bin_mean_swap (f : ℕ → ℕ → ℝ) : binMean (fun i j ↦ f j i) = binMean f := by
  rw [binMean, binMean, Finset.sum_comm]
  simp only [mul_comm (↑(binMass _) : ℝ) (↑(binMass _) : ℝ)]

/-- Constants in the numerator can be divided out after averaging.
This allows the integer corner denominators to be restored only once. -/
theorem bin_mean_div (f : ℕ → ℕ → ℝ) (a : ℝ) : binMean (fun i j ↦ f i j / a) = binMean f / a := by
  simp only [binMean, ← mul_div_assoc, ← Finset.sum_div]
  ring

/-- The bin mean distributes over sums of arbitrary real statistics. -/
theorem bin_mean_add (f g : ℕ → ℕ → ℝ) :
    binMean (fun i j ↦ f i j + g i j) = binMean f + binMean g := by
  simp only [binMean, mul_add, Finset.sum_add_distrib, add_div]

/-- Averaging a statistic of the first index alone integrates out the
other variable, leaving a single normalized finite sum. -/
theorem bin_mean_first (f : ℕ → ℝ) :
    binMean (fun i _ ↦ f i) = (∑ i ∈ Finset.range 48, (binMass i : ℝ) * f i) / 100000 := by
  simp only [binMean, ← Finset.sum_mul, ← Finset.mul_sum, bin_mass_real]
  simp only [mul_right_comm _ (100000 : ℝ), ← Finset.sum_mul]
  ring

/-- A constant has the same bin mean because the total mass is one. -/
theorem bin_mean_const (a : ℝ) : binMean (fun _ _ ↦ a) = a := by
  rw [bin_mean_first, ← Finset.sum_mul, bin_mass_real]
  ring

/-- For a constant function, integrating twice over the unit interval
and summing all bin weights gives the original constant. -/
theorem density_average_const (a : ℝ) : densityAverage (fun _ ↦ a) = a := by
  simp only [densityAverage, cellAverage, intervalIntegral.integral_const, sub_zero, one_smul,
    bin_mean_const]

/-- The negative-side probability is the bin average of the exact
square differences. The strict event is used also on the cutting line. -/
theorem density_average_area : densityAverage negSide = densityProb := by
  simp only [densityAverage, cell_area, bin_mean_div, densityProb]

/-- The negative part of the displacement averages to the certified
finite cubic expression for the sieve cost. -/
theorem density_average_neg : densityAverage (fun r ↦ max (-r) 0) = densityNeg := by
  simp only [densityAverage, cell_negative, bin_mean_div, densityNeg]

/-- The mean of the translated sum is the sum of the two bin midpoints
minus the translation. The two marginal sums agree by symmetry. -/
theorem density_average_id : densityAverage (fun r ↦ r) = densityMean := by
  let f := fun (i : ℕ) (_ : ℕ) ↦ 2 * (i : ℝ) + 1
  have he (i j : ℕ) : cellAverage (fun r ↦ r) (i + j) = (f i j + f j i) / 96 + (-0.624783) := by
    rw [cell_identity, Nat.cast_add]
    dsimp only [f]
    ring
  simp only [densityAverage, he, bin_mean_add, bin_mean_const, bin_mean_div]
  rw [bin_mean_swap f, densityMean]
  dsimp only [f]
  rw [bin_mean_first]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
