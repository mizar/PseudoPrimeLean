/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalAverages

/-! # Rational moments of the 48-bin averaging density -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Integer mass of the ith histogram bin, zero off the range 0 to 47.
Dividing by 100000 gives the probability of selecting the bin. -/
@[expose]
def binMass (i : ℕ) : ℕ :=
  #[798, 1294, 1629, 1910, 2149, 2358, 2541, 2702, 2843, 2964, 3067, 3152, 3221, 3272, 3307, 3325,
          3328, 3315, 3287, 3243, 3185, 3113, 3026, 2927, 2814, 2688, 2551, 2402, 2242, 2072, 1900,
          1765, 1650, 1544, 1447, 1355, 1268, 1184, 1102, 1021, 941, 861, 779, 695, 606, 509, 400,
          248][i]?.getD
    0

/-- The exact total mass fixes the denominator of all one-bin averages. -/
theorem bin_mass_sum : ∑ i ∈ Finset.range 48, binMass i = 100000 := by
  decide +kernel

/-- Average of a real statistic over two independently chosen bins.
Both indices run from zero to 47 and the total weight is 10^10. -/
@[expose]
noncomputable def binMean (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, (binMass i : ℝ) * binMass j * f i j) / 10 ^ 10

/-- The displacement in millionths of one bin at the lower corner
of a cell with index sum s. Negative displacements are clipped to zero. -/
@[expose]
def cornerGap (s : ℕ) : ℕ :=
  48 * 624783 - s * 1000000

/-- The second difference of positive-part powers in bin coordinates.
Power two gives the negative-side probability and power three gives the
negative first moment, after dividing by the corresponding factorial. -/
@[expose]
def cornerDiff (k s : ℕ) : ℤ :=
  (cornerGap s : ℤ) ^ k - 2 * (cornerGap (s + 1) : ℤ) ^ k + (cornerGap (s + 2) : ℤ) ^ k

/-- Exact integer numerator for the averaged second difference.
Only k = 2 and k = 3 are needed for the two one-sided costs. -/
@[expose]
def cornerTotal (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 48, ∑ j ∈ Finset.range 48, (binMass i : ℤ) * binMass j * cornerDiff k (i + j)

/-- The bin midpoints determine the mean of the sum of two draws. -/
private theorem center_sum : ∑ i ∈ Finset.range 48, binMass i * (2 * i + 1) = 3974986 := by
  decide +kernel

/-- The integer square sum is the numerator for the negative-side probability. -/
private theorem corner_square : cornerTotal 2 = 5714049615039432667904 := by
  decide +kernel

/-- The integer cube sum is the numerator for the first negative moment. -/
private theorem corner_cube : cornerTotal 3 = 143173221405782601833811111936 := by
  decide +kernel

/-- The mean displacement of two independent uniform-within-bin draws.
Each bin midpoint contributes twice its coordinate before translation. -/
@[expose]
noncomputable def densityMean : ℝ :=
  (∑ i ∈ Finset.range 48, (binMass i : ℝ) * (2 * i + 1)) / (48 * 100000) - 0.624783

/-- Negative-side area from the four corners of each unit cell.
The square difference is twice the area, in units of 10^(-12). -/
@[expose]
noncomputable def densityProb : ℝ :=
  binMean (fun i j ↦ (cornerDiff 2 (i + j) : ℝ)) / (2 * 10 ^ 12)

/-- Negative first moment from cubic corner differences. In addition
to 3! and the millionth scale, divide by 48 to restore the bin width. -/
@[expose]
noncomputable def densityNeg : ℝ :=
  binMean (fun i j ↦ (cornerDiff 3 (i + j) : ℝ)) / (6 * 48 * 10 ^ 18)

/-- Casting the integer sum recovers the real bin average exactly. -/
private theorem corner_mean (k : ℕ) :
    binMean (fun i j ↦ (cornerDiff k (i + j) : ℝ)) = (cornerTotal k : ℝ) / 10 ^ 10 := by
  simp only [binMean, cornerTotal, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- The exact midpoint sum places the mean below the rounded coefficient. -/
theorem density_mean_le : densityMean ≤ 0.20333909 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) center_sum
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  rw [densityMean, h]
  norm_num only

/-- The area on the negative side satisfies the probability budget. -/
theorem density_prob_le : densityProb ≤ 0.28571 := by
  rw [densityProb, corner_mean, corner_square]
  norm_num only [Int.cast_ofNat]

/-- The first negative moment satisfies the budget for the sieve charge. -/
theorem density_neg_le : densityNeg ≤ 0.04971293 := by
  rw [densityNeg, corner_mean, corner_cube]
  norm_num only [Int.cast_ofNat]

/-- For the fixed histogram only the two logarithmic statistics still
need bounds. The three rational estimates supply all other moments. -/
theorem density_moments {c v : ℝ} (hl : 1 ≤ c) (hu : c ≤ 1.17105421) (hv : v ≤ 0.407) :
    MomentBounds c v densityMean densityNeg densityProb := by
  exact ⟨hl, hu, hv, density_mean_le, density_neg_le, density_prob_le⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
