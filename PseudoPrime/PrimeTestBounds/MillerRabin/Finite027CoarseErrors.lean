/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027MeanScan
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrApprox

/-! # Certified approximation errors for the block-mean staircase -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem mean_index {j i : ℕ} (hi : i < 8) : (8 * j + i) / 8 = j := by
  rw [Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hi, Nat.add_zero]

/-- At every fine-grid boundary, the cumulative deviation from the block means is
bounded in raw height units. Complete blocks cancel, leaving one certified prefix. -/
public theorem finite027_coarse_prefix_bound :
    ∀ m ≤ 36160,
      |∑ i ∈ Finset.range m, ((finite027StairSample i : ℝ) - finite027HeightMean (i / 8))| ≤
        6 * 10 ^ 12 := by
  intro m hm
  rcases eq_or_lt_of_le hm with rfl | hm
  · rw [show (36160 : ℕ) = 8 * 4520 by decide, finite027_mean_error_zero, abs_zero]
    norm_num only
  let j := m / 8
  let r := m % 8
  have hj : j < 4520 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr hm
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  rw [← Nat.div_add_mod m 8, Finset.sum_range_add, finite027_mean_error_zero, zero_add]
  have hsum :
    (∑ i ∈ Finset.range r,
        ((finite027StairSample (8 * j + i) : ℝ) - finite027HeightMean ((8 * j + i) / 8))) =
      ∑ i ∈ Finset.range r, ((finite027StairSample (8 * j + i) : ℝ) - finite027HeightMean j) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mean_index ((Finset.mem_range.mp hi).trans hr)]
  change
    |∑ i ∈ Finset.range r,
          ((finite027StairSample (8 * j + i) : ℝ) - finite027HeightMean ((8 * j + i) / 8))| ≤
      _
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := finite027_mean_prefix_ticks hj hr
  have htR :
    ((↑((8 * (∑ i ∈ Finset.range r, finite027StairSample (8 * j + i)) -
              (r : ℤ) * ∑ i ∈ Finset.range 8, finite027StairSample (8 * j + i)).natAbs)) :
        ℝ) ≤
      48000000000000 := by
    exact_mod_cast ht
  simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_sum] at htR
  unfold finite027HeightMean
  rw [show
      (∑ i ∈ Finset.range r, (finite027StairSample (8 * j + i) : ℝ)) -
          (r : ℝ) * ((∑ i ∈ Finset.range 8, (finite027StairSample (8 * j + i) : ℝ)) / 8) =
        (8 * (∑ i ∈ Finset.range r, (finite027StairSample (8 * j + i) : ℝ)) -
            r * ∑ i ∈ Finset.range 8, (finite027StairSample (8 * j + i) : ℝ)) /
          8
      by ring,
    abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 8)]
  exact (div_le_iff₀ (by norm_num only : (0 : ℝ) < 8)).mpr (htR.trans_eq (by norm_num only))

private theorem mean_cell_square (j : ℕ) :
    (∑ i ∈ Finset.range 8, ((finite027StairSample (8 * j + i) : ℝ) - finite027HeightMean j) ^ 2) =
      ((declaredMeanCell j).squareError : ℝ) / 64 := by
  unfold declaredMeanCell meanCell finite027HeightMean
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  conv_rhs => rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The sum of squared deviations from the block means over the fine grid is
bounded by converting the integer certificate from scale 64. -/
public theorem finite027_coarse_square_bound :
    ∑ i ∈ Finset.range 36160, ((finite027StairSample i : ℝ) - finite027HeightMean (i / 8)) ^ 2 ≤
      4 * 10 ^ 27 := by
  have hg :=
    mean_groups_sum (fun i ↦ ((finite027StairSample i : ℝ) - finite027HeightMean (i / 8)) ^ 2) 0 8
      4520
  simp only [Nat.zero_add] at hg
  rw [hg]
  have h :
    (∑ j ∈ Finset.range 4520,
        ∑ i ∈ Finset.range 8,
          ((finite027StairSample (8 * j + i) : ℝ) - finite027HeightMean ((8 * j + i) / 8)) ^ 2) =
      ∑ j ∈ Finset.range 4520, ((declaredMeanCell j).squareError : ℝ) / 64 := by
    apply Finset.sum_congr rfl
    intro j _
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (mean_cell_square j)
    rw [mean_index (Finset.mem_range.mp hi)]
  rw [h, ← Finset.sum_div, ← Nat.cast_sum, mean_square_total]
  norm_num only [Nat.cast_ofNat]

private theorem mean_pad (i : ℕ) :
    gridPadRight 36160 (fun k ↦ finite027HeightMean (k / 8)) i =
      gridPadRight 4520 finite027HeightMean (i / 8) := by
  unfold gridPadRight
  have h : i / 8 < 4520 ↔ i < 36160 := Nat.div_lt_iff_lt_mul (by decide : 0 < 8)
  exact if_congr h.symm rfl rfl

private theorem mean_block_steps (g : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range 8, |g ((8 * j + i + 1) / 8) - g ((8 * j + i) / 8)|) =
      |g (j + 1) - g j| := by
  rw [Finset.sum_range_succ (n := 7)]
  have hz : (∑ i ∈ Finset.range 7, |g ((8 * j + i + 1) / 8) - g ((8 * j + i) / 8)|) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h := Nat.succ_lt_succ (Finset.mem_range.mp hi)
    rw [Nat.add_assoc, mean_index h, mean_index ((Nat.lt_succ_self i).trans h), sub_self, abs_zero]
  rw [hz, zero_add, mean_index (by decide : 7 < 8), Nat.add_assoc]
  change |g ((8 * j + 8) / 8) - g j| = _
  rw [Nat.mul_add_div (by decide : 0 < 8)]

private theorem mean_variation_refine :
    gridVariation 36160 (fun i ↦ finite027HeightMean (i / 8)) =
      gridVariation 4520 finite027HeightMean := by
  unfold gridVariation
  simp only [mean_pad]
  let g := gridPadRight 4520 finite027HeightMean
  have hg := mean_groups_sum (fun i ↦ |g ((i + 1) / 8) - g (i / 8)|) 0 8 4520
  simp only [Nat.zero_add, mean_block_steps] at hg
  exact congrArg (fun t : ℝ ↦ |g 0| + t) hg

private theorem mean_tick_zero : (meanVariationTick 0 : ℝ) / 8 = |finite027HeightMean 0| := by
  simp only [meanVariationTick, meanLeftTotal, ite_true, sub_zero, Nat.cast_natAbs, Int.cast_abs,
    declaredMeanCell, meanCell, Int.cast_sum, finite027HeightMean, abs_div,
    abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 8)]

private theorem mean_tick_succ (j : ℕ) :
    (meanVariationTick (j + 1) : ℝ) / 8 =
      |finite027HeightMean (j + 1) - finite027HeightMean j| := by
  simp only [meanVariationTick, mean_left_succ, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub,
    declaredMeanCell, meanCell, Int.cast_sum, finite027HeightMean, ← sub_div, abs_div,
    abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 8)]

private theorem mean_last_abs : |finite027HeightMean 4519| = (46208750296 : ℝ) / 8 := by
  have h := congrArg (fun x : ℤ ↦ (x : ℝ) / 8) mean_total_last
  simp only [declaredMeanCell, meanCell, Int.cast_sum, Int.cast_ofNat] at h
  change |(∑ i ∈ Finset.range 8, (finite027StairSample (8 * 4519 + i) : ℝ)) / 8| = _
  rw [h, abs_of_nonneg (by norm_num only)]

private theorem mean_tick_sum (n : ℕ) :
    gridVariation (n + 1) finite027HeightMean =
      ((∑ j ∈ Finset.range (n + 1), meanVariationTick j : ℕ) : ℝ) / 8 +
        |finite027HeightMean n| := by
  let g := gridPadRight (n + 1) finite027HeightMean
  have hsteps :
    (∑ j ∈ Finset.range n, |g (j + 1) - g j|) =
      ∑ j ∈ Finset.range n, |finite027HeightMean (j + 1) - finite027HeightMean j| := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    change
      |gridPadRight (n + 1) finite027HeightMean (j + 1) -
            gridPadRight (n + 1) finite027HeightMean j| =
        _
    rw [gridPadRight, gridPadRight, ite_eq_left (Nat.succ_lt_succ h),
      ite_eq_left (h.trans (Nat.lt_succ_self _))]
  change
    |g 0| + (∑ j ∈ Finset.range (n + 1), |g (j + 1) - g j|) =
      ((∑ j ∈ Finset.range (n + 1), meanVariationTick j : ℕ) : ℝ) / 8 + |finite027HeightMean n|
  rw [Finset.sum_range_succ (f := fun j ↦ |g (j + 1) - g j|) n, hsteps,
    Finset.sum_range_succ' (f := meanVariationTick) n, Nat.cast_add, add_div, Nat.cast_sum,
    Finset.sum_div]
  dsimp only [g]
  simp only [mean_tick_zero, mean_tick_succ, gridPadRight, ite_eq_left (Nat.succ_pos n),
    ite_eq_right (lt_irrefl (n + 1)), ite_eq_left (Nat.lt_succ_self n), zero_sub, abs_neg]
  ac_rfl

/-- The total variation of the repeated block means includes both endpoint jumps.
The certified integer differences give the bound after dividing by eight. -/
public theorem finite027_coarse_variation_bound :
    gridVariation 36160 (fun i ↦ finite027HeightMean (i / 8)) ≤ 2.1 * 10 ^ 15 := by
  rw [mean_variation_refine, show (4520 : ℕ) = 4519 + 1 by rfl, mean_tick_sum, mean_last_abs,
    mean_variation_total]
  norm_num only [Nat.cast_ofNat]

end PseudoPrime.PrimeTestBounds.MillerRabin
