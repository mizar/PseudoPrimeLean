/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSelbergSeed

/-! # Geometric sums of the Selberg normalizers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Bound a truncated arithmetic-geometric sum after clearing the
positive denominator (1-q)². Peeling off the first term raises the
initial value by 1.5, leaving the same induction hypothesis. -/
private theorem selberg_geom_aux {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i ∈ Finset.range N, q ^ i * (a + 1.5 * (i : ℝ))) * (1 - q) ^ 2 ≤ a * (1 - q) + 1.5 * q := by
  induction N generalizing a with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_mul]
    exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr hu.le)) (mul_nonneg (by norm_num only) hq)
  | succ N
    ih =>
    have h := mul_le_mul_of_nonneg_left (ih (add_nonneg ha (by norm_num only : (0 : ℝ) ≤ 1.5))) hq
    have he (i : ℕ) :
      q ^ (i + 1) * (a + 1.5 * (↑(i + 1) : ℝ)) = q * (q ^ i * (a + 1.5 + 1.5 * (i : ℝ))) := by
      rw [Nat.cast_succ, pow_succ]
      ring
    rw [Finset.sum_range_succ', pow_zero, Nat.cast_zero, mul_zero, add_zero, one_mul]
    simp only [he, ← Finset.mul_sum]
    linarith only [h]

/-- The weight in (E5) includes the normalizer through the index
2^(i+1)-1. The finite prefix is used in both block directions. -/
@[expose]
noncomputable def selbergSeries (q : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, q ^ i * windowSelberg (2 ^ (i + 1) - 1)

/-- A closed upper bound with six explicitly rounded terms and
a geometric tail starting at the seventh seed. -/
@[expose]
noncomputable def selbergSeriesCap (q : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 6, q ^ i * ((selbergSeed i : ℝ) / 10000)) +
    q ^ 6 * ((6.175 * (1 - q) + 1.5 * q) / (1 - q) ^ 2)

/-- Dominate every finite series at a smaller nonnegative ratio
by the closed cap at q. Extend to 6+N terms to avoid a short-prefix
case split, and then apply the arithmetic-geometric bound. -/
theorem selberg_series_le {r q : ℝ} (hr : 0 ≤ r) (he : r ≤ q) (hq : q < 1) (N : ℕ) :
    selbergSeries r N ≤ selbergSeriesCap q := by
  have hp := hr.trans he
  have hj (i : ℕ) : 0 ≤ windowSelberg (2 ^ (i + 1) - 1) := by
    apply (window_selberg_pos _).le
    apply Nat.le_sub_of_add_le
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  apply le_trans (b := selbergSeries q (6 + N))
  · unfold selbergSeries
    apply le_trans (b := selbergSeries q N)
    · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr he i) (hj i)
    · exact
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left N 6)) fun i _ _ ↦
          mul_nonneg (pow_nonneg hp i) (hj i)
  rw [selbergSeries, Finset.sum_range_add, selbergSeriesCap]
  apply add_le_add
  · exact
      Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left
          (selberg_seed_le ((Finset.mem_range.mp hi).trans (by decide : 6 < 7))) (pow_nonneg hp i)
  · have ht := selberg_geom_aux hp hq N (by norm_num only : (0 : ℝ) ≤ 6.175)
    rw [← le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hq))] at ht
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (pow_nonneg hp 6))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pow_add, mul_assoc]
    exact
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (selberg_seed_tail i) (pow_nonneg hp i))
        (pow_nonneg hp 6)

/-- At exponent 1/2, the ratio is at most 0.708 by squaring.
The resulting cap is below 12.6 for every prefix. -/
theorem selberg_series_half (N : ℕ) : selbergSeries ((2 : ℝ) ^ (-(1 / 2 : ℝ))) N ≤ 12.6 := by
  have hp := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (-(1 / 2 : ℝ))
  have he : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.708 := by
    apply (pow_le_pow_iff_left₀ hp.le (by norm_num only) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast zero_le_two, Nat.cast_ofNat,
      show -(1 / 2 : ℝ) * 2 = -1 by norm_num only, Real.rpow_neg_one]
    norm_num only
  apply (selberg_series_le hp.le he (by norm_num only) N).trans
  norm_num only [selbergSeriesCap, Finset.sum_range_succ, Finset.sum_range_zero, selbergSeed,
    Nat.cast_ofNat]

/-- At exponent 2/3, the ratio is at most 0.63 by cubing.
The resulting cap is below 7.8 for every prefix. -/
theorem selberg_series_two_thirds (N : ℕ) : selbergSeries ((2 : ℝ) ^ (-(2 / 3 : ℝ))) N ≤ 7.8 := by
  have hp := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (-(2 / 3 : ℝ))
  have he : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 0.63 := by
    apply (pow_le_pow_iff_left₀ hp.le (by norm_num only) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast zero_le_two, Nat.cast_ofNat,
      show -(2 / 3 : ℝ) * 3 = -2 by norm_num only, Real.rpow_neg zero_le_two, ←
      Nat.cast_ofNat (n := 2), Real.rpow_natCast]
    norm_num only
  apply (selberg_series_le hp.le he (by norm_num only) N).trans
  norm_num only [selbergSeriesCap, Finset.sum_range_succ, Finset.sum_range_zero, selbergSeed,
    Nat.cast_ofNat]

/-- At exponent 4/3, the ratio is at most 0.397 by cubing.
The resulting cap is below 3.1 for every prefix. -/
theorem selberg_series_four_thirds (N : ℕ) : selbergSeries ((2 : ℝ) ^ (-(4 / 3 : ℝ))) N ≤ 3.1 := by
  have hp := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (-(4 / 3 : ℝ))
  have he : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 0.397 := by
    apply (pow_le_pow_iff_left₀ hp.le (by norm_num only) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast zero_le_two, Nat.cast_ofNat,
      show -(4 / 3 : ℝ) * 3 = -4 by norm_num only, Real.rpow_neg zero_le_two, ←
      Nat.cast_ofNat (n := 4), Real.rpow_natCast]
    norm_num only
  apply (selberg_series_le hp.le he (by norm_num only) N).trans
  norm_num only [selbergSeriesCap, Finset.sum_range_succ, Finset.sum_range_zero, selbergSeed,
    Nat.cast_ofNat]

/-- At exponent one the exact geometric ratio gives a cap below
4.4 without rounding the ratio. -/
theorem selberg_series_one (N : ℕ) : selbergSeries ((2 : ℝ) ^ (-(1 : ℝ))) N ≤ 4.4 := by
  rw [Real.rpow_neg_one]
  apply (selberg_series_le (inv_nonneg.mpr zero_le_two) le_rfl (by norm_num only) N).trans
  norm_num only [selbergSeriesCap, Finset.sum_range_succ, Finset.sum_range_zero, selbergSeed,
    Nat.cast_ofNat]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
