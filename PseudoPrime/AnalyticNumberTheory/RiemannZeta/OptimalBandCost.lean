/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSieveBands
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A telescoping estimate for the three frequency bounds -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The normalized frequency cost is the least of the joint endpoint
bound s, the separate endpoint bound one, and the cubic tail (R/s)².
Here s doubles with every band and R is fixed throughout the sum. -/
@[expose]
noncomputable def bandCost (R s : ℝ) : ℝ :=
  min s (min 1 ((R / s) ^ 2))

/-- The cumulative comparison uses a capped linear term, a clipped
logarithm, and a geometric tail. Its increment from s to 2s pays for
one frequency band without taking integer logarithms of thresholds. -/
private noncomputable def bandPrimitive (R s : ℝ) : ℝ :=
  min s 2 + max 0 (min (Real.log s / Real.log 2) (Real.log R / Real.log 2 + 1)) +
    4 / 3 * (1 - min 1 ((R / s) ^ 2))

/-- Every term in the cumulative comparison increases when the
frequency doubles. The tail ratio is exactly one fourth. -/
private theorem band_step {R s : ℝ} (hr : 1 ≤ R) (hs : 0 < s) :
    bandCost R s ≤ bandPrimitive R (2 * s) - bandPrimitive R s := by
  have hl := Real.log_pos one_lt_two
  have hu : Real.log (2 * s) / Real.log 2 = Real.log s / Real.log 2 + 1 := by
    rw [Real.log_mul two_ne_zero hs.ne', add_div, div_self hl.ne', add_comm]
  have ht : (R / (2 * s)) ^ 2 = (R / s) ^ 2 / 4 := by
    rw [mul_comm, div_mul_eq_div_div, div_pow]
    norm_num only
  let x := Real.log s / Real.log 2
  let y := Real.log R / Real.log 2 + 1
  let z := (R / s) ^ 2
  have hm : min s 2 ≤ min (2 * s) 2 := min_le_min_right _ (by linarith only [hs])
  have hn : max 0 (min x y) ≤ max 0 (min (x + 1) y) :=
    max_le_max_left _ (min_le_min_right _ (le_add_of_nonneg_right zero_le_one))
  have hz : min 1 (z / 4) ≤ min 1 z :=
    min_le_min_left _
      (by
        unfold z; linarith only [sq_nonneg (R / s)])
  unfold bandPrimitive
  rw [hu, ht]
  change
    min s (min 1 z) ≤
      min (2 * s) 2 + max 0 (min (x + 1) y) + 4 / 3 * (1 - min 1 (z / 4)) -
        (min s 2 + max 0 (min x y) + 4 / 3 * (1 - min 1 z))
  rcases le_total s 1 with h | h
  · rw [min_eq_left (by linarith only [h] : 2 * s ≤ 2), min_eq_left (by linarith only [h] : s ≤ 2)]
    linarith only [hn, hz, min_le_left s (min 1 z)]
  rcases le_total s R with h' | h'
  · have hx : 0 ≤ x := div_nonneg (Real.log_nonneg h) hl.le
    have hxy : x + 1 ≤ y :=
      add_le_add (div_le_div_of_nonneg_right (Real.log_le_log hs h') hl.le) le_rfl
    rw [min_eq_left hxy, min_eq_left (by linarith only [hxy] : x ≤ y), max_eq_right hx,
      max_eq_right (add_nonneg hx zero_le_one)]
    linarith only [hm, hz, (min_le_right s (min 1 z)).trans (min_le_left _ _)]
  · have hq : z ≤ 1 := by
      have ht' :=
        pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hr) hs.le) ((div_le_one hs).mpr h') 2
      simpa only [one_pow] using ht'
    rw [min_eq_right (by linarith only [hq] : z / 4 ≤ 1), min_eq_right hq]
    linarith only [hm, hn, min_le_right s z]

/-- The cumulative bound starts nonnegative and never exceeds
13/3 + log R / log 2. This includes the two transition bands. -/
private theorem band_primitive_range {R s : ℝ} (hr : 1 ≤ R) (hs : 0 < s) :
    bandPrimitive R s ∈ Set.Icc 0 (13 / 3 + Real.log R / Real.log 2) := by
  let x := Real.log s / Real.log 2
  let y := Real.log R / Real.log 2 + 1
  have hy : 0 ≤ y :=
    add_nonneg (div_nonneg (Real.log_nonneg hr) (Real.log_pos one_lt_two).le) zero_le_one
  have hm : max 0 (min x y) ≤ y := max_le hy (min_le_right _ _)
  unfold bandPrimitive
  constructor
  · exact
      add_nonneg (add_nonneg (le_min hs.le zero_le_two) (le_max_left _ _))
        (mul_nonneg (by norm_num only) (sub_nonneg.mpr (min_le_left _ _)))
  · have ht := le_min zero_le_one (sq_nonneg (R / s))
    unfold x y at hm
    linarith only [ht, hm, min_le_right s 2]

/-- The sum of the normalized costs over any finite dyadic prefix
is independent of the starting frequency. Telescope the comparison
function along the geometric sequence. -/
theorem band_cost_sum {R s : ℝ} (hr : 1 ≤ R) (hs : 0 < s) (N : ℕ) :
    (∑ i ∈ Finset.range N, bandCost R (2 ^ i * s)) ≤ 13 / 3 + Real.log R / Real.log 2 := by
  let F := fun i : ℕ ↦ bandPrimitive R (2 ^ i * s)
  have hp (i : ℕ) : 0 < 2 ^ i * s := mul_pos (pow_pos two_pos _) hs
  apply le_trans (b := ∑ i ∈ Finset.range N, (F (i + 1) - F i))
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    unfold F
    rw [pow_succ', mul_assoc]
    exact band_step hr (hp i)
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (band_primitive_range hr (hp 0)).1).trans (band_primitive_range hr (hp N)).2

/-- A rational lower bound for log L on the high range follows
from exp(28) ≤ 280^5 and monotonicity. -/
private theorem band_log_lower {L : ℝ} (hl : 280 ≤ L) : 5.6 ≤ Real.log L := by
  have h :=
    pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.719) 28
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
  have he : 28 ≤ Real.log ((280 : ℝ) ^ 5) := by
    rw [Real.le_log_iff_exp_le (by norm_num only)]
    linarith only [h]
  rw [Real.log_pow, Nat.cast_ofNat] at he
  linarith only [he, Real.log_le_log (by norm_num only) hl]

/-- The ratio 4H/B is at most 1350 L. Raising to the fourth power
bounds the extra logarithm by 7.25 using exp(29). -/
private theorem band_log_ratio {R L : ℝ} (hr : 1 ≤ R) (hl : 280 ≤ L) (hu : R ≤ 1350 * L) :
    Real.log R ≤ 7.25 + Real.log L := by
  have h :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.718)
      (by linarith only [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ Real.exp 1) 29
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
  have he : Real.log ((1350 : ℝ) ^ 4) ≤ 29 := by
    rw [Real.log_le_iff_le_exp (by norm_num only)]
    linarith only [h]
  rw [Real.log_pow, Nat.cast_ofNat] at he
  have hm := Real.log_le_log (zero_lt_one.trans_le hr) hu
  rw [Real.log_mul (by norm_num only) (by linarith only [hl] : L ≠ 0)] at hm
  linarith only [he, hm]

/-- The actual three-way cost includes the factor 4/π for paired
frequencies and endpoints. The uniform bound holds for each fixed
modulus block before summing any of its coefficient estimates. -/
theorem high_band_cost {R L s : ℝ} (hl : 280 ≤ L) (hr : 1 ≤ R) (hu : R ≤ 1350 * L) (hs : 0 < s)
    (N : ℕ) : (∑ i ∈ Finset.range N, 4 / Real.pi * bandCost R (2 ^ i * s)) ≤ 5.25 * Real.log L := by
  have ht := band_log_lower hl
  have hp : 0 ≤ Real.log L := by linarith only [ht]
  have hq : 0.693 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he := div_le_div_of_nonneg_left (Real.log_nonneg hr) (by norm_num only) hq
  rw [le_div_iff₀ (by norm_num only : (0 : ℝ) < 0.693)] at he
  rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  linarith only [band_cost_sum hr hs N, he, band_log_ratio hr hl hu, ht,
    mul_le_mul_of_nonneg_left Real.pi_gt_d2.le hp]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
