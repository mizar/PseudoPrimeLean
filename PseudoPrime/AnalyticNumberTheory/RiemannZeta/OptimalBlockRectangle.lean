/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBlockPowers

/-! # Uniform sums over both dyadic block indices -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A finite Selberg series has nonnegative terms. This allows
multiplication of the upper bounds for the two block axes. -/
theorem selberg_series_nonneg (a : ℝ) (N : ℕ) : 0 ≤ selbergSeries ((2 : ℝ) ^ (-a)) N := by
  refine
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg (Real.rpow_pos_of_pos two_pos _).le _) (window_selberg_pos ?_).le
  apply Nat.le_sub_of_add_le
  rw [pow_succ]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

/-- Sum a separated term over both indices. The two common scale
powers combine, while each finite prefix obeys its own (E5) bound. -/
private theorem block_axis_pair {z : ℕ} {Z : ℝ} (hp : 0 < Z) (d l I K : ℕ) {a b P Q C : ℝ}
    (hc : 0 ≤ C) (ha : selbergSeries ((2 : ℝ) ^ (-a)) I ≤ P)
    (hb : selbergSeries ((2 : ℝ) ^ (-b)) K ≤ Q) :
    (∑ i ∈ Finset.range I,
        ∑ k ∈ Finset.range K, C * (blockAxis z d Z a i * blockAxis z (d * l) Z b k)) ≤
      C * (sieveBeta d * sieveBeta (d * l) / windowSelberg z ^ 2 * Z ^ (a + b)) * (P * Q) := by
  have he := mul_le_mul ha hb (selberg_series_nonneg b K) ((selberg_series_nonneg a I).trans ha)
  have ht :=
    mul_nonneg hc
      (mul_nonneg
        (div_nonneg (mul_nonneg (sieve_beta_nonneg d) (sieve_beta_nonneg (d * l)))
          (sq_nonneg (windowSelberg z)))
        (Real.rpow_pos_of_pos hp (a + b)).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left he ht)
  simp only [← Finset.mul_sum, ← Finset.sum_mul, block_axis_sum hp, Real.rpow_add hp]
  exact le_of_eq (by ring)

/-- The dyadic cost for all pairs of indices at fixed d and l,
with amplitude A and common size Z. The two powers of Z will be
split over the sieve variables when summing over common divisors. -/
@[expose]
noncomputable def blockPairCost (z d l : ℕ) (Z A : ℝ) : ℝ :=
  sieveBeta d * sieveBeta (d * l) / windowSelberg z ^ 2 *
    (2.1 * 3.61 * 12.6 * 7.8 * Z ^ (7 / 6 : ℝ) * A ^ (1 / 6 : ℝ) * (l : ℝ) ^ (-(5 / 3 : ℝ)) +
      2.1 * 6.8 * 4.4 * 3.1 * Z ^ (7 / 3 : ℝ) * A ^ (-(1 / 6 : ℝ)) * (l : ℝ) ^ (-(7 / 3 : ℝ)))

/-- The complete finite rectangle is uniformly bounded by (E5)
for any two prefix lengths. No residual dependence on the frequency
cap or the dyadic cutoffs remains. -/
theorem block_rectangle_le {z l : ℕ} {Z A : ℝ} (hl : 0 < l) (hp : 0 < Z) (ha : 0 < A) (d I K : ℕ) :
    (∑ i ∈ Finset.range I, ∑ k ∈ Finset.range K, gcdBlockCost z d i k l (Z / 2 ^ i) (Z / 2 ^ k) A) ≤
      blockPairCost z d l Z A := by
  have he : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hc (c a b : ℝ) (h : 0 ≤ c) : 0 ≤ c * A ^ a * (l : ℝ) ^ b :=
    mul_nonneg (mul_nonneg h (Real.rpow_pos_of_pos ha _).le) (Real.rpow_pos_of_pos he _).le
  simp only [gcd_block_split hp ha hl, Finset.sum_add_distrib]
  apply
    (add_le_add
        (block_axis_pair (z := z) hp d l I K (hc _ _ _ (by norm_num only)) (selberg_series_half I)
          (selberg_series_two_thirds K))
        (block_axis_pair (z := z) hp d l I K (hc _ _ _ (by norm_num only)) (selberg_series_one I)
          (selberg_series_four_thirds K))).trans
  rw [show (1 / 2 + 2 / 3 : ℝ) = 7 / 6 by norm_num only,
    show (1 + 4 / 3 : ℝ) = 7 / 3 by norm_num only, blockPairCost]
  exact le_of_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
