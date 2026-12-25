/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalTripleFactor

/-! # Common costs before frequency summation -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Both axes of the rectangle are nonnegative at positive scale.
Thus one may compare the two phase powers before taking any sums. -/
private theorem block_axis_nonneg {z : ℕ} (hz : 1 ≤ z) {Z : ℝ} (hp : 0 < Z) (d : ℕ) (a : ℝ)
    (i : ℕ) : 0 ≤ blockAxis z d Z a i := by
  exact
    mul_nonneg (weight_scale_nonneg hz d i) (Real.rpow_nonneg (div_pos hp (pow_pos two_pos i)).le _)

/-- For a fixed pair of dyadic indices the same central cost works
at every allowed phase height. This comparison must precede taking
the minimum of the three bounds, where the indices still matter. -/
theorem gcd_block_central {z l : ℕ} {Z A B : ℝ} (hz : 1 ≤ z) (hl : 0 < l) (hp : 0 < Z) (ha : 0 < A)
    (hb : B ∈ Set.Icc (0.99 * A) (1.01 * A)) (d i k : ℕ) :
    gcdBlockCost z d i k l (Z / 2 ^ i) (Z / 2 ^ k) B ≤
      1.01 * gcdBlockCost z d i k l (Z / 2 ^ i) (Z / 2 ^ k) A := by
  have ht := (mul_pos (by norm_num only : (0 : ℝ) < 0.99) ha).trans_le hb.1
  obtain ⟨h₁, h₂⟩ := block_height_powers ha hb
  have he (c a b u : ℝ) (hc : 0 ≤ c) :
    0 ≤ c * (l : ℝ) ^ u * (blockAxis z d Z a i * blockAxis z (d * l) Z b k) :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (block_axis_nonneg hz hp _ _ _) (block_axis_nonneg hz hp _ _ _))
  rw [gcd_block_split hp ht hl, gcd_block_split hp ha hl, mul_add (1.01 : ℝ)]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_left h₁
        (he (2.1 * 3.61) (1 / 2) (2 / 3) (-(5 / 3)) (by norm_num only))]
  · linarith only [mul_le_mul_of_nonneg_left h₂
        (he (2.1 * 6.8) 1 (4 / 3) (-(7 / 3)) (by norm_num only))]

/-- The cost of a single block before the sum over gcd values.
The scale is z/(gr) and the common amplitude is x/(gr²). -/
@[expose]
noncomputable def centralGcdCost (z : ℕ) (x : ℝ) (g r l i k : ℕ) : ℝ :=
  let Z := (z : ℝ) / (g * (r : ℝ))
  1.01 * gcdBlockCost z (g * r) i k l (Z / 2 ^ i) (Z / 2 ^ k) (x / (g * (r : ℝ) ^ 2))

/-- The sum over any finite dyadic rectangle at fixed g,r,l is
bounded by its two separated arithmetic terms, including the 1.01
factor already charged at each individual block. -/
theorem central_rectangle_le {z g r l : ℕ} {x : ℝ} (hz : 1 ≤ z) (hx : 0 < x) (hg : 0 < g)
    (hr : 0 < r) (hl : 0 < l) (I K : ℕ) :
    (∑ i ∈ Finset.range I, ∑ k ∈ Finset.range K, centralGcdCost z x g r l i k) ≤
      centralBlockCost z x g r l := by
  have hp : 0 < (z : ℝ) / (g * (r : ℝ)) :=
    div_pos (Nat.cast_pos.mpr hz) (mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hr))
  have ha : 0 < x / (g * (r : ℝ) ^ 2) :=
    div_pos hx (mul_pos (Nat.cast_pos.mpr hg) (sq_pos_of_pos (Nat.cast_pos.mpr hr)))
  simp only [centralGcdCost, ← Finset.mul_sum]
  apply
    (mul_le_mul_of_nonneg_left (block_rectangle_le (z := z) hl hp ha (g * r) I K)
        (by norm_num only : (0 : ℝ) ≤ 1.01)).trans
  rw [block_pair_split hg hr hx.le, centralBlockCost]
  exact le_of_eq (by ring)

/-- The common cost is nonnegative for all positive block indices,
so the finite sums may include empty blocks as well. -/
theorem central_gcd_nonneg {z g r l : ℕ} {x : ℝ} (hz : 1 ≤ z) (hx : 0 < x) (hg : 0 < g) (hr : 0 < r)
    (hl : 0 < l) (i k : ℕ) : 0 ≤ centralGcdCost z x g r l i k := by
  have hp : 0 < (z : ℝ) / (g * (r : ℝ)) :=
    div_pos (Nat.cast_pos.mpr hz) (mul_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hr))
  have ha : 0 < x / (g * (r : ℝ) ^ 2) :=
    div_pos hx (mul_pos (Nat.cast_pos.mpr hg) (sq_pos_of_pos (Nat.cast_pos.mpr hr)))
  simp only [centralGcdCost, gcd_block_split hp ha hl]
  have he (c a b u v : ℝ) (hc : 0 ≤ c) :
    0 ≤
      c * (x / (g * (r : ℝ) ^ 2)) ^ v * (l : ℝ) ^ u *
        (blockAxis z (g * r) (z / (g * (r : ℝ))) a i *
          blockAxis z (g * r * l) (z / (g * (r : ℝ))) b k) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hc (Real.rpow_pos_of_pos ha _).le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (block_axis_nonneg hz hp _ _ _) (block_axis_nonneg hz hp _ _ _))
  exact
    mul_nonneg (by norm_num only)
      (add_nonneg (he _ _ _ _ _ (by norm_num only)) (he _ _ _ _ _ (by norm_num only)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
