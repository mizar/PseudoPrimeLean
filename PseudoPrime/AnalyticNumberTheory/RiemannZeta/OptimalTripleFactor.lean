/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBlockRectangle

/-! # Separated powers of the three sieve variables -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The arithmetic factor for the three sieve variables g,r,l.
The squarefree envelopes enforce disjoint prime support whenever
the term is nonzero. Exponents are positive in the applications. -/
@[expose]
noncomputable def tripleFactor (a b c : ℝ) (g r l : ℕ) : ℝ :=
  sieveBeta (g * r) * sieveBeta (g * r * l) * (g : ℝ) ^ (-a) * (r : ℝ) ^ (-b) * (l : ℝ) ^ (-c)

/-- Each triple factor is nonnegative, so summation ranges can be
extended without changing the validity of an upper bound. -/
theorem triple_factor_nonneg (a b c : ℝ) (g r l : ℕ) : 0 ≤ tripleFactor a b c g r l := by
  unfold tripleFactor
  exact
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (sieve_beta_nonneg _) (sieve_beta_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Substitution of Z=z/(gr) and A=y/(gr²) adds exponents a+b
on g and a+2b on r. This identity also allows negative b. -/
private theorem triple_power_split {z y g r : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hg : 0 < g) (hr : 0 < r)
    (a b : ℝ) :
    (z / (g * r)) ^ a * (y / (g * r ^ 2)) ^ b =
      z ^ a * y ^ b * g ^ (-(a + b)) * r ^ (-(a + 2 * b)) := by
  rw [Real.div_rpow hz (mul_pos hg hr).le, Real.div_rpow hy (mul_pos hg (sq_pos_of_pos hr)).le,
    Real.mul_rpow hg.le hr.le, Real.mul_rpow hg.le (sq_nonneg r), Real.rpow_neg hg.le,
    Real.rpow_neg hr.le, Real.rpow_add hg, Real.rpow_add hr, ← Real.rpow_natCast_mul hr.le,
    Nat.cast_ofNat]
  ring

/-- At the original phase height y, the dyadic rectangle factors
into the two arithmetic weights of (E8). The scalar powers of the
cutoff and the height can now be bounded independently. -/
theorem block_pair_split {g r : ℕ} {y : ℝ} (hg : 0 < g) (hr : 0 < r) (hy : 0 ≤ y) (z l : ℕ) :
    blockPairCost z (g * r) l ((z : ℝ) / (g * (r : ℝ))) (y / (g * (r : ℝ) ^ 2)) =
      (2.1 * 3.61 * 12.6 * 7.8 * (z : ℝ) ^ (7 / 6 : ℝ) * y ^ (1 / 6 : ℝ) *
            tripleFactor (4 / 3) (3 / 2) (5 / 3) g r l +
          2.1 * 6.8 * 4.4 * 3.1 * (z : ℝ) ^ (7 / 3 : ℝ) * y ^ (-(1 / 6 : ℝ)) *
            tripleFactor (13 / 6) 2 (7 / 3) g r l) /
        windowSelberg z ^ 2 := by
  have h := triple_power_split (Nat.cast_nonneg z) hy (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hr)
  have h₁ := h (7 / 6) (1 / 6)
  have h₂ := h (7 / 3) (-(1 / 6))
  rw [show (7 / 6 + 1 / 6 : ℝ) = 4 / 3 by norm_num only,
    show (7 / 6 + 2 * (1 / 6) : ℝ) = 3 / 2 by norm_num only] at h₁
  rw [show (7 / 3 + -(1 / 6) : ℝ) = 13 / 6 by norm_num only,
    show (7 / 3 + 2 * -(1 / 6) : ℝ) = 2 by norm_num only] at h₂
  unfold blockPairCost tripleFactor
  rw [mul_assoc (2.1 * 3.61 * 12.6 * 7.8), mul_assoc (2.1 * 6.8 * 4.4 * 3.1), h₁, h₂]
  ring

/-- A comparison after taking sixth roots. The fixed 1.01 factor
works in both directions if the heights differ by at most one percent. -/
private theorem height_sixth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 1.01 ^ 6 * y) :
    x ^ (1 / 6 : ℝ) ≤ 1.01 * y ^ (1 / 6 : ℝ) := by
  have he (a : ℝ) (ha : 0 < a) : (a ^ (1 / 6 : ℝ)) ^ 6 = a := by
    rw [← Real.rpow_mul_natCast ha.le, Nat.cast_ofNat, show (1 / 6 : ℝ) * 6 = 1 by norm_num only,
      Real.rpow_one]
  apply
    (pow_le_pow_iff_left₀ (Real.rpow_pos_of_pos hx _).le
        (mul_pos (by norm_num only) (Real.rpow_pos_of_pos hy _)).le (by decide : (6 : ℕ) ≠ 0)).mp
  rw [he x hx, mul_pow, he y hy]
  exact h

/-- Put the two powers of the phase height under a common
central bound. Inverting the second comparison switches x and y. -/
theorem block_height_powers {x y : ℝ} (hx : 0 < x) (hy : y ∈ Set.Icc (0.99 * x) (1.01 * x)) :
    y ^ (1 / 6 : ℝ) ≤ 1.01 * x ^ (1 / 6 : ℝ) ∧ y ^ (-(1 / 6 : ℝ)) ≤ 1.01 * x ^ (-(1 / 6 : ℝ)) := by
  have hp := (mul_pos (by norm_num only : (0 : ℝ) < 0.99) hx).trans_le hy.1
  refine ⟨height_sixth hp hx (by linarith only [hy.2, hx]), ?_⟩
  rw [Real.rpow_neg hp.le, Real.rpow_neg hx.le, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hx _), one_mul]
  exact height_sixth hx hp (by linarith only [hy.1, hx])

/-- An upper bound for all common phase heights near x. Using the
same cost at both endpoints and under the smoothing integrals is
essential for taking the minimum of the three frequency estimates. -/
@[expose]
noncomputable def centralBlockCost (z : ℕ) (x : ℝ) (g r l : ℕ) : ℝ :=
  (2.1 * 3.61 * 12.6 * 7.8 * (z : ℝ) ^ (7 / 6 : ℝ) * (1.01 * x ^ (1 / 6 : ℝ)) *
        tripleFactor (4 / 3) (3 / 2) (5 / 3) g r l +
      2.1 * 6.8 * 4.4 * 3.1 * (z : ℝ) ^ (7 / 3 : ℝ) * (1.01 * x ^ (-(1 / 6 : ℝ))) *
        tripleFactor (13 / 6) 2 (7 / 3) g r l) /
    windowSelberg z ^ 2

/-- Compare a fixed-height rectangle with the common central
cost, using positivity of every arithmetic coefficient. -/
theorem block_pair_central {g r : ℕ} {x y : ℝ} (hg : 0 < g) (hr : 0 < r) (hx : 0 < x)
    (hy : y ∈ Set.Icc (0.99 * x) (1.01 * x)) (z l : ℕ) :
    blockPairCost z (g * r) l ((z : ℝ) / (g * (r : ℝ))) (y / (g * (r : ℝ) ^ 2)) ≤
      centralBlockCost z x g r l := by
  have hp := (mul_pos (by norm_num only : (0 : ℝ) < 0.99) hx).trans_le hy.1
  obtain ⟨h₁, h₂⟩ := block_height_powers hx hy
  rw [block_pair_split hg hr hp.le, centralBlockCost]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact
    add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁
          (mul_nonneg (by norm_num only) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (triple_factor_nonneg _ _ _ _ _ _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂
          (mul_nonneg (by norm_num only) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (triple_factor_nonneg _ _ _ _ _ _))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
