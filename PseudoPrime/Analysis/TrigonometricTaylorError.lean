/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fourth-order cosine expansion with a uniform remainder -/

public section

namespace PseudoPrime.Analysis

/-- The degree-four Taylor polynomial of cosine about the center `a`,
written in terms of the signed displacement `d`. -/
@[expose]
noncomputable def cosTaylorFour (a d : ℝ) : ℝ :=
  Real.cos a * (1 - d ^ 2 / 2 + d ^ 4 / 24) - Real.sin a * (d - d ^ 3 / 6)

private theorem cos_taylor_eval {a b : ℝ} (hab : a ≠ b) :
    taylorWithinEval Real.cos 4 (Set.uIcc a b) a b = cosTaylorFour a (b - a) := by
  have hWithin (k : ℕ) :
    iteratedDerivWithin k Real.cos (Set.uIcc a b) a = iteratedDeriv k Real.cos a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab) Real.contDiff_cos.contDiffAt
      Set.left_mem_uIcc
  have h₁ : iteratedDeriv 1 Real.cos a = -Real.sin a := by rw [iteratedDeriv_one, Real.deriv_cos]
  have h₂ : iteratedDeriv 2 Real.cos a = -Real.cos a := by
    rw [show (2 : ℕ) = 2 * 1 by decide, Real.iteratedDeriv_even_cos]
    simp only [pow_one, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, neg_one_mul]
  have h₃ : iteratedDeriv 3 Real.cos a = Real.sin a := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by decide, Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    norm_num only
    exact one_mul _
  have h₄ : iteratedDeriv 4 Real.cos a = Real.cos a := by
    rw [show (4 : ℕ) = 2 * 2 by decide, Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    norm_num only
    exact one_mul _
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hWithin, iteratedDeriv_zero, h₁, h₂, h₃,
    h₄, smul_eq_mul, cosTaylorFour]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero]
  ring

/-- Cosine differs from its fourth-order expansion by at most one hundred
twentieth of the fifth power of the distance. The fifth derivative is
bounded by one on the entire real axis. -/
theorem cos_taylor_four_error (a b : ℝ) :
    |Real.cos b - cosTaylorFour a (b - a)| ≤ |b - a| ^ 5 / 120 := by
  rcases eq_or_ne a b with rfl | hab
  · norm_num only [cosTaylorFour, sub_self, zero_pow, zero_div, sub_zero, zero_add, add_zero,
      mul_zero, mul_one, abs_zero, le_refl]
  obtain ⟨u, _, hu⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hab Real.contDiff_cos.contDiffOn
  rw [cos_taylor_eval hab] at hu
  rw [hu, abs_div, abs_mul, abs_pow]
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, abs_of_nonneg]
  exact
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) (Real.abs_iteratedDeriv_cos_le_one _ _))
      (by norm_num only)

/-- For a finite cosine sum, the fourth-order approximation error is at
most the sum of the individual fifth-order errors. This bound allows
arbitrary signed coefficients and supplies the remainder on each grid cell. -/
theorem cos_sum_taylor_four_error {ι : Type*} (I : Finset ι) (d w : ι → ℝ) (a b : ℝ) :
    |(∑ j ∈ I, d j * Real.cos (w j * b)) - ∑ j ∈ I, d j * cosTaylorFour (w j * a) (w j * (b - a))| ≤
      ∑ j ∈ I, |d j| * (|w j| ^ 5 * |b - a| ^ 5 / 120) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  have h := cos_taylor_four_error (w j * a) (w j * b)
  rw [← mul_sub, abs_mul, mul_pow] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- A lower bound for the polynomial gap after the uniform cell remainder
is deducted transfers to the true cosine sum at any point in the cell. -/
theorem cos_sum_gap_of_cell {ι : Type*} (I : Finset ι) (d w : ι → ℝ) {a b r G δ : ℝ}
    (hr : |b - a| ≤ r)
    (hCheck :
      δ + (∑ j ∈ I, |d j| * (|w j| ^ 5 * r ^ 5 / 120)) ≤
        G - ∑ j ∈ I, d j * cosTaylorFour (w j * a) (w j * (b - a))) :
    δ ≤ G - ∑ j ∈ I, d j * Real.cos (w j * b) := by
  have hPow := pow_le_pow_left₀ (abs_nonneg _) hr 5
  have hR :=
    Finset.sum_le_sum (s := I)
      (fun j _ ↦
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPow (pow_nonneg (abs_nonneg (w j)) 5))
            (by norm_num only : (0 : ℝ) ≤ 120))
          (abs_nonneg (d j)))
  have h := le_trans (le_abs_self _) ((cos_sum_taylor_four_error I d w a b).trans hR)
  linarith only [hCheck, h]

end PseudoPrime.Analysis
