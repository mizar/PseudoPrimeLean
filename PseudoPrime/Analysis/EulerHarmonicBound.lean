/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import PseudoPrime.Analysis.PreciseLogBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A lower bound on Euler's constant for the shifted log moment -/

public section

namespace PseudoPrime.Analysis

/-- For x ≥ 1 the trapezoidal estimate for the logarithm follows by
differentiation. The derivative of x - 1/x - 2 log x is a square. -/
private theorem log_trapezoid {x : ℝ} (hx : 1 ≤ x) : 2 * Real.log x ≤ x - x⁻¹ := by
  have hd (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t ↦ t - t⁻¹ - 2 * Real.log t) ((1 - y⁻¹) ^ 2) y := by
    convert
      ((hasDerivAt_id' y).sub ((hasDerivAt_id' y).inv hy.ne')).sub
        ((Real.hasDerivAt_log hy.ne').const_mul 2) using
      1
    simp only [div_eq_mul_inv]
    ring
  have h :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt) (fun y _ ↦ sq_nonneg (1 - y⁻¹))
  have hi :=
    h (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos) (show x ∈ Set.Ioi 0 from one_pos.trans_le hx) hx
  simp only [inv_one, Real.log_one] at hi
  linarith only [hi]

/-- The trapezoidal inequality on the interval from n to n+1 bounds
the logarithmic increment by the mean of the two reciprocal endpoints. -/
private theorem log_step {x : ℝ} (hx : 0 < x) :
    2 * (Real.log (x + 1) - Real.log x) ≤ x⁻¹ + (x + 1)⁻¹ := by
  have hy := add_pos hx one_pos
  have h := log_trapezoid ((one_le_div hx).mpr (by linarith only : x ≤ x + 1))
  rw [Real.log_div hy.ne' hx.ne', inv_div, add_div, div_self hx.ne', one_div] at h
  have he : x / (x + 1) + (x + 1)⁻¹ = 1 := by rw [← one_div, ← add_div, div_self hy.ne']
  linarith only [h, he]

/-- Subtracting the endpoint correction 1/(2n) from H_n - log n gives an
increasing sequence on the positive integers by the trapezoidal bound. -/
private theorem corrected_step {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) - Real.log n - (n : ℝ)⁻¹ / 2 ≤
      (harmonic (n + 1) : ℝ) - Real.log (↑(n + 1 : ℕ)) - (↑(n + 1 : ℕ) : ℝ)⁻¹ / 2 := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  linarith only [log_step (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]

/-- The corrected harmonic sequence tends to Euler's constant.
Its monotonicity gives a lower bound at any positive index. -/
theorem harmonic_corrected_le_gamma {n : ℕ} (hn : 0 < n) :
    (harmonic n : ℝ) - Real.log n - (n : ℝ)⁻¹ / 2 ≤ Real.eulerMascheroniConstant := by
  have ht :=
    Real.tendsto_harmonic_sub_log.sub ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
  rw [zero_div, sub_zero] at ht
  apply ge_of_tendsto ht
  apply Filter.eventually_atTop.2
  refine ⟨n, ?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact ih.trans (corrected_step (hn.trans_le hi))

/-- Each integer division rounds 10^15/(i+1) down. Summing and dividing
by the common scale gives a lower bound for the harmonic number. -/
private theorem tick_bound (n : ℕ) :
    ((↑(∑ i ∈ Finset.range n, 10 ^ 15 / (i + 1) : ℕ)) : ℝ) / 10 ^ 15 ≤ (harmonic n : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self (10 ^ 15) (i + 1))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← one_div, div_le_div_iff₀ (by norm_num only) (Nat.cast_pos.mpr (Nat.succ_pos i)), one_mul]
  exact h

/-- Split the floor sum into short blocks to avoid deep reduction of
the 4096-term certificate. This holds for every number of blocks. -/
private theorem tick_blocks (n : ℕ) :
    (∑ i ∈ Finset.range (n * 64), 10 ^ 15 / (i + 1) : ℕ) =
      ∑ b ∈ Finset.range n, ∑ j ∈ Finset.range 64, 10 ^ 15 / (b * 64 + j + 1) := by
  induction n with
  | zero => rw [Nat.zero_mul, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ _ n]

/-- The 64 blocks of 64 integer reciprocals give the displayed lower bound
without constructing a common rational denominator for H_4096. -/
private theorem harmonic_4096 : 8895103896964326 / 10 ^ 15 ≤ (harmonic 4096 : ℝ) := by
  have h := tick_bound (64 * 64)
  rw [tick_blocks] at h
  have he :
    (∑ b ∈ Finset.range 64, ∑ j ∈ Finset.range 64, 10 ^ 15 / (b * 64 + j + 1) : ℕ) =
      8895103896964326 := by
    decide +kernel
  rw [he, Nat.cast_ofNat] at h
  exact h

/-- The corrected 4096th harmonic number proves the lower bound on
Euler's constant used to enclose the log moment of the averaging density. -/
theorem gamma_lower_4096 : 0.577215659 ≤ Real.eulerMascheroniConstant := by
  have h :=
    rational_precise_log_check_sound (N := 4096) (j := 12) (n := 48) (lo := 8) (hi :=
      831776616672 / 10 ^ 11) (by decide +kernel)
  have he := harmonic_corrected_le_gamma (by decide : 0 < 4096)
  norm_num only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] at h he
  linarith only [he, h.2, harmonic_4096]

end PseudoPrime.Analysis
