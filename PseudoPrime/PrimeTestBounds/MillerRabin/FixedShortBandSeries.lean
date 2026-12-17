/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandExpansion

/-! # Geometric control of shifted low-frequency series -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The series starting at coefficient n, with the first retained
power reset to zero. This is the remainder in Horner evaluation. -/
noncomputable def bandSeries (f : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑' j : ℕ, f (j + n) * y ^ j

/-- A geometric majorant after the first N coefficients. The same
bound will hold after each divided difference at the selected root. -/
def BandTail (f : ℕ → ℝ) (N : ℕ) (E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ j : ℕ, |f (j + N)| ≤ E * (1 / 2) ^ j

private theorem tail_bound {f : ℕ → ℝ} {N : ℕ} {E y : ℝ} (h : BandTail f N E) (hy : |y| ≤ 1)
    (n j : ℕ) : ‖f (j + (n + N)) * y ^ j‖ ≤ E * (1 / 2) ^ n * (1 / 2) ^ j := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← Nat.add_assoc]
  have hp : |y| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
  exact
    (mul_le_of_le_one_right (abs_nonneg _) hp).trans
      ((h.2 (j + n)).trans_eq (by rw [Nat.add_comm j n, pow_add, mul_assoc]))

/-- Every tail is summable on the closed unit interval, including
the first N terms omitted from the geometric majorant. -/
theorem BandTail.summable {f : ℕ → ℝ} {N : ℕ} {E y : ℝ} (h : BandTail f N E) (hy : |y| ≤ 1)
    (n : ℕ) : Summable (fun j : ℕ ↦ f (j + n) * y ^ j) := by
  apply (summable_nat_add_iff N).mp
  have hg := hasSum_geometric_of_lt_one (by norm_num only : (0 : ℝ) ≤ 1 / 2) (by norm_num only)
  apply Summable.of_norm_bounded (hg.mul_left (E * (1 / 2) ^ n)).summable
  intro j
  rw [Nat.add_right_comm j N n, Real.norm_eq_abs, abs_mul, abs_pow]
  have hp : |y| ^ (j + N) ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
  exact
    (mul_le_of_le_one_right (abs_nonneg _) hp).trans
      ((h.2 (j + n)).trans_eq (by rw [Nat.add_comm j n, pow_add, mul_assoc]))

/-- The geometric majorant bounds the entire remaining series after
the first N terms, uniformly over all evaluation points. -/
theorem BandTail.bound {f : ℕ → ℝ} {N : ℕ} {E y : ℝ} (h : BandTail f N E) (hy : |y| ≤ 1) (n : ℕ) :
    |bandSeries f (n + N) y| ≤ E * (1 / 2) ^ n * 2 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num only : (0 : ℝ) ≤ 1 / 2) (by norm_num only)
  have hm := (hg.mul_left (E * (1 / 2) ^ n))
  have hs := (h.summable hy (n + N)).norm
  rw [← Real.norm_eq_abs, bandSeries]
  refine
    (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum (tail_bound h hy n) hm.summable).trans_eq ?_)
  rw [hm.tsum_eq]
  norm_num only

/-- The Horner recurrence is exact for the infinite series under
the geometric majorant. -/
theorem BandTail.step {f : ℕ → ℝ} {N : ℕ} {E y : ℝ} (h : BandTail f N E) (hy : |y| ≤ 1) (n : ℕ) :
    bandSeries f n y = f n + y * bandSeries f (n + 1) y := by
  rw [bandSeries, (h.summable hy n).tsum_eq_zero_add, zero_add, pow_zero, mul_one, bandSeries, ←
    tsum_mul_left]
  apply congrArg (f n + ·)
  apply tsum_congr
  intro j
  rw [Nat.add_right_comm j 1 n, Nat.add_assoc, pow_succ]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
