/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandMain
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # Central Fourier value of the main band test -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem stair_zero (N : ℕ) (c : ℕ → ℝ) :
    splineAngularFourier (gridStaircase N (1 / 100) c) 0 =
      (((1 / 100 : ℝ) * ∑ i ∈ Finset.range N, c i : ℝ) : ℂ) := by
  rw [grid_staircase_fourier_sum, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [spline_box_fourier_eq (by norm_num only : (0 : ℝ) ≤ 1 / 100)]
  simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_mul]

/-- For a valid row the central Fourier value is the squared sum
of its repeated integer heights divided by 100 times its energy. -/
theorem ShortRow.Valid.central {a : ShortRow} (ha : a.Valid) :
    (splineAngularFourier a.mainTest 0).re =
      ((↑(∑ i ∈ Finset.range (a.s * a.n), a.height (i / a.s)) : ℝ) / 100) ^ 2 /
        (1 / 100 * a.W) := by
  rw [ShortRow.mainTest, grid_correlation_fourier (by norm_num only), stair_zero, ha.energy,
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs, Int.cast_sum]
  unfold ShortRow.fine
  ring

/-- The main spectrum is nonnegative everywhere and exceeds eight at
zero on row 25. Thus a total cap below eight rules out a central zero. -/
theorem first_band_spectrum :
    (∀ t, 0 ≤ (splineAngularFourier lowRow25.mainTest t).re) ∧
      8 < (splineAngularFourier lowRow25.mainTest 0).re := by
  have hl : lowRow25.s * lowRow25.n = 1600 := by decide +kernel
  have hw : lowRow25.W = 279221169594889290768 := by decide +kernel
  have hs : ∑ i ∈ Finset.range 1600, lowRow25.height (i / lowRow25.s) =
      495896588052 := by decide +kernel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp⟩ := low_row_25_valid.low_test hl
  refine ⟨hp, ?_⟩
  rw [low_row_25_valid.central, hl, hw, hs]
  norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
