/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PreciseLogArithmetic
import PseudoPrime.Analysis.LogTwoPrecise
import PseudoPrime.Analysis.RoundedLogInterval

/-! # Soundness of precise rational logarithm intervals -/

public section

namespace PseudoPrime.Analysis

/-- For positive rational `N` with a convergent reduced Taylor series, the precise rational
endpoints bound `log N`. The log-two enclosure is proved internally and substituted into the
standard real Taylor bound. -/
theorem rational_precise_log_bounds {N : ℚ} (hN : 0 < N) (j n : ℕ) (hx : |1 - N / 2 ^ j| < 1) :
    (rationalPreciseLogLower N j n : ℝ) ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ (rationalPreciseLogUpper N j n : ℝ) := by
  have hxR : |1 - (N : ℝ) / 2 ^ j| < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hx
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat] using h
  have ht :=
    log_bounds_of_taylor_real ((Rat.cast_pos (K := ℝ)).mpr hN) j n (x := 1 - (N : ℝ) / 2 ^ j) rfl
      hxR
  have hl := mul_le_mul_of_nonneg_left log_two_precise.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hu := mul_le_mul_of_nonneg_left log_two_precise.2 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  simp only [rationalPreciseLogLower, rationalPreciseLogUpper, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, rationalLogSeries_cast,
    rationalLogRemainder, Rat.cast_pow, Rat.cast_abs, Rat.cast_one]
  constructor <;> linarith only [ht.1, ht.2, hl, hu]

/-- A successful precise rational logarithm check implies the corresponding two-sided real
logarithm bound. This is the soundness interface for kernel-checked endpoint certificates. -/
theorem rational_precise_log_check_sound {N lo hi : ℚ} {j n : ℕ}
    (h : rationalPreciseLogCheck N j n lo hi = true) :
    (lo : ℝ) ≤ Real.log (N : ℝ) ∧ Real.log (N : ℝ) ≤ (hi : ℝ) := by
  have hc :
    0 < N ∧
      |1 - N / 2 ^ j| < 1 ∧
      lo ≤ rationalPreciseLogLower N j n ∧ rationalPreciseLogUpper N j n ≤ hi :=
    of_decide_eq_true h
  have ht := rational_precise_log_bounds hc.1 j n hc.2.1
  exact
    ⟨((Rat.cast_le (K := ℝ)).mpr hc.2.2.1).trans ht.1,
      ht.2.trans ((Rat.cast_le (K := ℝ)).mpr hc.2.2.2)⟩

/-- A reduced precise logarithm interval has width bounded by the log-two
enclosure and twice the Taylor remainder. The series cancels. -/
theorem precise_log_width {N : ℚ} {j : ℕ} (m : ℕ) (hx₀ : 0 ≤ 1 - N / 2 ^ j)
    (hx₁ : 1 - N / 2 ^ j ≤ 1 / 2) :
    rationalPreciseLogUpper N j m - rationalPreciseLogLower N j m ≤
      (j : ℚ) / 1000000000000000 + 2 * (1 / 2 : ℚ) ^ m := by
  have hr := rational_log_remainder_le_half_pow hx₀ hx₁ m
  simp only [rationalPreciseLogUpper, rationalPreciseLogLower]
  linarith only [hr]

/-- The upper endpoint is at most the scaled log-two upper bound plus a
remainder cap. Every term of the series subtracted in the endpoint is nonnegative. -/
theorem precise_log_upper_le {N : ℚ} {j : ℕ} (m : ℕ) (hx₀ : 0 ≤ 1 - N / 2 ^ j)
    (hx₁ : 1 - N / 2 ^ j ≤ 1 / 2) :
    rationalPreciseLogUpper N j m ≤
      (j : ℚ) * (693147180559946 / 1000000000000000) + (1 / 2 : ℚ) ^ m := by
  have hs := rational_log_series_nonneg hx₀ m
  have hr := rational_log_remainder_le_half_pow hx₀ hx₁ m
  simp only [rationalPreciseLogUpper]
  linarith only [hs, hr]

/-- For at most eight binary shifts and 64 Taylor terms, the precise log
checker accepts a radius of `10⁻¹¹` around the upper endpoint rounded to `10⁻¹²`.
The width bound is uniform over all reduced arguments in the closed half interval. -/
theorem rounded_precise_log_check {N : ℚ} {j : ℕ} (hN : 0 < N) (hj : (j : ℚ) ≤ 8)
    (hx₀ : 0 ≤ 1 - N / 2 ^ j) (hx₁ : 1 - N / 2 ^ j ≤ 1 / 2) :
    let q := rationalGridFloor (10 ^ 12) (rationalPreciseLogUpper N j 64)
    rationalPreciseLogCheck N j 64 (q - 1 / 100000000000) (q + 1 / 100000000000) = true := by
  have hwidth := precise_log_width 64 hx₀ hx₁
  have hε : rationalPreciseLogUpper N j 64 - rationalPreciseLogLower N j 64 ≤ 1 / 100000000000 := by
    linarith only [hwidth, hj]
  have hclose :=
    rounded_log_enclosure (G := 10 ^ 12) (by decide) hε
      (by norm_num only [Nat.cast_pow, Nat.cast_ofNat])
  have habs : |1 - N / 2 ^ j| < 1 := by
    rw [abs_of_nonneg hx₀]
    exact hx₁.trans_lt (by norm_num only)
  exact decide_eq_true ⟨hN, habs, hclose.1, hclose.2⟩

end PseudoPrime.Analysis
