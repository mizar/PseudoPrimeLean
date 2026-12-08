/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGridLogArithmetic
import PseudoPrime.Analysis.RoundedLogInterval

/-! # Kernel-checked logarithms for the height-100 grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The Taylor width for a reduced grid logarithm is at most the requested error.
The series cancels, leaving only the certified log-two width and remainder. -/
private theorem grid_log_width (N : ℚ) {j : ℕ} (hj : (j : ℚ) ≤ 10) (hx₀ : 0 ≤ 1 - N / 2 ^ j)
    (hx₁ : 1 - N / 2 ^ j ≤ 1 / 2) :
    Analysis.rationalLogUpper N j 32 - Analysis.rationalLogLower N j 32 ≤ 1 / 10000000 := by
  have hr := Analysis.rational_log_remainder_le_half_pow hx₀ hx₁ 32
  simp only [Analysis.rationalLogUpper, Analysis.rationalLogLower]
  linarith only [hr, hj]

/-- The upper Taylor endpoint for a positive grid input is in the allowed range.
Soundness gives its lower bound, and the nonnegative series bounds it above. -/
private theorem grid_log_upper_range {n j : ℕ} (hn : 1 ≤ n) (hj : (j : ℚ) ≤ 10)
    (hx₀ : 0 ≤ (1 : ℚ) - n / 2 ^ j) (hx₁ : (1 : ℚ) - n / 2 ^ j ≤ 1 / 2)
    (habs : |(1 : ℚ) - n / 2 ^ j| < 1) :
    0 ≤ Analysis.rationalLogUpper n j 32 ∧ Analysis.rationalLogUpper n j 32 ≤ 7 := by
  have h := (Analysis.rationalLogBounds_sound (Nat.cast_pos.mpr hn) j 32 habs).2
  rw [Rat.cast_natCast] at h
  refine
    ⟨(Rat.cast_nonneg (K := ℝ)).mp
        ((Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)).trans h),
      ?_⟩
  have hs := Analysis.rational_log_series_nonneg hx₀ 32
  have hr := Analysis.rational_log_remainder_le_half_pow hx₀ hx₁ 32
  simp only [Analysis.rationalLogUpper]
  linarith only [hj, hs, hr]

/-- All logarithm checks for `1 ≤ n ≤ 512` succeed. The values are computed
from rational Taylor bounds. The proof uses a uniform width estimate on the
reduced interval and the grid spacing. -/
theorem grid_log_check_all : ∀ n ∈ Finset.Icc (1 : ℕ) 512, gridLogCheck n = true := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  let j := n.log2 + 1
  let U := Analysis.rationalLogUpper n j 32
  have hj : j ≤ 10 := (Nat.log2_lt (Nat.ne_of_gt hlo)).mpr (hhi.trans_lt (by decide))
  have hjQ : (j : ℚ) ≤ 10 := by exact_mod_cast hj
  obtain ⟨hx₀, hx₁⟩ := Analysis.binary_log_displacement hlo
  have habs : |(1 : ℚ) - n / 2 ^ j| < 1 := by
    rw [abs_of_nonneg hx₀]
    exact hx₁.trans_lt (by norm_num only)
  have hrange := grid_log_upper_range hlo hjQ hx₀ hx₁ habs
  have hgrid : 0 < (10 : ℕ) ^ 9 := by decide
  have hclose :=
    Analysis.rounded_log_enclosure hgrid (grid_log_width n hjQ hx₀ hx₁)
      (by norm_num only [Nat.cast_pow, Nat.cast_ofNat])
  exact
    Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true
          ⟨Analysis.rational_grid_floor_nonneg hrange.1,
            (Analysis.rational_grid_floor_le hgrid U).trans hrange.2⟩,
        decide_eq_true ⟨Nat.cast_pos.mpr hlo, habs, hclose.1, hclose.2⟩⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
