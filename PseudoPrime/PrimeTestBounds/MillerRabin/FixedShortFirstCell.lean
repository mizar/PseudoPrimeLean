/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCellCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowZeroTails
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowUpdates
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00

/-! # The first low interval at prime cutoff 96 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem first_data (r : ℕ) (hr : r = 1 ∨ r = 3) :
    lowRow0.tailNode r 1210 = -12061574511599570 ∧
      lowRow0.tailSlope r 1210 = -61616623209321300 ∧
      lowRow0.tailSlope r 1599 = 8127996149160000 := by
  rcases hr with h | h
  · subst r
    decide +kernel
  · subst r
    decide +kernel

/-- The constant coefficient floor suffices whenever the integer cutoff
is at most 0.16 times the square of the left endpoint. -/
theorem fixedShort_floor {L : ℝ} {m : ℕ} (h : (m : ℝ) ≤ L ^ 2 * 0.16) :
    (m : ℝ) ≤ fixedShortCutoff L := by
  exact
    h.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg L)).trans (le_max_right _ _))

/-- Charge the fixed tail and gamma terms once for multiplier 1.
Each cutoff then needs only its direct integer score. -/
theorem low_zero_bound_1 (hrh : RiemannHypothesis) {m : ℕ} {D : ℝ}
    (h :
      D <
        ((directScore lowRow0 1 m : ℝ) + 366896940029876776084038306321723803908054784) /
          84164254207042553178624000000000000000000000) :
    lowRow0.LowBound 1 m D := by
  have hl : lowRow0.s * lowRow0.n = 1600 := by decide +kernel
  have hw : lowRow0.W = 26301329439700797868320 := by decide +kernel
  have hg : lowRow0.G = -114689546551169065056039 := by decide +kernel
  apply low_row_0_valid.of_tail_sum hl hrh (by decide)
  obtain ⟨x, p, q⟩ := first_data 1 (.inl rfl)
  dsimp only
  rw [x, p, q, hw, hg, low_zero_tails.1]
  norm_num only [gammaScale]
  rw [min_eq_right (by norm_num only)]
  linarith only [h]

/-- Charge the fixed tail and gamma terms once for multiplier 3.
Each cutoff then needs only its direct integer score. -/
theorem low_zero_bound_3 (hrh : RiemannHypothesis) {m : ℕ} {D : ℝ}
    (h :
      D <
        ((directScore lowRow0 3 m : ℝ) + 1100816892122819807500116705115667874069613568) /
          84164254207042553178624000000000000000000000) :
    lowRow0.LowBound 3 m D := by
  have hl : lowRow0.s * lowRow0.n = 1600 := by decide +kernel
  have hw : lowRow0.W = 26301329439700797868320 := by decide +kernel
  have hg : lowRow0.G = -114689546551169065056039 := by decide +kernel
  apply low_row_0_valid.of_tail_sum hl hrh (by decide)
  obtain ⟨x, p, q⟩ := first_data 3 (.inr rfl)
  dsimp only
  rw [x, p, q, hw, hg, low_zero_tails.2]
  norm_num only [gammaScale]
  rw [min_eq_right (by norm_num only)]
  linarith only [h]

/-- The first three cells use row zero for both comparisons. The
direct scores increase at cutoffs 96, 111 and 160, with a shared tail. -/
theorem fixedShort_first_cells (hrh : RiemannHypothesis) : LowInterval 24.5 35.69985 := by
  refine LowInterval.join (b := 26.41224) ?_ (LowInterval.join (b := 31.66829) ?_ ?_)
  · refine
      LowInterval.of_rows (m := 96) (by norm_num only) (fixedShort_floor (by norm_num only))
        (low_zero_bound_1 hrh ?_) (low_zero_bound_3 hrh ?_)
    · rw [low_zero_scores.2]
      norm_num only
      linarith only [Real.log_three_lt_d9]
    · rw [low_zero_scores.1]
      norm_num only
  · refine
      LowInterval.of_rows (m := 111) (by norm_num only) (fixedShort_floor (by norm_num only))
        (low_zero_bound_1 hrh ?_) (low_zero_bound_3 hrh ?_)
    · rw [low_zero_score_1_111]
      norm_num only
      linarith only [Real.log_three_lt_d9]
    · rw [low_zero_score_3_111]
      norm_num only
  · refine
      LowInterval.of_rows (m := 160) (by norm_num only) (fixedShort_floor (by norm_num only))
        (low_zero_bound_1 hrh ?_) (low_zero_bound_3 hrh ?_)
    · rw [low_zero_score_1_160]
      norm_num only
      linarith only [Real.log_three_lt_d9]
    · rw [low_zero_score_3_160]
      norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
