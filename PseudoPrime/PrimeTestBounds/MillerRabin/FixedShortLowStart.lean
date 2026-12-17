/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFirstCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneUpdates
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneTail

/-! # Low intervals covered by rows zero and one -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem cell_203 (hrh : RiemannHypothesis) : LowInterval 35.69985 38.6983 := by
  refine
    LowInterval.of_rows (m := 203) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_203]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores.1]
    norm_num only

private theorem cell_239 (hrh : RiemannHypothesis) : LowInterval 38.6983 41.90724 := by
  refine
    LowInterval.of_rows (m := 239) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_239]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_239.1]
    norm_num only

private theorem cell_280 (hrh : RiemannHypothesis) : LowInterval 41.90724 45.29156 := by
  refine
    LowInterval.of_rows (m := 280) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_280]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_280.1]
    norm_num only

private theorem cell_328 (hrh : RiemannHypothesis) : LowInterval 45.29156 48.33063 := by
  refine
    LowInterval.of_rows (m := 328) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_328]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_328.1]
    norm_num only

private theorem cell_373 (hrh : RiemannHypothesis) : LowInterval 48.33063 51.38268 := by
  refine
    LowInterval.of_rows (m := 373) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_373]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_373.1]
    norm_num only

private theorem cell_422 (hrh : RiemannHypothesis) : LowInterval 51.38268 54.11388 := by
  refine
    LowInterval.of_rows (m := 422) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_422]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_422.1]
    norm_num only

private theorem cell_468 (hrh : RiemannHypothesis) : LowInterval 54.11388 56.2516 := by
  refine
    LowInterval.of_rows (m := 468) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_zero_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_zero_score_1_468]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_468.1]
    norm_num only

private theorem cell_506 (hrh : RiemannHypothesis) : LowInterval 56.2516 57.39386 := by
  refine
    LowInterval.of_rows (m := 506) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_one_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_one_scores_506.2]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_506.1]
    norm_num only

private theorem cell_527 (hrh : RiemannHypothesis) : LowInterval 57.39386 58.99393 := by
  refine
    LowInterval.of_rows (m := 527) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_one_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_one_scores_527.2]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_527.1]
    norm_num only

private theorem cell_556 (hrh : RiemannHypothesis) : LowInterval 58.99393 59.58255 := by
  refine
    LowInterval.of_rows (m := 556) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_one_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_one_scores_556.2]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_556.1]
    norm_num only

private theorem cell_568 (hrh : RiemannHypothesis) : LowInterval 59.58255 60.07452 := by
  refine
    LowInterval.of_rows (m := 568) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_one_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_one_scores_568.2]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_568.1]
    norm_num only

private theorem cell_577 (hrh : RiemannHypothesis) : LowInterval 60.07452 60.79578 := by
  refine
    LowInterval.of_rows (m := 577) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_one_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_one_scores_577.2]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_577.1]
    norm_num only

private theorem cell_591 (hrh : RiemannHypothesis) : LowInterval 60.79578 61.02982 := by
  refine
    LowInterval.of_rows (m := 591) (by norm_num only) (fixedShort_floor (by norm_num only))
      (low_one_bound_1 hrh ?_) (low_one_bound_3 hrh ?_)
  · rw [low_one_scores_591.2]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_one_scores_591.1]
    norm_num only

/-- The sixteen consecutive low intervals up to log height 61.02982.
The triple uses row one from cutoff 203 and the single from 506. -/
theorem fixedShort_low_start (hrh : RiemannHypothesis) : LowInterval 24.5 61.02982 := by
  have h := fixedShort_first_cells hrh
  have h := h.join (cell_203 hrh)
  have h := h.join (cell_239 hrh)
  have h := h.join (cell_280 hrh)
  have h := h.join (cell_328 hrh)
  have h := h.join (cell_373 hrh)
  have h := h.join (cell_422 hrh)
  have h := h.join (cell_468 hrh)
  have h := h.join (cell_506 hrh)
  have h := h.join (cell_527 hrh)
  have h := h.join (cell_556 hrh)
  have h := h.join (cell_568 hrh)
  have h := h.join (cell_577 hrh)
  exact h.join (cell_591 hrh)

end PseudoPrime.PrimeTestBounds.MillerRabin
