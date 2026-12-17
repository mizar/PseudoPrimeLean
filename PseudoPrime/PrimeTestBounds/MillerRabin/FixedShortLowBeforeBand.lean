/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowStart
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneB
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow25B
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow25Tail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRatCutoff

/-! # Ordinary low intervals ending at 70.18113 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem cell_595 (hrh : RiemannHypothesis) : LowInterval 61.02982 61.26747 := by
  refine
    LowInterval.of_rows (m := 595) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_595]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_595]
    norm_num only

private theorem cell_600 (hrh : RiemannHypothesis) : LowInterval 61.26747 61.59117 := by
  refine
    LowInterval.of_rows (m := 600) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_600]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_600]
    norm_num only

private theorem cell_606 (hrh : RiemannHypothesis) : LowInterval 61.59117 61.91396 := by
  refine
    LowInterval.of_rows (m := 606) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_606]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_606]
    norm_num only

private theorem cell_613 (hrh : RiemannHypothesis) : LowInterval 61.91396 62.55143 := by
  refine
    LowInterval.of_rows (m := 613) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_613]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_613]
    norm_num only

private theorem cell_626 (hrh : RiemannHypothesis) : LowInterval 62.55143 63.18184 := by
  refine
    LowInterval.of_rows (m := 626) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_626]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_626]
    norm_num only

private theorem cell_638 (hrh : RiemannHypothesis) : LowInterval 63.18184 63.49143 := by
  refine
    LowInterval.of_rows (m := 638) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_638]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_638]
    norm_num only

private theorem cell_644 (hrh : RiemannHypothesis) : LowInterval 63.49143 64.10138 := by
  refine
    LowInterval.of_rows (m := 644) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_644]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_644]
    norm_num only

private theorem cell_657 (hrh : RiemannHypothesis) : LowInterval 64.10138 64.70475 := by
  refine
    LowInterval.of_rows (m := 657) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_657]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_657]
    norm_num only

private theorem cell_669 (hrh : RiemannHypothesis) : LowInterval 64.70475 65.30005 := by
  refine
    LowInterval.of_rows (m := 669) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_669]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_669]
    norm_num only

private theorem cell_682 (hrh : RiemannHypothesis) : LowInterval 65.30005 65.88356 := by
  refine
    LowInterval.of_rows (m := 682) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_682]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_682]
    norm_num only

private theorem cell_694 (hrh : RiemannHypothesis) : LowInterval 65.88356 66.45792 := by
  refine
    LowInterval.of_rows (m := 694) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_694]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_694]
    norm_num only

private theorem cell_706 (hrh : RiemannHypothesis) : LowInterval 66.45792 66.7399 := by
  refine
    LowInterval.of_rows (m := 706) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · exact fixedShort_floor (by norm_num only)
  · rw [low_1_score_706]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_706]
    norm_num only

private theorem cell_714 (hrh : RiemannHypothesis) : LowInterval 66.7399 67.01896 := by
  refine
    LowInterval.of_rows (m := 714) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 667399 / 10000) (m := 714) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_714]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_714]
    norm_num only

private theorem cell_721 (hrh : RiemannHypothesis) : LowInterval 67.01896 67.29446 := by
  refine
    LowInterval.of_rows (m := 721) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 837737 / 12500) (m := 721) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_721]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_721]
    norm_num only

private theorem cell_728 (hrh : RiemannHypothesis) : LowInterval 67.29446 67.56716 := by
  refine
    LowInterval.of_rows (m := 728) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 3364723 / 50000) (m := 728) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_728]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_728]
    norm_num only

private theorem cell_736 (hrh : RiemannHypothesis) : LowInterval 67.56716 67.83778 := by
  refine
    LowInterval.of_rows (m := 736) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 1689179 / 25000) (m := 736) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_736]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_736]
    norm_num only

private theorem cell_743 (hrh : RiemannHypothesis) : LowInterval 67.83778 68.37359 := by
  refine
    LowInterval.of_rows (m := 743) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 3391889 / 50000) (m := 743) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_743]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_743]
    norm_num only

private theorem cell_757 (hrh : RiemannHypothesis) : LowInterval 68.37359 68.90072 := by
  refine
    LowInterval.of_rows (m := 757) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 6837359 / 100000) (m := 757) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_757]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_757]
    norm_num only

private theorem cell_771 (hrh : RiemannHypothesis) : LowInterval 68.90072 69.4207 := by
  refine
    LowInterval.of_rows (m := 771) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 861259 / 12500) (m := 771) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_771]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_771]
    norm_num only

private theorem cell_786 (hrh : RiemannHypothesis) : LowInterval 69.4207 69.67812 := by
  refine
    LowInterval.of_rows (m := 786) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 694207 / 10000) (m := 786) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_786]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_786]
    norm_num only

private theorem cell_793 (hrh : RiemannHypothesis) : LowInterval 69.67812 69.93115 := by
  refine
    LowInterval.of_rows (m := 793) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 1741953 / 25000) (m := 793) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_793]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_793]
    norm_num only

private theorem cell_800 (hrh : RiemannHypothesis) : LowInterval 69.93115 70.18113 := by
  refine
    LowInterval.of_rows (m := 800) (by norm_num only) ?_ (low_one_bound_1 hrh ?_)
      (low_25_bound_3 hrh ?_)
  · have h :=
      fixedShort_at_rat (a := 1398623 / 20000) (m := 800) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  · rw [low_1_score_800]
    norm_num only
    linarith only [Real.log_three_lt_d9]
  · rw [low_25_score_800]
    norm_num only

/-- Extend the ordinary low range through 70.18113 with the single
comparison from row one and the triple comparison from row 25. -/
theorem fixedShort_before_band (hrh : RiemannHypothesis) : LowInterval 24.5 70.18113 := by
  have h := fixedShort_low_start hrh
  have h := h.join (cell_595 hrh)
  have h := h.join (cell_600 hrh)
  have h := h.join (cell_606 hrh)
  have h := h.join (cell_613 hrh)
  have h := h.join (cell_626 hrh)
  have h := h.join (cell_638 hrh)
  have h := h.join (cell_644 hrh)
  have h := h.join (cell_657 hrh)
  have h := h.join (cell_669 hrh)
  have h := h.join (cell_682 hrh)
  have h := h.join (cell_694 hrh)
  have h := h.join (cell_706 hrh)
  have h := h.join (cell_714 hrh)
  have h := h.join (cell_721 hrh)
  have h := h.join (cell_728 hrh)
  have h := h.join (cell_736 hrh)
  have h := h.join (cell_743 hrh)
  have h := h.join (cell_757 hrh)
  have h := h.join (cell_771 hrh)
  have h := h.join (cell_786 hrh)
  have h := h.join (cell_793 hrh)
  exact h.join (cell_800 hrh)

end PseudoPrime.PrimeTestBounds.MillerRabin
