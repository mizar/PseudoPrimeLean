/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneG
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36A
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36Tail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughBands

/-! # Ordinary low comparisons through log height 102.90993 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem single (hrh : RiemannHypothesis) :
    RowBudget lowRow1 1 400204434385363060401223322870443471859223680
      89964491235505066808768000000000000000000000 := by
  intro m D h
  apply low_one_bound_1 hrh
  norm_num only at h ⊢
  exact h

/-- The 17 ordinary comparisons from 93.00947 through 102.90993
use row 1 at multiplier one and row 36 at multiplier three. -/
theorem low_row_36_cells (hrh : RiemannHypothesis) : LowInterval 93.00947 102.90993 := by
  have h :=
    LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1575 low_36_score_1575
      (9300947 / 100000) (2338609 / 25000) 4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1596 low_36_score_1596
        (2338609 / 25000) (375813 / 4000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1612 low_36_score_1612
        (375813 / 4000) (9475991 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1644 low_36_score_1644
        (9475991 / 100000) (9575621 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1685 low_36_score_1685
        (9575621 / 100000) (4826701 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1717 low_36_score_1717
        (4826701 / 50000) (4864779 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1748 low_36_score_1748
        (4864779 / 50000) (4911449 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1787 low_36_score_1787
        (4911449 / 50000) (4957079 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1826 low_36_score_1826
        (4957079 / 50000) (1997149 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1857 low_36_score_1857
        (1997149 / 20000) (10020869 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1872 low_36_score_1872
        (10020869 / 100000) (2014549 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1894 low_36_score_1894
        (2014549 / 20000) (10141403 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1924 low_36_score_1924
        (10141403 / 100000) (10192109 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1946 low_36_score_1946
        (10192109 / 100000) (5112723 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1961 low_36_score_1961
        (5112723 / 50000) (5129227 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1976 low_36_score_1976
        (5129227 / 50000) (41099 / 400) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_36_budget_3 hrh) low_1_score_1983 low_36_score_1983
        (41099 / 400) (10290993 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  norm_num only at h ⊢
  exact h

/-- The first 105 ordinary comparisons and the two exceptional intervals
join under GRH once the five auxiliary tests have been supplied. -/
theorem fixedShort_through_36 (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hs : ShortBandChecks) : LowInterval 24.5 102.90993 := by
  exact (fixedShort_through_bands hg hs).join (low_row_36_cells hg.riemann)

end PseudoPrime.PrimeTestBounds.MillerRabin
