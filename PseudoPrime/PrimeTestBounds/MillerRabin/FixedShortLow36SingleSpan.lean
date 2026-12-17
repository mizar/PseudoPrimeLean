/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36SingleSteps
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36SingleTail

/-! # Row 36 from log height 102.90993 through 185.71804 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The single comparison holds on the entire interval from 102.90993
through 185.71804. Check each rational endpoint and join the closed cells. -/
theorem low_36_single_span (hrh : RiemannHypothesis) :
    MassSpan (SingleMassAbove 3) 102.90993 185.71804 := by
  have p :=
    RowBudget.single (low_36_budget_1 hrh) low_36_single_1987 (10290993 / 100000) (5171091 / 50000)
      4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_2011 (5171091 / 50000)
        (10502709 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_2083 (10502709 / 100000)
        (10783879 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_2213 (10783879 / 100000) (703743 / 6250)
        4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_2441 (703743 / 6250) (6061829 / 50000) 4
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_2887 (6061829 / 50000) (1675421 / 12500)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_3623 (1675421 / 12500) (2993731 / 20000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_4639 (2993731 / 20000)
        (16460933 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_5717 (16460933 / 100000)
        (17548733 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_6581 (17548733 / 100000)
        (1135173 / 6250) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_7103 (1135173 / 6250)
        (18452051 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_36_budget_1 hrh) low_36_single_7351 (18452051 / 100000)
        (4642951 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
