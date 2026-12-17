/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow57SingleSteps

/-! # Row 57 from log height 185.71804 through 342.62184 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The single comparison holds on the entire interval from 185.71804
through 342.62184. Check each rational endpoint and join the closed cells. -/
theorem low_57_single_span (hrh : RiemannHypothesis) :
    MassSpan (SingleMassAbove 3) 185.71804 342.62184 := by
  have p :=
    RowBudget.single (low_57_budget_1 hrh) low_57_single_7459 (4642951 / 25000) (18658637 / 100000)
      5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_7537 (18658637 / 100000)
        (18858743 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_7703 (18858743 / 100000) (193111 / 1000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_8123 (193111 / 1000) (2013781 / 10000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_8893 (2013781 / 10000) (270227 / 1250) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_10369 (270227 / 1250) (751226 / 3125) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_13043 (751226 / 3125) (13610397 / 50000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_17029 (13610397 / 50000)
        (30381143 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_21503 (30381143 / 100000)
        (32599737 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_24979 (32599737 / 100000)
        (33767181 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_57_budget_1 hrh) low_57_single_26903 (33767181 / 100000)
        (4282773 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
