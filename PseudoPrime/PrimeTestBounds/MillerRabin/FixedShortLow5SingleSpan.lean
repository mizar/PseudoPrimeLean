/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow5SingleSteps

/-! # Row 5 from log height 342.62184 through 602.70754 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The single comparison holds on the entire interval from 342.62184
through 602.70754. Check each rational endpoint and join the closed cells. -/
theorem low_5_single_span (hrh : RiemannHypothesis) :
    MassSpan (SingleMassAbove 3) 342.62184 602.70754 := by
  have p :=
    RowBudget.single (low_5_budget_1 hrh) low_5_single_27751 (4282773 / 12500) (35026487 / 100000) 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.single (low_5_budget_1 hrh) low_5_single_29077 (35026487 / 100000)
        (36571719 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_5_budget_1 hrh) low_5_single_31849 (36571719 / 100000)
        (19660981 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_5_budget_1 hrh) low_5_single_37097 (19660981 / 50000) (1757123 / 4000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_5_budget_1 hrh) low_5_single_46771 (1757123 / 4000) (50074647 / 100000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_5_budget_1 hrh) low_5_single_61493 (50074647 / 100000) (2246827 / 4000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.single (low_5_budget_1 hrh) low_5_single_78079 (2246827 / 4000) (30135377 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
