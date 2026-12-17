/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow54TripleSteps

/-! # Row 54 from log height 165.12594 through 177.53442 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 165.12594
through 177.53442. Check each rational endpoint and join the closed cells. -/
theorem low_54_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 165.12594 177.53442 := by
  have p :=
    RowBudget.triple (low_54_budget_3 hrh) low_54_triple_5749 (8256297 / 50000) (3315893 / 20000) 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_5813 (3315893 / 20000) (8325281 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_5869 (8325281 / 50000)
        (16767911 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_5953 (16767911 / 100000)
        (16860689 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6029 (16860689 / 100000)
        (1691773 / 10000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6079 (1691773 / 10000) (4249201 / 25000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6143 (4249201 / 25000) (1067889 / 6250)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6211 (1067889 / 6250) (4290871 / 25000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6271 (4290871 / 25000)
        (17250813 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6343 (17250813 / 100000) (173587 / 1000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6427 (173587 / 1000) (17465251 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6521 (17465251 / 100000)
        (4384653 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6581 (4384653 / 25000) (8815779 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6653 (8815779 / 50000) (2210329 / 12500)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_54_budget_3 hrh) low_54_triple_6701 (2210329 / 12500) (8876721 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
