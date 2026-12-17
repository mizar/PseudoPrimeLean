/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow71TripleSteps

/-! # Row 71 from log height 315.2289 through 334.03423 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 315.2289
through 334.03423. Check each rational endpoint and join the closed cells. -/
theorem low_71_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 315.2289 334.03423 := by
  have p :=
    RowBudget.triple (low_71_budget_3 hrh) low_71_triple_23251 (3152289 / 10000) (15796699 / 50000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_23371 (15796699 / 50000)
        (1980153 / 6250) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_23509 (1980153 / 6250)
        (31736893 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_23603 (31736893 / 100000)
        (31818123 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_23719 (31818123 / 100000)
        (31898991 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_23857 (31898991 / 100000)
        (15999717 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_24019 (15999717 / 50000)
        (32119121 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_24203 (32119121 / 100000)
        (16135399 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_24443 (16135399 / 50000)
        (16200617 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_24659 (16200617 / 50000)
        (16252281 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_24821 (16252281 / 50000)
        (16300273 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_24979 (16300273 / 50000)
        (32702103 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_25147 (32702103 / 100000)
        (16395147 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_25261 (16395147 / 50000)
        (8217917 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_25423 (8217917 / 25000)
        (16482463 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_25579 (16482463 / 50000)
        (4130649 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_25703 (4130649 / 12500)
        (3313721 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_25849 (3313721 / 10000)
        (33222517 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_26003 (33222517 / 100000)
        (6663863 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_71_budget_3 hrh) low_71_triple_26161 (6663863 / 20000)
        (33403423 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
