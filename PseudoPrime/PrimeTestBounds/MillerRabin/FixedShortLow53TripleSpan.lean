/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow53TripleSteps

/-! # Row 53 from log height 154.58006 through 165.12594 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 154.58006
through 165.12594. Check each rational endpoint and join the closed cells. -/
theorem low_53_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 154.58006 165.12594 := by
  have p :=
    RowBudget.triple (low_53_budget_3 hrh) low_53_triple_4973 (7729003 / 50000) (484892 / 3125) 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5023 (484892 / 3125) (15617131 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5087 (15617131 / 100000)
        (15691617 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5147 (15691617 / 100000)
        (7882671 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5197 (7882671 / 50000)
        (15838117 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5237 (15838117 / 100000)
        (3974529 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5297 (3974529 / 25000) (3191497 / 20000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5333 (3191497 / 20000)
        (16004601 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5381 (16004601 / 100000)
        (16039629 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5407 (16039629 / 100000) (804299 / 5000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5441 (804299 / 5000) (3231017 / 20000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5483 (3231017 / 20000)
        (16223617 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5531 (16223617 / 100000)
        (8151391 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5591 (8151391 / 50000)
        (16369861 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5653 (16369861 / 100000)
        (16435997 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_53_budget_3 hrh) low_53_triple_5701 (16435997 / 100000)
        (8256297 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
