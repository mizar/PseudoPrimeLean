/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow19TripleSteps

/-! # Row 19 from log height 143.77604 through 154.58006 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 143.77604
through 154.58006. Check each rational endpoint and join the closed cells. -/
theorem low_19_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 143.77604 154.58006 := by
  have p :=
    RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4241 (3594401 / 25000) (14457393 / 100000)
      5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4289 (14457393 / 100000)
        (14565437 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4363 (14565437 / 100000)
        (14658329 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4423 (14658329 / 100000)
        (1842091 / 12500) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4481 (1842091 / 12500)
        (14814107 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4523 (14814107 / 100000)
        (3725819 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4591 (3725819 / 25000) (2995729 / 20000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4643 (2995729 / 20000) (15053 / 100) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4691 (15053 / 100) (15138873 / 100000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4751 (15138873 / 100000)
        (15211439 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4801 (15211439 / 100000)
        (15294909 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4861 (15294909 / 100000)
        (15342131 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4889 (15342131 / 100000)
        (15377151 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4919 (15377151 / 100000)
        (15411921 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_19_budget_3 hrh) low_19_triple_4943 (15411921 / 100000)
        (7729003 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
