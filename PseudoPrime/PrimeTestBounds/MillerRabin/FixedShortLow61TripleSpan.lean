/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow61TripleSteps

/-! # Row 61 from log height 219.14072 through 235.67456 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 219.14072
through 235.67456. Check each rational endpoint and join the closed cells. -/
theorem low_61_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 219.14072 235.67456 := by
  have p :=
    RowBudget.triple (low_61_budget_3 hrh) low_61_triple_10687 (2739259 / 12500) (22009823 / 100000)
      5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_10789 (22009823 / 100000)
        (690974 / 3125) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_10891 (690974 / 3125)
        (22211301 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11003 (22211301 / 100000)
        (22310403 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11093 (22310403 / 100000)
        (22390587 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11177 (22390587 / 100000)
        (4495789 / 20000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11287 (4495789 / 20000)
        (11283191 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11383 (11283191 / 50000) (707637 / 3125)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11471 (707637 / 3125) (568041 / 2500) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11551 (568041 / 2500)
        (22798279 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11633 (22798279 / 100000)
        (22857341 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11701 (22857341 / 100000)
        (22907563 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11743 (22907563 / 100000)
        (22940899 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11789 (22940899 / 100000)
        (2871757 / 12500) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11833 (2871757 / 12500)
        (23031867 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11897 (23031867 / 100000)
        (461459 / 2000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_11941 (461459 / 2000)
        (23130159 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12007 (23130159 / 100000)
        (5796771 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12073 (5796771 / 25000)
        (23243613 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12119 (23243613 / 100000)
        (931671 / 4000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12163 (931671 / 4000) (11665863 / 50000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12227 (11665863 / 50000)
        (5840879 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12269 (5840879 / 25000)
        (23410999 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12323 (23410999 / 100000)
        (23450409 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12347 (23450409 / 100000)
        (469479 / 2000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12391 (469479 / 2000) (4701043 / 20000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12421 (4701043 / 20000)
        (11768193 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_61_budget_3 hrh) low_61_triple_12457 (11768193 / 50000) (736483 / 3125)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
