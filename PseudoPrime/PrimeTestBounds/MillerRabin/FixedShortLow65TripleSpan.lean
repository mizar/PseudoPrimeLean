/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow65TripleSteps

/-! # Row 65 from log height 255.45086 through 275.80194 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 255.45086
through 275.80194. Check each rational endpoint and join the closed cells. -/
theorem low_65_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 255.45086 275.80194 := by
  have p :=
    RowBudget.triple (low_65_budget_3 hrh) low_65_triple_14851 (12772543 / 50000) (6400439 / 25000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_14929 (6400439 / 25000) (1026691 / 4000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15017 (1026691 / 4000)
        (12866203 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15091 (12866203 / 50000) (805906 / 3125)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15161 (805906 / 3125) (12926677 / 50000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15241 (12926677 / 50000) (809917 / 3125)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15331 (809917 / 3125)
        (26020677 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15461 (26020677 / 100000)
        (26131067 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15601 (26131067 / 100000)
        (1049303 / 4000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15733 (1049303 / 4000)
        (26348579 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_15881 (26348579 / 100000) (211769 / 800)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16033 (211769 / 800) (6646193 / 25000) 6
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16189 (6646193 / 25000)
        (13356039 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16349 (13356039 / 50000)
        (6703927 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16487 (6703927 / 25000) (841422 / 3125)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16633 (841422 / 3125) (1688729 / 6250) 6
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16759 (1688729 / 6250) (2711299 / 10000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16883 (2711299 / 10000)
        (2718409 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_16979 (2718409 / 10000)
        (27254699 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_17053 (27254699 / 100000)
        (2733187 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_17167 (2733187 / 10000)
        (3424321 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_17257 (3424321 / 12500)
        (27456859 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_17341 (27456859 / 100000)
        (27511829 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_65_budget_3 hrh) low_65_triple_17419 (27511829 / 100000)
        (13790097 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
