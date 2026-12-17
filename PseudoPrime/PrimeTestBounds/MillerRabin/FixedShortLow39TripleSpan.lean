/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow39TripleSteps

/-! # Row 39 from log height 102.90993 through 111.2111 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 102.90993
through 111.2111. Check each rational endpoint and join the closed cells. -/
theorem low_39_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 102.90993 111.2111 := by
  have p :=
    RowBudget.triple (low_39_budget_3 hrh) low_39_triple_1987 (10290993 / 100000)
      (10307569 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_1997 (10307569 / 100000)
        (10344321 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2011 (10344321 / 100000)
        (5199597 / 50000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2039 (5199597 / 50000) (5235751 / 50000)
        4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2069 (5235751 / 50000)
        (10524839 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2089 (10524839 / 100000)
        (5297573 / 50000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2113 (5297573 / 50000)
        (10647299 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2143 (10647299 / 100000)
        (10733029 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2179 (10733029 / 100000)
        (5391889 / 50000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2213 (5391889 / 50000)
        (10833491 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2239 (10833491 / 100000)
        (2720657 / 25000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2251 (2720657 / 25000)
        (10915159 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2273 (10915159 / 100000)
        (10963439 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2297 (10963439 / 100000)
        (11027219 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2311 (11027219 / 100000)
        (5529403 / 50000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_39_budget_3 hrh) low_39_triple_2347 (5529403 / 50000) (1112111 / 10000)
        4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
