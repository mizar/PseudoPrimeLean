/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow43TripleSteps

/-! # Row 43 from log height 119.97582 through 131.5255 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 119.97582
through 131.5255. Check each rational endpoint and join the closed cells. -/
theorem low_43_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 119.97582 131.5255 := by
  have p :=
    RowBudget.triple (low_43_budget_3 hrh) low_43_triple_2819 (5998791 / 50000) (377697 / 3125) 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_2861 (377697 / 3125) (12181949 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_2917 (12181949 / 100000)
        (12275851 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_2971 (12275851 / 100000)
        (2476657 / 20000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3023 (2476657 / 20000)
        (12458521 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3067 (12458521 / 100000)
        (12532707 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3109 (12532707 / 100000)
        (12591261 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3137 (12591261 / 100000)
        (12634641 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3169 (12634641 / 100000)
        (12677423 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3191 (12677423 / 100000)
        (3179979 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3221 (3179979 / 25000) (6388037 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3253 (6388037 / 50000) (801109 / 6250) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3271 (801109 / 6250) (12859163 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3301 (12859163 / 100000)
        (1288643 / 10000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3319 (1288643 / 10000) (6463577 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3343 (6463577 / 50000)
        (12981119 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3373 (12981119 / 100000)
        (13047893 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3413 (13047893 / 100000) (262013 / 2000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3433 (262013 / 2000) (13113697 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3449 (13113697 / 100000)
        (3281669 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_43_budget_3 hrh) low_43_triple_3461 (3281669 / 25000) (263051 / 2000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
