/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow57TripleSteps

/-! # Row 57 from log height 177.53442 through 190.13933 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 177.53442
through 190.13933. Check each rational endpoint and join the closed cells. -/
theorem low_57_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 177.53442 190.13933 := by
  have p :=
    RowBudget.triple (low_57_budget_3 hrh) low_57_triple_6737 (8876721 / 50000) (17808409 / 100000)
      5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_6803 (17808409 / 100000)
        (17886769 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_6871 (17886769 / 100000)
        (17986493 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_6949 (17986493 / 100000)
        (18063199 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7019 (18063199 / 100000)
        (18182433 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7121 (18182433 / 100000)
        (9139339 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7193 (9139339 / 50000)
        (18352513 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7253 (18352513 / 100000)
        (3689289 / 20000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7351 (3689289 / 20000) (1853907 / 10000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7417 (1853907 / 10000) (74319 / 400) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7459 (74319 / 400) (9310053 / 50000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7499 (9310053 / 50000)
        (18670269 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7547 (18670269 / 100000)
        (18740049 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7607 (18740049 / 100000) (588718 / 3125)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7691 (588718 / 3125) (591466 / 3125) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_57_budget_3 hrh) low_57_triple_7759 (591466 / 3125) (19013933 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
