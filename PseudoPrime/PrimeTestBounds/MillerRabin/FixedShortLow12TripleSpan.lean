/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow12TripleSteps

/-! # Row 12 from log height 275.80194 through 294.73475 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 275.80194
through 294.73475. Check each rational endpoint and join the closed cells. -/
theorem low_12_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 275.80194 294.73475 := by
  have p :=
    RowBudget.triple (low_12_budget_3 hrh) low_12_triple_17509 (13790097 / 50000) (13832201 / 50000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_17623 (13832201 / 50000)
        (27748299 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_17737 (27748299 / 100000)
        (6956009 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_17839 (6956009 / 25000)
        (27899261 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_17939 (27899261 / 100000)
        (27981439 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18059 (27981439 / 100000)
        (7019481 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18191 (7019481 / 25000)
        (2818103 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18329 (2818103 / 10000)
        (14152579 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18503 (14152579 / 50000)
        (1137411 / 4000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18679 (1137411 / 4000)
        (28535437 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18803 (28535437 / 100000)
        (28627499 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_18959 (28627499 / 100000)
        (28697647 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19051 (28697647 / 100000)
        (7188347 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19121 (7188347 / 25000)
        (5759001 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19183 (5759001 / 20000)
        (28836427 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19249 (28836427 / 100000)
        (5776913 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19319 (5776913 / 20000)
        (28932513 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19391 (28932513 / 100000)
        (5794679 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19447 (5794679 / 20000)
        (29034519 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19531 (29034519 / 100000)
        (14551097 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19609 (14551097 / 50000)
        (29169501 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19727 (29169501 / 100000)
        (29222943 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19801 (29222943 / 100000)
        (14638079 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19867 (14638079 / 50000)
        (29322507 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_19949 (29322507 / 100000)
        (14684323 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_20011 (14684323 / 50000)
        (5884233 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_12_budget_3 hrh) low_12_triple_20089 (5884233 / 20000) (1178939 / 4000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
