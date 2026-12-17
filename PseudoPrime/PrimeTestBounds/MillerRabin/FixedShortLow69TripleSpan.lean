/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow69TripleSteps

/-! # Row 69 from log height 294.73475 through 315.2289 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 294.73475
through 315.2289. Check each rational endpoint and join the closed cells. -/
theorem low_69_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 294.73475 315.2289 := by
  have p :=
    RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20173 (1178939 / 4000) (14775837 / 50000) 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20287 (14775837 / 50000)
        (2962279 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20389 (2962279 / 10000)
        (5940103 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20483 (5940103 / 20000)
        (29770811 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20599 (29770811 / 100000)
        (29840671 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20707 (29840671 / 100000)
        (7474053 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20789 (7474053 / 25000)
        (7493047 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_20903 (7493047 / 25000)
        (3004081 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21001 (3004081 / 10000)
        (15051127 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21089 (15051127 / 50000)
        (30170219 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21193 (30170219 / 100000)
        (7564503 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21323 (7564503 / 25000)
        (30331809 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21433 (30331809 / 100000)
        (15202569 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21529 (15202569 / 50000)
        (15239007 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21661 (15239007 / 50000)
        (7644213 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21803 (7644213 / 25000)
        (15334189 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_21943 (15334189 / 50000)
        (30759247 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22079 (30759247 / 100000)
        (6171161 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22229 (6171161 / 20000)
        (30951741 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22381 (30951741 / 100000)
        (15523421 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22511 (15523421 / 50000)
        (31122329 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22643 (31122329 / 100000)
        (1950219 / 6250) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22769 (1950219 / 6250) (3911293 / 12500)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_22901 (3911293 / 12500)
        (31364291 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_23021 (31364291 / 100000)
        (982428 / 3125) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_69_budget_3 hrh) low_69_triple_23131 (982428 / 3125) (3152289 / 10000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
