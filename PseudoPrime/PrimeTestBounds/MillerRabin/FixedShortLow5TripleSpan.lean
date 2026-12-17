/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow5TripleSteps

/-! # Row 5 from log height 334.03423 through 347.47941 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 334.03423
through 347.47941. Check each rational endpoint and join the closed cells. -/
theorem low_5_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 334.03423 347.47941 := by
  have p :=
    RowBudget.triple (low_5_budget_3 hrh) low_5_triple_26297 (33403423 / 100000) (16746721 / 50000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_26449 (16746721 / 50000)
        (16797099 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_26597 (16797099 / 50000)
        (16834637 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_26737 (16834637 / 50000)
        (16890549 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_26927 (16890549 / 50000) (2118259 / 6250)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_27109 (2118259 / 6250) (4251819 / 12500) 6
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_27329 (4251819 / 12500)
        (34111603 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_27487 (34111603 / 100000)
        (4274479 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_27631 (4274479 / 12500) (8565401 / 25000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_27751 (8565401 / 25000) (4292357 / 12500)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_27883 (4292357 / 12500) (17213803 / 50000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_28031 (17213803 / 50000) (8630411 / 25000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_28201 (8630411 / 25000)
        (34609217 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_28351 (34609217 / 100000)
        (34684567 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_5_budget_3 hrh) low_5_triple_28477 (34684567 / 100000)
        (34747941 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
