/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow46TripleSteps

/-! # Row 46 from log height 131.5255 through 143.77604 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 131.5255
through 143.77604. Check each rational endpoint and join the closed cells. -/
theorem low_46_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 131.5255 143.77604 := by
  have p :=
    RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3469 (263051 / 2000) (2638733 / 20000) 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3499 (2638733 / 20000)
        (13223209 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3517 (13223209 / 100000)
        (13252589 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3533 (13252589 / 100000)
        (6648229 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3559 (6648229 / 50000) (1336917 / 10000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3593 (1336917 / 10000)
        (13426779 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3637 (13426779 / 100000)
        (1689027 / 12500) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3691 (1689027 / 12500)
        (13596487 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3739 (13596487 / 100000)
        (13693433 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3803 (13693433 / 100000)
        (13788643 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3863 (13788643 / 100000)
        (2776449 / 20000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3923 (2776449 / 20000) (6993697 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_3989 (6993697 / 50000) (1406521 / 10000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_4027 (1406521 / 10000) (7077227 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_4093 (7077227 / 50000)
        (14242301 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_4153 (14242301 / 100000)
        (2865759 / 20000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_46_budget_3 hrh) low_46_triple_4201 (2865759 / 20000) (3594401 / 25000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
