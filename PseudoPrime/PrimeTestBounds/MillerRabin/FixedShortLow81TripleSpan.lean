/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow81TripleSteps

/-! # Row 81 from log height 204.69092 through 219.14072 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 204.69092
through 219.14072. Check each rational endpoint and join the closed cells. -/
theorem low_81_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 204.69092 219.14072 := by
  have p :=
    RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9209 (5117273 / 25000) (1282929 / 6250) 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9277 (1282929 / 6250)
        (20586569 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9323 (20586569 / 100000)
        (20645867 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9391 (20645867 / 100000)
        (20714589 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9461 (20714589 / 100000)
        (20811997 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9551 (20811997 / 100000)
        (20927793 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9661 (20927793 / 100000)
        (10511481 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9769 (10511481 / 50000)
        (21135883 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_9883 (21135883 / 100000)
        (4253207 / 20000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_10009 (4253207 / 20000)
        (21376147 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_10111 (21376147 / 100000)
        (10737779 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_10223 (10737779 / 50000)
        (21582871 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_10337 (21582871 / 100000)
        (21715217 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_10477 (21715217 / 100000)
        (21828253 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_81_budget_3 hrh) low_81_triple_10597 (21828253 / 100000)
        (2739259 / 12500) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
