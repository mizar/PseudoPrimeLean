/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow76TripleSteps

/-! # Row 76 from log height 486.04173 through 516.56186 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 486.04173
through 516.56186. Check each rational endpoint and join the closed cells. -/
theorem low_76_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 486.04173 516.56186 := by
  have p :=
    RowBudget.triple (low_76_budget_3 hrh) low_76_triple_57793 (48604173 / 100000)
      (48706649 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_58049 (48706649 / 100000)
        (48808689 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_58309 (48808689 / 100000)
        (4892407 / 10000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_58579 (4892407 / 10000)
        (9808681 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_58889 (9808681 / 20000)
        (49139259 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_59123 (49139259 / 100000)
        (49270847 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_59453 (49270847 / 100000)
        (9883939 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_59833 (9883939 / 20000)
        (49576477 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_60223 (49576477 / 100000)
        (49718653 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_60589 (49718653 / 100000)
        (49833383 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_60889 (49833383 / 100000)
        (24982451 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_61223 (24982451 / 50000)
        (5008253 / 10000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_61519 (5008253 / 10000)
        (12549833 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_61819 (12549833 / 25000)
        (10063961 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_62131 (10063961 / 20000)
        (25219747 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_62423 (25219747 / 50000)
        (12635379 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_62701 (12635379 / 25000)
        (12661789 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_62971 (12661789 / 25000)
        (50739617 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_63211 (50739617 / 100000)
        (6352909 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_63421 (6352909 / 12500) (2036427 / 4000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_63659 (2036427 / 4000) (6376787 / 12500)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_63929 (6376787 / 12500)
        (25564911 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_64231 (25564911 / 50000)
        (51224141 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_64453 (51224141 / 100000)
        (5129351 / 10000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_64663 (5129351 / 10000)
        (51362569 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_64817 (51362569 / 100000)
        (1285279 / 2500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_64969 (1285279 / 2500)
        (51463639 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_65101 (51463639 / 100000)
        (25755973 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_65213 (25755973 / 50000)
        (25782083 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_65371 (25782083 / 50000)
        (51612233 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_76_budget_3 hrh) low_76_triple_65497 (51612233 / 100000)
        (25828093 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
