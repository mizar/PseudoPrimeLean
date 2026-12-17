/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow41TripleSteps

/-! # Row 41 from log height 111.2111 through 119.97582 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 111.2111
through 119.97582. Check each rational endpoint and join the closed cells. -/
theorem low_41_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 111.2111 119.97582 := by
  have p :=
    RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2377 (1112111 / 10000) (11184237 / 100000)
      4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2399 (11184237 / 100000)
        (11268959 / 100000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2447 (11268959 / 100000)
        (2273783 / 20000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2477 (2273783 / 20000) (2858613 / 25000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2531 (2858613 / 25000) (2296521 / 20000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2557 (2296521 / 20000) (1156189 / 10000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2593 (1156189 / 10000)
        (11608689 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2621 (11608689 / 100000)
        (11654959 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2633 (11654959 / 100000)
        (5835137 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2647 (5835137 / 50000)
        (11685503 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2659 (11685503 / 100000)
        (5857913 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2677 (5857913 / 50000)
        (11761087 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2699 (11761087 / 100000)
        (5917961 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2731 (5917961 / 50000) (5962361 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_41_budget_3 hrh) low_41_triple_2777 (5962361 / 50000) (5998791 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
