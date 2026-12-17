/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow11TripleSteps

/-! # Row 11 from log height 235.67456 through 255.45086 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 235.67456
through 255.45086. Check each rational endpoint and join the closed cells. -/
theorem low_11_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 235.67456 255.45086 := by
  have p :=
    RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12503 (736483 / 3125) (5904893 / 25000) 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12553 (5904893 / 25000)
        (11840623 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12619 (11840623 / 50000)
        (5937837 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12713 (5937837 / 25000)
        (4767679 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12809 (4767679 / 20000)
        (11958041 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12899 (11958041 / 50000)
        (23984603 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_12983 (23984603 / 100000) (120433 / 500)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13103 (120433 / 500) (755866 / 3125) 6
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13219 (755866 / 3125) (12148067 / 50000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13339 (12148067 / 50000)
        (1525211 / 6250) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13469 (1525211 / 6250)
        (12250631 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13591 (12250631 / 50000)
        (3072759 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13687 (3072759 / 12500)
        (6165527 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13781 (6165527 / 25000)
        (24765413 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_13907 (24765413 / 100000)
        (12437743 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14033 (12437743 / 50000)
        (12484443 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14153 (12484443 / 50000)
        (12522961 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14249 (12522961 / 50000)
        (6276753 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14323 (6276753 / 25000)
        (25152479 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14369 (25152479 / 100000)
        (3147833 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14411 (3147833 / 12500)
        (6305057 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14461 (6305057 / 25000)
        (3159081 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14519 (3159081 / 12500)
        (3162807 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14563 (3162807 / 12500)
        (25361817 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14633 (25361817 / 100000)
        (12703047 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14683 (12703047 / 50000)
        (25442857 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14737 (25442857 / 100000)
        (25486757 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_11_budget_3 hrh) low_11_triple_14783 (25486757 / 100000)
        (12772543 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
