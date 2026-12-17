/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow14TripleSteps

/-! # Row 14 from log height 398.66391 through 422.50735 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 398.66391
through 422.50735. Check each rational endpoint and join the closed cells. -/
theorem low_14_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 398.66391 422.50735 := by
  have p :=
    RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38183 (39866391 / 100000)
      (39928979 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38303 (39928979 / 100000)
        (2000033 / 5000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38453 (2000033 / 5000) (2003603 / 5000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38593 (2003603 / 5000)
        (20060627 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38699 (20060627 / 50000)
        (20093309 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38821 (20093309 / 50000)
        (40257209 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_38971 (40257209 / 100000)
        (403383 / 1000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_39139 (403383 / 1000) (20212177 / 50000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_39313 (20212177 / 50000)
        (10128841 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_39499 (10128841 / 25000)
        (40605911 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_39679 (40605911 / 100000)
        (10173983 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_39869 (10173983 / 25000)
        (20400599 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_40087 (20400599 / 50000)
        (40895419 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_40277 (40895419 / 100000)
        (8198857 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_40487 (8198857 / 20000)
        (20535909 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_40639 (20535909 / 50000)
        (1286066 / 3125) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_40819 (1286066 / 3125)
        (41220601 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_40949 (41220601 / 100000)
        (4129703 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_41113 (4129703 / 10000)
        (41362969 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_41243 (41362969 / 100000)
        (41453861 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_41443 (41453861 / 100000)
        (41534267 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_41611 (41534267 / 100000)
        (20809609 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_41777 (20809609 / 50000)
        (41703791 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_41969 (41703791 / 100000)
        (20901351 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_42179 (20901351 / 50000)
        (2094809 / 5000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_42373 (2094809 / 5000) (2624931 / 6250)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_42589 (2624931 / 6250) (842409 / 2000) 6
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_14_budget_3 hrh) low_14_triple_42853 (842409 / 2000) (8450147 / 20000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
